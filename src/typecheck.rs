use std::fmt;
use std::rc::Rc;

use crate::nbe::{
    apply_closure, conv, do_app, do_fst, eval, quote, quote_typed, Closure, Env, Lvl, Value,
};
use crate::syntax::{core_to_surface, CoreTerm, Ix, Span, SurfaceDecl, SurfaceExpr};

#[derive(Debug, Clone, Default)]
pub struct Context {
    pub names: Vec<String>,
    pub types: Vec<Rc<Value>>,
    pub env: Env,
    pub depth: usize,
}

impl Context {
    pub fn new() -> Self {
        Self {
            names: Vec::new(),
            types: Vec::new(),
            env: Env::new(),
            depth: 0,
        }
    }

    pub fn bind(&self, name: impl Into<String>, ty: Rc<Value>) -> Self {
        let mut names = self.names.clone();
        names.push(name.into());
        let mut types = self.types.clone();
        types.push(ty);
        let env = self.env.extend(Value::var(Lvl(self.depth)));
        Self {
            names,
            types,
            env,
            depth: self.depth + 1,
        }
    }

    pub fn define(&self, name: impl Into<String>, ty: Rc<Value>, val: Rc<Value>) -> Self {
        let mut names = self.names.clone();
        names.push(name.into());
        let mut types = self.types.clone();
        types.push(ty);
        let env = self.env.extend(val);
        Self {
            names,
            types,
            env,
            depth: self.depth + 1,
        }
    }

    pub fn lookup(&self, name: &str) -> Option<(Ix, Rc<Value>)> {
        self.names
            .iter()
            .enumerate()
            .rev()
            .find(|(_, n)| n.as_str() == name)
            .map(|(idx, _)| (Ix(self.depth - 1 - idx), self.types[idx].clone()))
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeError {
    UnboundVariable {
        name: String,
    },
    TypeMismatch {
        expected: SurfaceExpr,
        found: SurfaceExpr,
        context: String,
    },
    AnnotationMismatch {
        param: String,
        expected: SurfaceExpr,
        annotated: SurfaceExpr,
    },
    ExpectedType {
        found: SurfaceExpr,
        expr: SurfaceExpr,
    },
    ExpectedPi {
        found: SurfaceExpr,
        expr: SurfaceExpr,
    },
    ExpectedPiForLambda {
        expected: SurfaceExpr,
        expr: SurfaceExpr,
    },
    ExpectedSigma {
        found: SurfaceExpr,
        expr: SurfaceExpr,
    },
    ExpectedEither {
        found: SurfaceExpr,
        expr: SurfaceExpr,
    },
    ExpectedEq {
        found: SurfaceExpr,
        expr: SurfaceExpr,
    },
    ConversionFailure {
        expected: SurfaceExpr,
        found: SurfaceExpr,
        context: String,
    },
    BranchTypeMismatch {
        left: SurfaceExpr,
        right: SurfaceExpr,
    },
    CannotInfer {
        reason: String,
        expr: SurfaceExpr,
    },
    CannotCheck {
        expected: SurfaceExpr,
        reason: String,
        expr: SurfaceExpr,
    },
}

impl fmt::Display for TypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TypeError::UnboundVariable { name } => write!(f, "unbound variable '{}'", name),
            TypeError::TypeMismatch {
                expected,
                found,
                context,
            } => write!(
                f,
                "type mismatch {}: expected {}, found {}",
                context, expected, found
            ),
            TypeError::AnnotationMismatch {
                param,
                expected,
                annotated,
            } => write!(
                f,
                "parameter '{}' annotation mismatch: expected {}, found {}",
                param, expected, annotated
            ),
            TypeError::ExpectedType { found, expr } => {
                write!(f, "expected a universe Type for '{}', found {}", expr, found)
            }
            TypeError::ExpectedPi { found, expr } => {
                write!(f, "expected function/Pi type for '{}', found {}", expr, found)
            }
            TypeError::ExpectedPiForLambda { expected, expr } => write!(
                f,
                "type mismatch for '{}': expected {}, found lambda abstraction",
                expr, expected
            ),
            TypeError::ExpectedSigma { found, expr } => {
                write!(f, "expected pair/Sigma type for '{}', found {}", expr, found)
            }
            TypeError::ExpectedEither { found, expr } => {
                write!(f, "expected Either sum type for '{}', found {}", expr, found)
            }
            TypeError::ExpectedEq { found, expr } => {
                write!(f, "expected Eq type for '{}', found {}", expr, found)
            }
            TypeError::ConversionFailure {
                expected,
                found,
                context,
            } => write!(
                f,
                "definitional equality failed {}: {} != {}",
                context, expected, found
            ),
            TypeError::BranchTypeMismatch { left, right } => write!(
                f,
                "case branch type mismatch: left branch has type {}, right branch has type {}",
                left, right
            ),
            TypeError::CannotInfer { reason, expr } => {
                write!(f, "cannot infer type for '{}': {}", expr, reason)
            }
            TypeError::CannotCheck {
                expected,
                reason,
                expr,
            } => write!(
                f,
                "cannot check '{}' against expected type {}: {}",
                expr, expected, reason
            ),
        }
    }
}

impl std::error::Error for TypeError {}

fn val_to_surface(ctx: &Context, val: &Rc<Value>) -> SurfaceExpr {
    core_to_surface(&quote(ctx.depth, val), &ctx.names)
}

fn infer_core_level(types: &[Rc<Value>], term: &CoreTerm) -> usize {
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i < types.len() {
                match types[types.len() - 1 - *i].as_ref() {
                    Value::Universe(u) => *u,
                    _ => 0,
                }
            } else {
                0
            }
        }
        CoreTerm::Universe(u) => u + 1,
        CoreTerm::Pi {
            domain, codomain, ..
        }
        | CoreTerm::Sigma {
            domain, codomain, ..
        } => {
            let u1 = infer_core_level(types, domain);
            let mut ext = types.to_vec();
            ext.push(Rc::new(Value::Universe(u1)));
            u1.max(infer_core_level(&ext, codomain))
        }
        CoreTerm::Either(l, r) => infer_core_level(types, l).max(infer_core_level(types, r)),
        CoreTerm::Eq { ty, .. } => infer_core_level(types, ty),
        _ => 0,
    }
}

pub fn check_is_type(ctx: &Context, expr: &SurfaceExpr) -> Result<(CoreTerm, usize), TypeError> {
    let (core, ty) = infer(ctx, expr)?;
    match ty.as_ref() {
        Value::Universe(u) => Ok((core, *u)),
        _ => Err(TypeError::ExpectedType {
            found: val_to_surface(ctx, &ty),
            expr: expr.clone(),
        }),
    }
}

fn check_binder_ann(
    ctx: &Context,
    param: &str,
    ann: &Option<Box<SurfaceExpr>>,
    expected: &Rc<Value>,
) -> Result<(), TypeError> {
    if let Some(a) = ann {
        let (a_core, _) = check_is_type(ctx, a)?;
        let a_val = eval(&ctx.env, &a_core);
        if !conv(ctx.depth, &a_val, expected) {
            return Err(TypeError::AnnotationMismatch {
                param: param.to_string(),
                expected: val_to_surface(ctx, expected),
                annotated: val_to_surface(ctx, &a_val),
            });
        }
    }
    Ok(())
}

fn elaborate_nat_motive(
    ctx: &Context,
    motive: &SurfaceExpr,
) -> Result<(CoreTerm, Rc<Value>), TypeError> {
    let nat_val = Rc::new(Value::Nat);
    if let SurfaceExpr::Lam {
        param,
        param_ty,
        body,
    } = motive
    {
        check_binder_ann(ctx, param, param_ty, &nat_val)?;
        let ext = ctx.bind(param.clone(), nat_val);
        let (body_core, _) = check_is_type(&ext, body)?;
        let m_core = CoreTerm::Lam {
            name: param.clone(),
            body: Box::new(body_core),
        };
        let m_val = eval(&ctx.env, &m_core);
        return Ok((m_core, m_val));
    }
    let (m_core, m_ty) = infer(ctx, motive)?;
    match m_ty.as_ref() {
        Value::Pi {
            domain, codomain, ..
        } => {
            if !conv(ctx.depth, domain, &nat_val) {
                return Err(TypeError::TypeMismatch {
                    expected: val_to_surface(ctx, &nat_val),
                    found: val_to_surface(ctx, domain),
                    context: "in natElim motive domain".to_string(),
                });
            }
            let res_ty = apply_closure(codomain, Value::var(Lvl(ctx.depth)));
            if !matches!(res_ty.as_ref(), Value::Universe(_)) {
                return Err(TypeError::ExpectedType {
                    found: val_to_surface(ctx, &res_ty),
                    expr: motive.clone(),
                });
            }
            let m_val = eval(&ctx.env, &m_core);
            Ok((m_core, m_val))
        }
        _ => Err(TypeError::ExpectedPi {
            found: val_to_surface(ctx, &m_ty),
            expr: motive.clone(),
        }),
    }
}

fn elaborate_j_motive(
    ctx: &Context,
    a_val: &Rc<Value>,
    motive: &SurfaceExpr,
) -> Result<(CoreTerm, Rc<Value>), TypeError> {
    if let SurfaceExpr::Lam {
        param: x_name,
        param_ty: x_ty,
        body: b1,
    } = motive
    {
        if let SurfaceExpr::Lam {
            param: y_name,
            param_ty: y_ty,
            body: b2,
        } = b1.as_ref()
        {
            if let SurfaceExpr::Lam {
                param: p_name,
                param_ty: p_ty,
                body: b3,
            } = b2.as_ref()
            {
                check_binder_ann(ctx, x_name, x_ty, a_val)?;
                let c1 = ctx.bind(x_name.clone(), a_val.clone());
                check_binder_ann(&c1, y_name, y_ty, a_val)?;
                let c2 = c1.bind(y_name.clone(), a_val.clone());
                let eq_xy = Rc::new(Value::Eq {
                    ty: a_val.clone(),
                    lhs: Value::var(Lvl(ctx.depth)),
                    rhs: Value::var(Lvl(ctx.depth + 1)),
                });
                check_binder_ann(&c2, p_name, p_ty, &eq_xy)?;
                let c3 = c2.bind(p_name.clone(), eq_xy);
                let (b3_core, _) = check_is_type(&c3, b3)?;
                let m_core = CoreTerm::Lam {
                    name: x_name.clone(),
                    body: Box::new(CoreTerm::Lam {
                        name: y_name.clone(),
                        body: Box::new(CoreTerm::Lam {
                            name: p_name.clone(),
                            body: Box::new(b3_core),
                        }),
                    }),
                };
                let m_val = eval(&ctx.env, &m_core);
                return Ok((m_core, m_val));
            }
        }
    }

    let (m_core, m_ty) = infer(ctx, motive)?;
    let Value::Pi {
        domain: d1,
        codomain: c1,
        ..
    } = m_ty.as_ref()
    else {
        return Err(TypeError::ExpectedPi {
            found: val_to_surface(ctx, &m_ty),
            expr: motive.clone(),
        });
    };
    if !conv(ctx.depth, d1, a_val) {
        return Err(TypeError::TypeMismatch {
            expected: val_to_surface(ctx, a_val),
            found: val_to_surface(ctx, d1),
            context: "in J motive first parameter".to_string(),
        });
    }
    let v_x = Value::var(Lvl(ctx.depth));
    let t2 = apply_closure(c1, v_x.clone());
    let Value::Pi {
        domain: d2,
        codomain: c2,
        ..
    } = t2.as_ref()
    else {
        return Err(TypeError::ExpectedPi {
            found: val_to_surface(ctx, &t2),
            expr: motive.clone(),
        });
    };
    if !conv(ctx.depth + 1, d2, a_val) {
        return Err(TypeError::TypeMismatch {
            expected: val_to_surface(ctx, a_val),
            found: val_to_surface(ctx, d2),
            context: "in J motive second parameter".to_string(),
        });
    }
    let v_y = Value::var(Lvl(ctx.depth + 1));
    let t3 = apply_closure(c2, v_y.clone());
    let Value::Pi {
        domain: d3,
        codomain: c3,
        ..
    } = t3.as_ref()
    else {
        return Err(TypeError::ExpectedPi {
            found: val_to_surface(ctx, &t3),
            expr: motive.clone(),
        });
    };
    let eq_xy = Rc::new(Value::Eq {
        ty: a_val.clone(),
        lhs: v_x,
        rhs: v_y,
    });
    if !conv(ctx.depth + 2, d3, &eq_xy) {
        return Err(TypeError::TypeMismatch {
            expected: val_to_surface(ctx, &eq_xy),
            found: val_to_surface(ctx, d3),
            context: "in J motive equality parameter".to_string(),
        });
    }
    let res_ty = apply_closure(c3, Value::var(Lvl(ctx.depth + 2)));
    if !matches!(res_ty.as_ref(), Value::Universe(_)) {
        return Err(TypeError::ExpectedType {
            found: val_to_surface(ctx, &res_ty),
            expr: motive.clone(),
        });
    }
    let m_val = eval(&ctx.env, &m_core);
    Ok((m_core, m_val))
}

fn elaborate_let_binding(
    ctx: &Context,
    ty: &Option<Box<SurfaceExpr>>,
    value: &SurfaceExpr,
) -> Result<(CoreTerm, Rc<Value>, Rc<Value>), TypeError> {
    if let Some(t) = ty {
        let (t_core, _) = check_is_type(ctx, t)?;
        let t_val = eval(&ctx.env, &t_core);
        let val_core = check(ctx, value, &t_val)?;
        let val_val = eval(&ctx.env, &val_core);
        Ok((val_core, t_val, val_val))
    } else {
        let (val_core, t_val) = infer(ctx, value)?;
        let val_val = eval(&ctx.env, &val_core);
        Ok((val_core, t_val, val_val))
    }
}

pub fn infer(ctx: &Context, expr: &SurfaceExpr) -> Result<(CoreTerm, Rc<Value>), TypeError> {
    match expr {
        SurfaceExpr::Var(name) => {
            let (ix, ty) = ctx
                .lookup(name)
                .ok_or_else(|| TypeError::UnboundVariable { name: name.clone() })?;
            Ok((CoreTerm::Var(ix), ty))
        }
        SurfaceExpr::Universe(u) => Ok((CoreTerm::Universe(*u), Rc::new(Value::Universe(u + 1)))),
        SurfaceExpr::Pi {
            param,
            domain,
            codomain,
        } => {
            let (dom_core, u1) = check_is_type(ctx, domain)?;
            let dom_val = eval(&ctx.env, &dom_core);
            let ext = ctx.bind(param.clone(), dom_val);
            let (cod_core, u2) = check_is_type(&ext, codomain)?;
            Ok((
                CoreTerm::Pi {
                    name: param.clone(),
                    domain: Box::new(dom_core),
                    codomain: Box::new(cod_core),
                },
                Rc::new(Value::Universe(u1.max(u2))),
            ))
        }
        SurfaceExpr::Sigma {
            param,
            domain,
            codomain,
        } => {
            let (dom_core, u1) = check_is_type(ctx, domain)?;
            let dom_val = eval(&ctx.env, &dom_core);
            let ext = ctx.bind(param.clone(), dom_val);
            let (cod_core, u2) = check_is_type(&ext, codomain)?;
            Ok((
                CoreTerm::Sigma {
                    name: param.clone(),
                    domain: Box::new(dom_core),
                    codomain: Box::new(cod_core),
                },
                Rc::new(Value::Universe(u1.max(u2))),
            ))
        }
        SurfaceExpr::Lam {
            param,
            param_ty: Some(ann),
            body,
        } => {
            let (dom_core, _) = check_is_type(ctx, ann)?;
            let dom_val = eval(&ctx.env, &dom_core);
            let ext = ctx.bind(param.clone(), dom_val.clone());
            let (body_core, cod_val) = infer(&ext, body)?;
            let cod_core = quote(ext.depth, &cod_val);
            let pi_val = Rc::new(Value::Pi {
                name: param.clone(),
                domain: dom_val,
                codomain: Closure {
                    env: ctx.env.clone(),
                    body: cod_core,
                },
            });
            Ok((
                CoreTerm::Lam {
                    name: param.clone(),
                    body: Box::new(body_core),
                },
                pi_val,
            ))
        }
        SurfaceExpr::Lam { param_ty: None, .. } => Err(TypeError::CannotInfer {
            reason: "unannotated lambda requires an expected type".to_string(),
            expr: expr.clone(),
        }),
        SurfaceExpr::App(func, arg) => {
            let (f_core, f_ty) = infer(ctx, func)?;
            match f_ty.as_ref() {
                Value::Pi {
                    domain, codomain, ..
                } => {
                    let a_core = check(ctx, arg, domain)?;
                    let a_val = eval(&ctx.env, &a_core);
                    let res_ty = apply_closure(codomain, a_val);
                    Ok((
                        CoreTerm::App(Box::new(f_core), Box::new(a_core)),
                        res_ty,
                    ))
                }
                _ => Err(TypeError::ExpectedPi {
                    found: val_to_surface(ctx, &f_ty),
                    expr: (**func).clone(),
                }),
            }
        }
        SurfaceExpr::Pair(left, right) => {
            let (l_core, l_ty) = infer(ctx, left)?;
            let (r_core, r_ty) = infer(ctx, right)?;
            let r_ty_core = quote(ctx.depth + 1, &r_ty);
            let sigma_ty = Rc::new(Value::Sigma {
                name: "_".to_string(),
                domain: l_ty,
                codomain: Closure {
                    env: ctx.env.clone(),
                    body: r_ty_core,
                },
            });
            Ok((
                CoreTerm::Pair(Box::new(l_core), Box::new(r_core)),
                sigma_ty,
            ))
        }
        SurfaceExpr::Fst(inner) => {
            let (e_core, e_ty) = infer(ctx, inner)?;
            match e_ty.as_ref() {
                Value::Sigma { domain, .. } => {
                    Ok((CoreTerm::Fst(Box::new(e_core)), domain.clone()))
                }
                _ => Err(TypeError::ExpectedSigma {
                    found: val_to_surface(ctx, &e_ty),
                    expr: (**inner).clone(),
                }),
            }
        }
        SurfaceExpr::Snd(inner) => {
            let (e_core, e_ty) = infer(ctx, inner)?;
            match e_ty.as_ref() {
                Value::Sigma { codomain, .. } => {
                    let e_val = eval(&ctx.env, &e_core);
                    let fst_val = do_fst(e_val);
                    let snd_ty = apply_closure(codomain, fst_val);
                    Ok((CoreTerm::Snd(Box::new(e_core)), snd_ty))
                }
                _ => Err(TypeError::ExpectedSigma {
                    found: val_to_surface(ctx, &e_ty),
                    expr: (**inner).clone(),
                }),
            }
        }
        SurfaceExpr::Nat => Ok((CoreTerm::Nat, Rc::new(Value::Universe(0)))),
        SurfaceExpr::Zero => Ok((CoreTerm::Zero, Rc::new(Value::Nat))),
        SurfaceExpr::Succ(inner) => {
            let n_core = check(ctx, inner, &Rc::new(Value::Nat))?;
            Ok((CoreTerm::Succ(Box::new(n_core)), Rc::new(Value::Nat)))
        }
        SurfaceExpr::NatElim {
            motive,
            base,
            step,
            target,
        } => {
            let (m_core, m_val) = elaborate_nat_motive(ctx, motive)?;
            let base_ty = do_app(m_val.clone(), Rc::new(Value::Zero));
            let base_core = check(ctx, base, &base_ty)?;

            let step_ty_body = CoreTerm::Pi {
                name: "k".to_string(),
                domain: Box::new(CoreTerm::Nat),
                codomain: Box::new(CoreTerm::Pi {
                    name: "ih".to_string(),
                    domain: Box::new(CoreTerm::App(
                        Box::new(CoreTerm::Var(Ix(1))),
                        Box::new(CoreTerm::Var(Ix(0))),
                    )),
                    codomain: Box::new(CoreTerm::App(
                        Box::new(CoreTerm::Var(Ix(2))),
                        Box::new(CoreTerm::Succ(Box::new(CoreTerm::Var(Ix(1))))),
                    )),
                }),
            };
            let step_ty = eval(&ctx.env.extend(m_val.clone()), &step_ty_body);
            let step_core = check(ctx, step, &step_ty)?;

            let target_core = check(ctx, target, &Rc::new(Value::Nat))?;
            let target_val = eval(&ctx.env, &target_core);
            let res_ty = do_app(m_val, target_val);
            Ok((
                CoreTerm::NatElim {
                    motive: Box::new(m_core),
                    base: Box::new(base_core),
                    step: Box::new(step_core),
                    target: Box::new(target_core),
                },
                res_ty,
            ))
        }
        SurfaceExpr::Eq { ty, lhs, rhs } => {
            if let Some(t) = ty {
                let (t_core, u) = check_is_type(ctx, t)?;
                let t_val = eval(&ctx.env, &t_core);
                let l_core = check(ctx, lhs, &t_val)?;
                let r_core = check(ctx, rhs, &t_val)?;
                Ok((
                    CoreTerm::Eq {
                        ty: Box::new(t_core),
                        lhs: Box::new(l_core),
                        rhs: Box::new(r_core),
                    },
                    Rc::new(Value::Universe(u)),
                ))
            } else {
                let (l_core, t_val) = infer(ctx, lhs)?;
                let r_core = check(ctx, rhs, &t_val)?;
                let t_core = quote(ctx.depth, &t_val);
                let u = infer_core_level(&ctx.types, &t_core);
                Ok((
                    CoreTerm::Eq {
                        ty: Box::new(t_core),
                        lhs: Box::new(l_core),
                        rhs: Box::new(r_core),
                    },
                    Rc::new(Value::Universe(u)),
                ))
            }
        }
        SurfaceExpr::Refl => Err(TypeError::CannotInfer {
            reason: "refl requires an expected Eq type".to_string(),
            expr: expr.clone(),
        }),
        SurfaceExpr::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => {
            let (a_core, _) = check_is_type(ctx, ty)?;
            let a_val = eval(&ctx.env, &a_core);
            let (m_core, m_val) = elaborate_j_motive(ctx, &a_val, motive)?;

            let refl_ty_body = CoreTerm::Pi {
                name: "x".to_string(),
                domain: Box::new(CoreTerm::Var(Ix(1))),
                codomain: Box::new(CoreTerm::App(
                    Box::new(CoreTerm::App(
                        Box::new(CoreTerm::App(
                            Box::new(CoreTerm::Var(Ix(1))),
                            Box::new(CoreTerm::Var(Ix(0))),
                        )),
                        Box::new(CoreTerm::Var(Ix(0))),
                    )),
                    Box::new(CoreTerm::Refl),
                )),
            };
            let refl_ty = eval(&ctx.env.extend(a_val.clone()).extend(m_val.clone()), &refl_ty_body);
            let refl_core = check(ctx, refl_case, &refl_ty)?;

            let lhs_core = check(ctx, lhs, &a_val)?;
            let lhs_val = eval(&ctx.env, &lhs_core);
            let rhs_core = check(ctx, rhs, &a_val)?;
            let rhs_val = eval(&ctx.env, &rhs_core);
            let eq_ty = Rc::new(Value::Eq {
                ty: a_val,
                lhs: lhs_val.clone(),
                rhs: rhs_val.clone(),
            });
            let eq_core = check(ctx, eq_proof, &eq_ty)?;
            let eq_val = eval(&ctx.env, &eq_core);
            let res_ty = do_app(do_app(do_app(m_val, lhs_val), rhs_val), eq_val);
            Ok((
                CoreTerm::J {
                    ty: Box::new(a_core),
                    motive: Box::new(m_core),
                    refl_case: Box::new(refl_core),
                    lhs: Box::new(lhs_core),
                    rhs: Box::new(rhs_core),
                    eq_proof: Box::new(eq_core),
                },
                res_ty,
            ))
        }
        SurfaceExpr::UnitTy => Ok((CoreTerm::UnitTy, Rc::new(Value::Universe(0)))),
        SurfaceExpr::Unit => Ok((CoreTerm::Unit, Rc::new(Value::UnitTy))),
        SurfaceExpr::Void => Ok((CoreTerm::Void, Rc::new(Value::Universe(0)))),
        SurfaceExpr::Absurd(proof, Some(ty)) => {
            let (t_core, _) = check_is_type(ctx, ty)?;
            let t_val = eval(&ctx.env, &t_core);
            let p_core = check(ctx, proof, &Rc::new(Value::Void))?;
            Ok((
                CoreTerm::Absurd {
                    target_ty: Box::new(t_core),
                    proof: Box::new(p_core),
                },
                t_val,
            ))
        }
        SurfaceExpr::Absurd(_, None) => Err(TypeError::CannotInfer {
            reason: "unannotated absurd requires an expected type".to_string(),
            expr: expr.clone(),
        }),
        SurfaceExpr::Either(left, right) => {
            let (l_core, u1) = check_is_type(ctx, left)?;
            let (r_core, u2) = check_is_type(ctx, right)?;
            Ok((
                CoreTerm::Either(Box::new(l_core), Box::new(r_core)),
                Rc::new(Value::Universe(u1.max(u2))),
            ))
        }
        SurfaceExpr::Inl(_) | SurfaceExpr::Inr(_) => Err(TypeError::CannotInfer {
            reason: "sum injection requires an expected Either type".to_string(),
            expr: expr.clone(),
        }),
        SurfaceExpr::Case {
            scrutinee,
            motive,
            left_var,
            left_body,
            right_var,
            right_body,
        } => {
            let (scrut_core, scrut_ty) = infer(ctx, scrutinee)?;
            let Value::Either(a, b) = scrut_ty.as_ref() else {
                return Err(TypeError::ExpectedEither {
                    found: val_to_surface(ctx, &scrut_ty),
                    expr: (**scrutinee).clone(),
                });
            };
            if let Some((z_var, mot_expr)) = motive {
                let mot_ctx = ctx.bind(z_var.clone(), scrut_ty.clone());
                let (mot_body_core, _) = check_is_type(&mot_ctx, mot_expr)?;
                let mot_core = CoreTerm::Lam {
                    name: z_var.clone(),
                    body: Box::new(mot_body_core),
                };
                let mot_val = eval(&ctx.env, &mot_core);
                let l_exp = do_app(mot_val.clone(), Rc::new(Value::Inl(Value::var(Lvl(ctx.depth)))));
                let l_core = check(&ctx.bind(left_var.clone(), a.clone()), left_body, &l_exp)?;
                let r_exp = do_app(mot_val.clone(), Rc::new(Value::Inr(Value::var(Lvl(ctx.depth)))));
                let r_core = check(&ctx.bind(right_var.clone(), b.clone()), right_body, &r_exp)?;
                let scrut_val = eval(&ctx.env, &scrut_core);
                let res_ty = do_app(mot_val, scrut_val);
                Ok((
                    CoreTerm::Case {
                        scrutinee: Box::new(scrut_core),
                        motive: Box::new(mot_core),
                        left_name: left_var.clone(),
                        left_body: Box::new(l_core),
                        right_name: right_var.clone(),
                        right_body: Box::new(r_core),
                    },
                    res_ty,
                ))
            } else {
                let (l_core, l_ty) = infer(&ctx.bind(left_var.clone(), a.clone()), left_body)?;
                let (r_core, r_ty) = infer(&ctx.bind(right_var.clone(), b.clone()), right_body)?;
                if !conv(ctx.depth, &l_ty, &r_ty) {
                    return Err(TypeError::BranchTypeMismatch {
                        left: val_to_surface(ctx, &l_ty),
                        right: val_to_surface(ctx, &r_ty),
                    });
                }
                let mot_core = CoreTerm::Lam {
                    name: "_".to_string(),
                    body: Box::new(quote(ctx.depth + 1, &l_ty)),
                };
                Ok((
                    CoreTerm::Case {
                        scrutinee: Box::new(scrut_core),
                        motive: Box::new(mot_core),
                        left_name: left_var.clone(),
                        left_body: Box::new(l_core),
                        right_name: right_var.clone(),
                        right_body: Box::new(r_core),
                    },
                    l_ty,
                ))
            }
        }
        SurfaceExpr::Ann(inner, ty) => {
            let (t_core, _) = check_is_type(ctx, ty)?;
            let t_val = eval(&ctx.env, &t_core);
            let e_core = check(ctx, inner, &t_val)?;
            Ok((e_core, t_val))
        }
        SurfaceExpr::Let {
            name,
            ty,
            value,
            body,
        } => {
            let (val_core, t_val, val_val) = elaborate_let_binding(ctx, ty, value)?;
            let ext = ctx.define(name.clone(), t_val, val_val);
            let (body_core, body_ty) = infer(&ext, body)?;
            Ok((
                CoreTerm::Let {
                    name: name.clone(),
                    val: Box::new(val_core),
                    body: Box::new(body_core),
                },
                body_ty,
            ))
        }
    }
}

pub fn check(
    ctx: &Context,
    expr: &SurfaceExpr,
    expected: &Rc<Value>,
) -> Result<CoreTerm, TypeError> {
    match expr {
        SurfaceExpr::Lam {
            param,
            param_ty,
            body,
        } => match expected.as_ref() {
            Value::Pi {
                domain, codomain, ..
            } => {
                check_binder_ann(ctx, param, param_ty, domain)?;
                let ext = ctx.bind(param.clone(), domain.clone());
                let cod_ty = apply_closure(codomain, Value::var(Lvl(ctx.depth)));
                let body_core = check(&ext, body, &cod_ty)?;
                Ok(CoreTerm::Lam {
                    name: param.clone(),
                    body: Box::new(body_core),
                })
            }
            _ => Err(TypeError::ExpectedPiForLambda {
                expected: val_to_surface(ctx, expected),
                expr: expr.clone(),
            }),
        },
        SurfaceExpr::Pair(left, right) => match expected.as_ref() {
            Value::Sigma {
                domain, codomain, ..
            } => {
                let l_core = check(ctx, left, domain)?;
                let l_val = eval(&ctx.env, &l_core);
                let r_ty = apply_closure(codomain, l_val);
                let r_core = check(ctx, right, &r_ty)?;
                Ok(CoreTerm::Pair(Box::new(l_core), Box::new(r_core)))
            }
            _ => match infer(ctx, expr) {
                Ok((_, found)) => Err(TypeError::TypeMismatch {
                    expected: val_to_surface(ctx, expected),
                    found: val_to_surface(ctx, &found),
                    context: format!("in pair '{}'", expr),
                }),
                Err(_) => Err(TypeError::CannotCheck {
                    expected: val_to_surface(ctx, expected),
                    reason: "pair constructor requires a Sigma/product type".to_string(),
                    expr: expr.clone(),
                }),
            },
        },
        SurfaceExpr::Refl => match expected.as_ref() {
            Value::Eq { lhs, rhs, .. } => {
                if conv(ctx.depth, lhs, rhs) {
                    Ok(CoreTerm::Refl)
                } else {
                    Err(TypeError::ConversionFailure {
                        expected: val_to_surface(ctx, lhs),
                        found: val_to_surface(ctx, rhs),
                        context: "in refl equality check".to_string(),
                    })
                }
            }
            _ => Err(TypeError::ExpectedEq {
                found: val_to_surface(ctx, expected),
                expr: expr.clone(),
            }),
        },
        SurfaceExpr::Inl(inner) => match expected.as_ref() {
            Value::Either(a, _) => {
                let core = check(ctx, inner, a)?;
                Ok(CoreTerm::Inl(Box::new(core)))
            }
            _ => Err(TypeError::CannotCheck {
                expected: val_to_surface(ctx, expected),
                reason: "left injection requires an Either type".to_string(),
                expr: expr.clone(),
            }),
        },
        SurfaceExpr::Inr(inner) => match expected.as_ref() {
            Value::Either(_, b) => {
                let core = check(ctx, inner, b)?;
                Ok(CoreTerm::Inr(Box::new(core)))
            }
            _ => Err(TypeError::CannotCheck {
                expected: val_to_surface(ctx, expected),
                reason: "right injection requires an Either type".to_string(),
                expr: expr.clone(),
            }),
        },
        SurfaceExpr::Case {
            scrutinee,
            motive: None,
            left_var,
            left_body,
            right_var,
            right_body,
        } => {
            let (scrut_core, scrut_ty) = infer(ctx, scrutinee)?;
            let Value::Either(a, b) = scrut_ty.as_ref() else {
                return Err(TypeError::ExpectedEither {
                    found: val_to_surface(ctx, &scrut_ty),
                    expr: (**scrutinee).clone(),
                });
            };
            let l_core = check(&ctx.bind(left_var.clone(), a.clone()), left_body, expected)?;
            let r_core = check(&ctx.bind(right_var.clone(), b.clone()), right_body, expected)?;
            let mot_core = CoreTerm::Lam {
                name: "_".to_string(),
                body: Box::new(quote(ctx.depth + 1, expected)),
            };
            Ok(CoreTerm::Case {
                scrutinee: Box::new(scrut_core),
                motive: Box::new(mot_core),
                left_name: left_var.clone(),
                left_body: Box::new(l_core),
                right_name: right_var.clone(),
                right_body: Box::new(r_core),
            })
        }
        SurfaceExpr::Absurd(proof, ann) => {
            if let Some(t) = ann {
                let (t_core, _) = check_is_type(ctx, t)?;
                let t_val = eval(&ctx.env, &t_core);
                if !conv(ctx.depth, &t_val, expected) {
                    return Err(TypeError::TypeMismatch {
                        expected: val_to_surface(ctx, expected),
                        found: val_to_surface(ctx, &t_val),
                        context: "in absurd type annotation".to_string(),
                    });
                }
            }
            let p_core = check(ctx, proof, &Rc::new(Value::Void))?;
            Ok(CoreTerm::Absurd {
                target_ty: Box::new(quote(ctx.depth, expected)),
                proof: Box::new(p_core),
            })
        }
        SurfaceExpr::Unit => {
            if matches!(expected.as_ref(), Value::UnitTy) {
                Ok(CoreTerm::Unit)
            } else {
                Err(TypeError::TypeMismatch {
                    expected: val_to_surface(ctx, expected),
                    found: SurfaceExpr::UnitTy,
                    context: "in unit value ()".to_string(),
                })
            }
        }
        SurfaceExpr::Let {
            name,
            ty,
            value,
            body,
        } => {
            let (val_core, t_val, val_val) = elaborate_let_binding(ctx, ty, value)?;
            let ext = ctx.define(name.clone(), t_val, val_val);
            let body_core = check(&ext, body, expected)?;
            Ok(CoreTerm::Let {
                name: name.clone(),
                val: Box::new(val_core),
                body: Box::new(body_core),
            })
        }
        _ => {
            let (core, inferred) = infer(ctx, expr)?;
            if conv(ctx.depth, &inferred, expected) {
                Ok(core)
            } else {
                Err(TypeError::TypeMismatch {
                    expected: val_to_surface(ctx, expected),
                    found: val_to_surface(ctx, &inferred),
                    context: format!("in expression '{}'", expr),
                })
            }
        }
    }
}

pub struct CheckedDecl {
    pub name: String,
    pub ty_core: CoreTerm,
    pub ty_val: Rc<Value>,
    pub body_core: Option<CoreTerm>,
    pub norm_surface: Option<SurfaceExpr>,
    pub ty_surface: SurfaceExpr,
}

pub fn check_program(
    decls: &[SurfaceDecl],
) -> Result<(Context, Vec<CheckedDecl>), (String, Span, TypeError)> {
    let mut ctx = Context::new();
    let mut out = Vec::with_capacity(decls.len());
    for decl in decls {
        match decl {
            SurfaceDecl::Axiom { name, ty, span } => {
                let (ty_core, _) =
                    check_is_type(&ctx, ty).map_err(|e| (name.clone(), *span, e))?;
                let ty_val = eval(&ctx.env, &ty_core);
                let ty_surface = core_to_surface(&quote(ctx.depth, &ty_val), &ctx.names);
                out.push(CheckedDecl {
                    name: name.clone(),
                    ty_core,
                    ty_val: ty_val.clone(),
                    body_core: None,
                    norm_surface: None,
                    ty_surface,
                });
                ctx = ctx.bind(name.clone(), ty_val);
            }
            SurfaceDecl::Def {
                name,
                ty,
                body,
                span,
            } => {
                let (ty_core, _) =
                    check_is_type(&ctx, ty).map_err(|e| (name.clone(), *span, e))?;
                let ty_val = eval(&ctx.env, &ty_core);
                let body_core =
                    check(&ctx, body, &ty_val).map_err(|e| (name.clone(), *span, e))?;
                let body_val = eval(&ctx.env, &body_core);
                let norm_core = quote_typed(ctx.depth, &ty_val, &body_val);
                let norm_surface = core_to_surface(&norm_core, &ctx.names);
                let ty_surface = core_to_surface(&quote(ctx.depth, &ty_val), &ctx.names);
                out.push(CheckedDecl {
                    name: name.clone(),
                    ty_core,
                    ty_val: ty_val.clone(),
                    body_core: Some(body_core),
                    norm_surface: Some(norm_surface),
                    ty_surface,
                });
                ctx = ctx.define(name.clone(), ty_val, body_val);
            }
        }
    }
    Ok((ctx, out))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::{parse_expr, parse_program};

    #[test]
    fn transparent_let_and_universe_hierarchy() {
        let src = "
            def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m
            theorem let_conv : Eq Nat 4 4 = let two = 2 in (refl : Eq Nat (add two two) 4)
            theorem type_level : Type 1 = Type
        ";
        let decls = parse_program(src).unwrap();
        let (_, checked) = check_program(&decls).unwrap();
        assert_eq!(checked.len(), 3);
    }

    #[test]
    fn dependent_pairs_case_and_induction() {
        let src = "
            def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m
            def cong : (A B : Type) -> (f : A -> B) -> (x y : A) -> Eq A x y -> Eq B (f x) (f y) =
              \\A B f x y p. J A (\\a b q. Eq B (f a) (f b)) (\\a. refl) x y p
            theorem add_zero_right : forall (n : Nat), Eq Nat (add n 0) n =
              \\n. natElim (\\k. Eq Nat (add k 0) k) refl (\\k ih. cong Nat Nat (\\x. succ x) (add k 0) k ih) n
            theorem dep_pair : (n : Nat) * Eq Nat (add n 0) n = (2, refl)
            def tag : Either Top Bot -> Nat = \\s.
              case s as z return Nat of inl u => 1 | inr v => absurd v
        ";
        let decls = parse_program(src).unwrap();
        let (_, checked) = check_program(&decls).unwrap();
        assert_eq!(checked.len(), 5);
    }

    #[test]
    fn rejects_ill_typed_dependent_terms() {
        let empty = Context::new();
        assert!(matches!(
            infer(&empty, &parse_expr("unknown").unwrap()).unwrap_err(),
            TypeError::UnboundVariable { .. }
        ));
        assert!(matches!(
            infer(&empty, &parse_expr("(Type 1 : Type)").unwrap()).unwrap_err(),
            TypeError::TypeMismatch { .. }
        ));
        assert!(matches!(
            infer(&empty, &parse_expr("(refl : Eq Nat 2 3)").unwrap()).unwrap_err(),
            TypeError::ConversionFailure { .. }
        ));
        assert!(matches!(
            infer(&empty, &parse_expr("0 1").unwrap()).unwrap_err(),
            TypeError::ExpectedPi { .. }
        ));
        assert!(matches!(
            infer(&empty, &parse_expr("fst 0").unwrap()).unwrap_err(),
            TypeError::ExpectedSigma { .. }
        ));
    }
}
