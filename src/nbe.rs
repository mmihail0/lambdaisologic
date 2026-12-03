use std::rc::Rc;

use crate::syntax::{CoreTerm, HoleId, Ix};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Lvl(pub usize);

#[derive(Debug, Clone, Default)]
pub struct Env {
    values: Vec<Rc<Value>>,
}

impl Env {
    pub fn new() -> Self {
        Self { values: Vec::new() }
    }

    pub fn extend(&self, val: Rc<Value>) -> Self {
        let mut next = self.values.clone();
        next.push(val);
        Self { values: next }
    }

    pub fn lookup(&self, ix: Ix) -> Rc<Value> {
        self.values[self.values.len() - 1 - ix.0].clone()
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }
}

#[derive(Debug, Clone)]
pub struct Closure {
    pub env: Env,
    pub body: CoreTerm,
}

#[derive(Debug, Clone)]
pub enum Value {
    Universe(usize),
    Pi {
        name: String,
        domain: Rc<Value>,
        codomain: Closure,
    },
    Lam {
        name: String,
        body: Closure,
    },
    Sigma {
        name: String,
        domain: Rc<Value>,
        codomain: Closure,
    },
    Pair(Rc<Value>, Rc<Value>),
    Nat,
    Zero,
    Succ(Rc<Value>),
    Eq {
        ty: Rc<Value>,
        lhs: Rc<Value>,
        rhs: Rc<Value>,
    },
    Refl,
    UnitTy,
    Unit,
    Void,
    Either(Rc<Value>, Rc<Value>),
    Inl(Rc<Value>),
    Inr(Rc<Value>),
    Neutral(Neutral),
}

impl Value {
    pub fn var(lvl: Lvl) -> Rc<Self> {
        Rc::new(Self::Neutral(Neutral::Var(lvl)))
    }
}

#[derive(Debug, Clone)]
pub enum Neutral {
    Var(Lvl),
    Hole {
        id: HoleId,
        name: String,
        args: Vec<Rc<Value>>,
    },
    App(Box<Neutral>, Rc<Value>),
    Fst(Box<Neutral>),
    Snd(Box<Neutral>),
    NatElim {
        motive: Rc<Value>,
        base: Rc<Value>,
        step: Rc<Value>,
        target: Box<Neutral>,
    },
    J {
        ty: Rc<Value>,
        motive: Rc<Value>,
        refl_case: Rc<Value>,
        lhs: Rc<Value>,
        rhs: Rc<Value>,
        eq_proof: Box<Neutral>,
    },
    Case {
        scrutinee: Box<Neutral>,
        motive: Rc<Value>,
        left_name: String,
        left_clo: Closure,
        right_name: String,
        right_clo: Closure,
    },
    Absurd {
        target_ty: Rc<Value>,
        proof: Box<Neutral>,
    },
}

pub fn apply_closure(clo: &Closure, arg: Rc<Value>) -> Rc<Value> {
    eval(&clo.env.extend(arg), &clo.body)
}

pub fn do_app(func: Rc<Value>, arg: Rc<Value>) -> Rc<Value> {
    match func.as_ref() {
        Value::Lam { body, .. } => apply_closure(body, arg),
        Value::Neutral(n) => Rc::new(Value::Neutral(Neutral::App(Box::new(n.clone()), arg))),
        _ => unreachable!(),
    }
}

pub fn do_fst(val: Rc<Value>) -> Rc<Value> {
    match val.as_ref() {
        Value::Pair(left, _) => left.clone(),
        Value::Neutral(n) => Rc::new(Value::Neutral(Neutral::Fst(Box::new(n.clone())))),
        _ => unreachable!(),
    }
}

pub fn do_snd(val: Rc<Value>) -> Rc<Value> {
    match val.as_ref() {
        Value::Pair(_, right) => right.clone(),
        Value::Neutral(n) => Rc::new(Value::Neutral(Neutral::Snd(Box::new(n.clone())))),
        _ => unreachable!(),
    }
}

pub fn do_nat_elim(
    motive: Rc<Value>,
    base: Rc<Value>,
    step: Rc<Value>,
    target: Rc<Value>,
) -> Rc<Value> {
    match target.as_ref() {
        Value::Zero => base,
        Value::Succ(pred) => {
            let ih = do_nat_elim(motive, base, step.clone(), pred.clone());
            do_app(do_app(step, pred.clone()), ih)
        }
        Value::Neutral(n) => Rc::new(Value::Neutral(Neutral::NatElim {
            motive,
            base,
            step,
            target: Box::new(n.clone()),
        })),
        _ => unreachable!(),
    }
}

pub fn do_j(
    ty: Rc<Value>,
    motive: Rc<Value>,
    refl_case: Rc<Value>,
    lhs: Rc<Value>,
    rhs: Rc<Value>,
    eq_proof: Rc<Value>,
) -> Rc<Value> {
    match eq_proof.as_ref() {
        Value::Refl => do_app(refl_case, lhs),
        Value::Neutral(n) => Rc::new(Value::Neutral(Neutral::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof: Box::new(n.clone()),
        })),
        _ => unreachable!(),
    }
}

pub fn do_case(
    scrutinee: Rc<Value>,
    motive: Rc<Value>,
    left_name: String,
    left_clo: Closure,
    right_name: String,
    right_clo: Closure,
) -> Rc<Value> {
    match scrutinee.as_ref() {
        Value::Inl(v) => apply_closure(&left_clo, v.clone()),
        Value::Inr(v) => apply_closure(&right_clo, v.clone()),
        Value::Neutral(n) => Rc::new(Value::Neutral(Neutral::Case {
            scrutinee: Box::new(n.clone()),
            motive,
            left_name,
            left_clo,
            right_name,
            right_clo,
        })),
        _ => unreachable!(),
    }
}

pub fn do_absurd(target_ty: Rc<Value>, proof: Rc<Value>) -> Rc<Value> {
    match proof.as_ref() {
        Value::Neutral(n) => Rc::new(Value::Neutral(Neutral::Absurd {
            target_ty,
            proof: Box::new(n.clone()),
        })),
        _ => unreachable!(),
    }
}

pub fn eval(env: &Env, term: &CoreTerm) -> Rc<Value> {
    match term {
        CoreTerm::Var(ix) => env.lookup(*ix),
        CoreTerm::Hole { id, name, args } => Rc::new(Value::Neutral(Neutral::Hole {
            id: *id,
            name: name.clone(),
            args: args.iter().map(|a| eval(env, a)).collect(),
        })),
        CoreTerm::Ann(expr, _) => eval(env, expr),
        CoreTerm::Universe(u) => Rc::new(Value::Universe(*u)),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => Rc::new(Value::Pi {
            name: name.clone(),
            domain: eval(env, domain),
            codomain: Closure {
                env: env.clone(),
                body: (**codomain).clone(),
            },
        }),
        CoreTerm::Lam { name, body } => Rc::new(Value::Lam {
            name: name.clone(),
            body: Closure {
                env: env.clone(),
                body: (**body).clone(),
            },
        }),
        CoreTerm::App(func, arg) => do_app(eval(env, func), eval(env, arg)),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => Rc::new(Value::Sigma {
            name: name.clone(),
            domain: eval(env, domain),
            codomain: Closure {
                env: env.clone(),
                body: (**codomain).clone(),
            },
        }),
        CoreTerm::Pair(left, right) => Rc::new(Value::Pair(eval(env, left), eval(env, right))),
        CoreTerm::Fst(inner) => do_fst(eval(env, inner)),
        CoreTerm::Snd(inner) => do_snd(eval(env, inner)),
        CoreTerm::Nat => Rc::new(Value::Nat),
        CoreTerm::Zero => Rc::new(Value::Zero),
        CoreTerm::Succ(inner) => Rc::new(Value::Succ(eval(env, inner))),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => do_nat_elim(
            eval(env, motive),
            eval(env, base),
            eval(env, step),
            eval(env, target),
        ),
        CoreTerm::Eq { ty, lhs, rhs } => Rc::new(Value::Eq {
            ty: eval(env, ty),
            lhs: eval(env, lhs),
            rhs: eval(env, rhs),
        }),
        CoreTerm::Refl => Rc::new(Value::Refl),
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => do_j(
            eval(env, ty),
            eval(env, motive),
            eval(env, refl_case),
            eval(env, lhs),
            eval(env, rhs),
            eval(env, eq_proof),
        ),
        CoreTerm::UnitTy => Rc::new(Value::UnitTy),
        CoreTerm::Unit => Rc::new(Value::Unit),
        CoreTerm::Void => Rc::new(Value::Void),
        CoreTerm::Absurd { target_ty, proof } => {
            do_absurd(eval(env, target_ty), eval(env, proof))
        }
        CoreTerm::Either(left, right) => {
            Rc::new(Value::Either(eval(env, left), eval(env, right)))
        }
        CoreTerm::Inl(inner) => Rc::new(Value::Inl(eval(env, inner))),
        CoreTerm::Inr(inner) => Rc::new(Value::Inr(eval(env, inner))),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => do_case(
            eval(env, scrutinee),
            eval(env, motive),
            left_name.clone(),
            Closure {
                env: env.clone(),
                body: (**left_body).clone(),
            },
            right_name.clone(),
            Closure {
                env: env.clone(),
                body: (**right_body).clone(),
            },
        ),
        CoreTerm::Let { val, body, .. } => {
            let v = eval(env, val);
            eval(&env.extend(v), body)
        }
    }
}

fn quote_neutral(depth: usize, neutral: &Neutral) -> CoreTerm {
    match neutral {
        Neutral::Var(Lvl(l)) => CoreTerm::Var(Ix(depth - 1 - *l)),
        Neutral::Hole { id, name, args } => CoreTerm::Hole {
            id: *id,
            name: name.clone(),
            args: args.iter().map(|v| quote(depth, v)).collect(),
        },
        Neutral::App(func, arg) => {
            CoreTerm::App(Box::new(quote_neutral(depth, func)), Box::new(quote(depth, arg)))
        }
        Neutral::Fst(inner) => CoreTerm::Fst(Box::new(quote_neutral(depth, inner))),
        Neutral::Snd(inner) => CoreTerm::Snd(Box::new(quote_neutral(depth, inner))),
        Neutral::NatElim {
            motive,
            base,
            step,
            target,
        } => CoreTerm::NatElim {
            motive: Box::new(quote(depth, motive)),
            base: Box::new(quote(depth, base)),
            step: Box::new(quote(depth, step)),
            target: Box::new(quote_neutral(depth, target)),
        },
        Neutral::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => CoreTerm::J {
            ty: Box::new(quote(depth, ty)),
            motive: Box::new(quote(depth, motive)),
            refl_case: Box::new(quote(depth, refl_case)),
            lhs: Box::new(quote(depth, lhs)),
            rhs: Box::new(quote(depth, rhs)),
            eq_proof: Box::new(quote_neutral(depth, eq_proof)),
        },
        Neutral::Case {
            scrutinee,
            motive,
            left_name,
            left_clo,
            right_name,
            right_clo,
        } => {
            let var = Value::var(Lvl(depth));
            let lb = quote(depth + 1, &apply_closure(left_clo, var.clone()));
            let rb = quote(depth + 1, &apply_closure(right_clo, var));
            CoreTerm::Case {
                scrutinee: Box::new(quote_neutral(depth, scrutinee)),
                motive: Box::new(quote(depth, motive)),
                left_name: left_name.clone(),
                left_body: Box::new(lb),
                right_name: right_name.clone(),
                right_body: Box::new(rb),
            }
        }
        Neutral::Absurd { target_ty, proof } => CoreTerm::Absurd {
            target_ty: Box::new(quote(depth, target_ty)),
            proof: Box::new(quote_neutral(depth, proof)),
        },
    }
}

pub fn quote(depth: usize, val: &Rc<Value>) -> CoreTerm {
    match val.as_ref() {
        Value::Universe(u) => CoreTerm::Universe(*u),
        Value::Pi {
            name,
            domain,
            codomain,
        } => {
            let v = Value::var(Lvl(depth));
            CoreTerm::Pi {
                name: name.clone(),
                domain: Box::new(quote(depth, domain)),
                codomain: Box::new(quote(depth + 1, &apply_closure(codomain, v))),
            }
        }
        Value::Lam { name, body } => {
            let v = Value::var(Lvl(depth));
            CoreTerm::Lam {
                name: name.clone(),
                body: Box::new(quote(depth + 1, &apply_closure(body, v))),
            }
        }
        Value::Sigma {
            name,
            domain,
            codomain,
        } => {
            let v = Value::var(Lvl(depth));
            CoreTerm::Sigma {
                name: name.clone(),
                domain: Box::new(quote(depth, domain)),
                codomain: Box::new(quote(depth + 1, &apply_closure(codomain, v))),
            }
        }
        Value::Pair(left, right) => {
            CoreTerm::Pair(Box::new(quote(depth, left)), Box::new(quote(depth, right)))
        }
        Value::Nat => CoreTerm::Nat,
        Value::Zero => CoreTerm::Zero,
        Value::Succ(inner) => CoreTerm::Succ(Box::new(quote(depth, inner))),
        Value::Eq { ty, lhs, rhs } => CoreTerm::Eq {
            ty: Box::new(quote(depth, ty)),
            lhs: Box::new(quote(depth, lhs)),
            rhs: Box::new(quote(depth, rhs)),
        },
        Value::Refl => CoreTerm::Refl,
        Value::UnitTy => CoreTerm::UnitTy,
        Value::Unit => CoreTerm::Unit,
        Value::Void => CoreTerm::Void,
        Value::Either(left, right) => {
            CoreTerm::Either(Box::new(quote(depth, left)), Box::new(quote(depth, right)))
        }
        Value::Inl(inner) => CoreTerm::Inl(Box::new(quote(depth, inner))),
        Value::Inr(inner) => CoreTerm::Inr(Box::new(quote(depth, inner))),
        Value::Neutral(n) => quote_neutral(depth, n),
    }
}

pub fn quote_typed(depth: usize, ty: &Rc<Value>, val: &Rc<Value>) -> CoreTerm {
    if matches!(val.as_ref(), Value::Neutral(Neutral::Hole { .. })) {
        return quote(depth, val);
    }
    match ty.as_ref() {
        Value::Pi {
            name,
            codomain,
            ..
        } => {
            let arg = Value::var(Lvl(depth));
            let res_ty = apply_closure(codomain, arg.clone());
            let res_val = do_app(val.clone(), arg);
            let binder_name = match val.as_ref() {
                Value::Lam { name: lam_name, .. } => lam_name.clone(),
                _ => name.clone(),
            };
            CoreTerm::Lam {
                name: binder_name,
                body: Box::new(quote_typed(depth + 1, &res_ty, &res_val)),
            }
        }
        Value::Sigma {
            domain, codomain, ..
        } => {
            let fst_val = do_fst(val.clone());
            let snd_ty = apply_closure(codomain, fst_val.clone());
            let snd_val = do_snd(val.clone());
            CoreTerm::Pair(
                Box::new(quote_typed(depth, domain, &fst_val)),
                Box::new(quote_typed(depth, &snd_ty, &snd_val)),
            )
        }
        Value::UnitTy => CoreTerm::Unit,
        _ => quote(depth, val),
    }
}

fn conv_neutral(depth: usize, a: &Neutral, b: &Neutral) -> bool {
    match (a, b) {
        (Neutral::Var(l1), Neutral::Var(l2)) => l1 == l2,
        (
            Neutral::Hole {
                id: id1, args: a1, ..
            },
            Neutral::Hole {
                id: id2, args: a2, ..
            },
        ) => {
            id1 == id2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x, y)| conv(depth, x, y))
        }
        (Neutral::App(f1, a1), Neutral::App(f2, a2)) => {
            conv_neutral(depth, f1, f2) && conv(depth, a1, a2)
        }
        (Neutral::Fst(n1), Neutral::Fst(n2)) | (Neutral::Snd(n1), Neutral::Snd(n2)) => {
            conv_neutral(depth, n1, n2)
        }
        (
            Neutral::NatElim {
                motive: m1,
                base: b1,
                step: s1,
                target: t1,
            },
            Neutral::NatElim {
                motive: m2,
                base: b2,
                step: s2,
                target: t2,
            },
        ) => {
            conv(depth, m1, m2)
                && conv(depth, b1, b2)
                && conv(depth, s1, s2)
                && conv_neutral(depth, t1, t2)
        }
        (
            Neutral::J {
                ty: t1,
                motive: m1,
                refl_case: r1,
                lhs: l1,
                rhs: rh1,
                eq_proof: p1,
            },
            Neutral::J {
                ty: t2,
                motive: m2,
                refl_case: r2,
                lhs: l2,
                rhs: rh2,
                eq_proof: p2,
            },
        ) => {
            conv(depth, t1, t2)
                && conv(depth, m1, m2)
                && conv(depth, r1, r2)
                && conv(depth, l1, l2)
                && conv(depth, rh1, rh2)
                && conv_neutral(depth, p1, p2)
        }
        (
            Neutral::Case {
                scrutinee: s1,
                motive: m1,
                left_clo: lc1,
                right_clo: rc1,
                ..
            },
            Neutral::Case {
                scrutinee: s2,
                motive: m2,
                left_clo: lc2,
                right_clo: rc2,
                ..
            },
        ) => {
            let v = Value::var(Lvl(depth));
            conv_neutral(depth, s1, s2)
                && conv(depth, m1, m2)
                && conv(
                    depth + 1,
                    &apply_closure(lc1, v.clone()),
                    &apply_closure(lc2, v.clone()),
                )
                && conv(depth + 1, &apply_closure(rc1, v.clone()), &apply_closure(rc2, v))
        }
        (
            Neutral::Absurd {
                target_ty: t1,
                proof: p1,
            },
            Neutral::Absurd {
                target_ty: t2,
                proof: p2,
            },
        ) => conv(depth, t1, t2) && conv_neutral(depth, p1, p2),
        _ => false,
    }
}

pub fn conv(depth: usize, a: &Rc<Value>, b: &Rc<Value>) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    match (a.as_ref(), b.as_ref()) {
        (Value::Universe(u1), Value::Universe(u2)) => u1 == u2,
        (
            Value::Pi {
                domain: d1,
                codomain: c1,
                ..
            },
            Value::Pi {
                domain: d2,
                codomain: c2,
                ..
            },
        ) => {
            let v = Value::var(Lvl(depth));
            conv(depth, d1, d2)
                && conv(
                    depth + 1,
                    &apply_closure(c1, v.clone()),
                    &apply_closure(c2, v),
                )
        }
        (Value::Lam { body: b1, .. }, Value::Lam { body: b2, .. }) => {
            let v = Value::var(Lvl(depth));
            conv(
                depth + 1,
                &apply_closure(b1, v.clone()),
                &apply_closure(b2, v),
            )
        }
        (Value::Lam { body, .. }, Value::Neutral(_)) => {
            let v = Value::var(Lvl(depth));
            conv(depth + 1, &apply_closure(body, v.clone()), &do_app(b.clone(), v))
        }
        (Value::Neutral(_), Value::Lam { body, .. }) => {
            let v = Value::var(Lvl(depth));
            conv(depth + 1, &do_app(a.clone(), v.clone()), &apply_closure(body, v))
        }
        (
            Value::Sigma {
                domain: d1,
                codomain: c1,
                ..
            },
            Value::Sigma {
                domain: d2,
                codomain: c2,
                ..
            },
        ) => {
            let v = Value::var(Lvl(depth));
            conv(depth, d1, d2)
                && conv(
                    depth + 1,
                    &apply_closure(c1, v.clone()),
                    &apply_closure(c2, v),
                )
        }
        (Value::Pair(l1, r1), Value::Pair(l2, r2)) => conv(depth, l1, l2) && conv(depth, r1, r2),
        (Value::Pair(l, r), Value::Neutral(_)) => {
            conv(depth, l, &do_fst(b.clone())) && conv(depth, r, &do_snd(b.clone()))
        }
        (Value::Neutral(_), Value::Pair(l, r)) => {
            conv(depth, &do_fst(a.clone()), l) && conv(depth, &do_snd(a.clone()), r)
        }
        (Value::Nat, Value::Nat)
        | (Value::Zero, Value::Zero)
        | (Value::Refl, Value::Refl)
        | (Value::UnitTy, Value::UnitTy)
        | (Value::Unit, Value::Unit)
        | (Value::Void, Value::Void) => true,
        (Value::Succ(a1), Value::Succ(a2))
        | (Value::Inl(a1), Value::Inl(a2))
        | (Value::Inr(a1), Value::Inr(a2)) => conv(depth, a1, a2),
        (
            Value::Eq {
                ty: t1,
                lhs: l1,
                rhs: r1,
            },
            Value::Eq {
                ty: t2,
                lhs: l2,
                rhs: r2,
            },
        ) => conv(depth, t1, t2) && conv(depth, l1, l2) && conv(depth, r1, r2),
        (Value::Either(l1, r1), Value::Either(l2, r2)) => {
            conv(depth, l1, l2) && conv(depth, r1, r2)
        }
        (Value::Neutral(n1), Value::Neutral(n2)) => conv_neutral(depth, n1, n2),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::core_to_surface;

    #[test]
    fn eval_and_quote_de_bruijn_roundtrip() {
        let k = CoreTerm::Lam {
            name: "x".to_string(),
            body: Box::new(CoreTerm::Lam {
                name: "y".to_string(),
                body: Box::new(CoreTerm::Var(Ix(1))),
            }),
        };
        let v = eval(&Env::new(), &k);
        assert_eq!(quote(0, &v), k);
        assert_eq!(core_to_surface(&quote(0, &v), &[]).to_string(), "\\x. \\y. x");

        let shadowed = CoreTerm::Lam {
            name: "x".to_string(),
            body: Box::new(CoreTerm::Lam {
                name: "x".to_string(),
                body: Box::new(CoreTerm::Var(Ix(1))),
            }),
        };
        let sv = eval(&Env::new(), &shadowed);
        assert_eq!(
            core_to_surface(&quote(0, &sv), &[]).to_string(),
            "\\x. \\x1. x"
        );
    }

    #[test]
    fn eta_equality_and_typed_quotation() {
        let f_var = Value::var(Lvl(0));
        let eta_f = Rc::new(Value::Lam {
            name: "x".to_string(),
            body: Closure {
                env: Env::new().extend(f_var.clone()),
                body: CoreTerm::App(Box::new(CoreTerm::Var(Ix(1))), Box::new(CoreTerm::Var(Ix(0)))),
            },
        });
        assert!(conv(1, &f_var, &eta_f));
        assert!(conv(1, &eta_f, &f_var));

        let p_var = Value::var(Lvl(0));
        let eta_p = Rc::new(Value::Pair(do_fst(p_var.clone()), do_snd(p_var.clone())));
        assert!(conv(1, &p_var, &eta_p));

        let pi_ty = Rc::new(Value::Pi {
            name: "x".to_string(),
            domain: Rc::new(Value::Nat),
            codomain: Closure {
                env: Env::new(),
                body: CoreTerm::Nat,
            },
        });
        let quoted_eta = quote_typed(1, &pi_ty, &f_var);
        assert_eq!(
            core_to_surface(&quoted_eta, &["f".to_string()]).to_string(),
            "\\x. f x"
        );

        let quoted_unit = quote_typed(0, &Rc::new(Value::UnitTy), &Value::var(Lvl(0)));
        assert_eq!(quoted_unit, CoreTerm::Unit);
    }

    #[test]
    fn nat_elim_and_j_reduction_and_stuck_neutrals() {
        let add_core = CoreTerm::Lam {
            name: "m".to_string(),
            body: Box::new(CoreTerm::Lam {
                name: "n".to_string(),
                body: Box::new(CoreTerm::NatElim {
                    motive: Box::new(CoreTerm::Lam {
                        name: "_".to_string(),
                        body: Box::new(CoreTerm::Nat),
                    }),
                    base: Box::new(CoreTerm::Var(Ix(0))),
                    step: Box::new(CoreTerm::Lam {
                        name: "_".to_string(),
                        body: Box::new(CoreTerm::Lam {
                            name: "rec".to_string(),
                            body: Box::new(CoreTerm::Succ(Box::new(CoreTerm::Var(Ix(0))))),
                        }),
                    }),
                    target: Box::new(CoreTerm::Var(Ix(1))),
                }),
            }),
        };
        let add_val = eval(&Env::new(), &add_core);
        let two = Rc::new(Value::Succ(Rc::new(Value::Succ(Rc::new(Value::Zero)))));
        let four_val = do_app(do_app(add_val.clone(), two.clone()), two);
        let four_core = quote(0, &four_val);
        assert_eq!(core_to_surface(&four_core, &[]).to_string(), "4");

        let stuck_add = do_app(do_app(add_val, Value::var(Lvl(0))), Rc::new(Value::Zero));
        assert!(matches!(stuck_add.as_ref(), Value::Neutral(Neutral::NatElim { .. })));

        let j_refl = do_j(
            Rc::new(Value::Nat),
            Rc::new(Value::Lam {
                name: "x".to_string(),
                body: Closure {
                    env: Env::new(),
                    body: CoreTerm::Universe(0),
                },
            }),
            Rc::new(Value::Lam {
                name: "x".to_string(),
                body: Closure {
                    env: Env::new(),
                    body: CoreTerm::Succ(Box::new(CoreTerm::Var(Ix(0)))),
                },
            }),
            Rc::new(Value::Zero),
            Rc::new(Value::Zero),
            Rc::new(Value::Refl),
        );
        assert!(matches!(j_refl.as_ref(), Value::Succ(inner) if matches!(inner.as_ref(), Value::Zero)));

        let j_stuck = do_j(
            Rc::new(Value::Nat),
            Value::var(Lvl(0)),
            Value::var(Lvl(1)),
            Rc::new(Value::Zero),
            Rc::new(Value::Zero),
            Value::var(Lvl(2)),
        );
        assert!(matches!(j_stuck.as_ref(), Value::Neutral(Neutral::J { .. })));
    }
}
