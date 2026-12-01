use std::collections::BTreeSet;
use std::fmt;
use std::rc::Rc;

use crate::nbe::{eval, quote_typed, Value};
use crate::syntax::{core_to_surface, surface_free_vars, SurfaceExpr};
use crate::typecheck::{check, check_is_type, Context};

pub const DEFAULT_SEARCH_DEPTH: usize = 32;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchError {
    NonPropositional(String),
}

impl fmt::Display for SearchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SearchError::NonPropositional(msg) => write!(f, "{}", msg),
        }
    }
}

impl std::error::Error for SearchError {}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PropType {
    Atom(String),
    Arrow(Box<PropType>, Box<PropType>),
    Prod(Box<PropType>, Box<PropType>),
    Sum(Box<PropType>, Box<PropType>),
    Top,
    Bot,
}

impl PropType {
    fn to_surface(&self) -> SurfaceExpr {
        match self {
            PropType::Atom(name) => SurfaceExpr::var(name),
            PropType::Arrow(a, b) => SurfaceExpr::arrow(a.to_surface(), b.to_surface()),
            PropType::Prod(a, b) => SurfaceExpr::prod(a.to_surface(), b.to_surface()),
            PropType::Sum(a, b) => SurfaceExpr::either(a.to_surface(), b.to_surface()),
            PropType::Top => SurfaceExpr::UnitTy,
            PropType::Bot => SurfaceExpr::Void,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum PropTerm {
    Var(String),
    Lam(String, Option<PropType>, Box<PropTerm>),
    App(Box<PropTerm>, Box<PropTerm>),
    Pair(Box<PropTerm>, Box<PropTerm>),
    Fst(Box<PropTerm>),
    Snd(Box<PropTerm>),
    Inl(Box<PropTerm>),
    Inr(Box<PropTerm>),
    Case {
        scrutinee: Box<PropTerm>,
        left_var: String,
        left_body: Box<PropTerm>,
        right_var: String,
        right_body: Box<PropTerm>,
    },
    Unit,
    Absurd(Box<PropTerm>),
}

impl PropTerm {
    fn to_surface(&self) -> SurfaceExpr {
        match self {
            PropTerm::Var(name) => SurfaceExpr::var(name),
            PropTerm::Lam(param, param_ty, body) => SurfaceExpr::lam(
                param,
                param_ty.as_ref().map(PropType::to_surface),
                body.to_surface(),
            ),
            PropTerm::App(f, a) => SurfaceExpr::app(f.to_surface(), a.to_surface()),
            PropTerm::Pair(l, r) => SurfaceExpr::pair(l.to_surface(), r.to_surface()),
            PropTerm::Fst(e) => SurfaceExpr::fst(e.to_surface()),
            PropTerm::Snd(e) => SurfaceExpr::snd(e.to_surface()),
            PropTerm::Inl(e) => SurfaceExpr::inl(e.to_surface()),
            PropTerm::Inr(e) => SurfaceExpr::inr(e.to_surface()),
            PropTerm::Case {
                scrutinee,
                left_var,
                left_body,
                right_var,
                right_body,
            } => SurfaceExpr::Case {
                scrutinee: Box::new(scrutinee.to_surface()),
                motive: None,
                left_var: left_var.clone(),
                left_body: Box::new(left_body.to_surface()),
                right_var: right_var.clone(),
                right_body: Box::new(right_body.to_surface()),
            },
            PropTerm::Unit => SurfaceExpr::Unit,
            PropTerm::Absurd(e) => SurfaceExpr::absurd(e.to_surface(), None),
        }
    }
}

fn surface_to_prop(expr: &SurfaceExpr, bound: &BTreeSet<String>) -> Result<PropType, SearchError> {
    match expr {
        SurfaceExpr::Var(name) => {
            if bound.contains(name) {
                Err(SearchError::NonPropositional(format!(
                    "dependent variable '{}' is outside propositional proof search",
                    name
                )))
            } else {
                Ok(PropType::Atom(name.clone()))
            }
        }
        SurfaceExpr::UnitTy => Ok(PropType::Top),
        SurfaceExpr::Void => Ok(PropType::Bot),
        SurfaceExpr::Either(l, r) => Ok(PropType::Sum(
            Box::new(surface_to_prop(l, bound)?),
            Box::new(surface_to_prop(r, bound)?),
        )),
        SurfaceExpr::Pi {
            param,
            domain,
            codomain,
        } => {
            if param != "_" && surface_free_vars(codomain).contains(param) {
                return Err(SearchError::NonPropositional(
                    "dependent Pi type is outside propositional proof search".to_string(),
                ));
            }
            let d = surface_to_prop(domain, bound)?;
            let mut next_bound = bound.clone();
            if param != "_" {
                next_bound.insert(param.clone());
            }
            let c = surface_to_prop(codomain, &next_bound)?;
            Ok(PropType::Arrow(Box::new(d), Box::new(c)))
        }
        SurfaceExpr::Sigma {
            param,
            domain,
            codomain,
        } => {
            if param != "_" && surface_free_vars(codomain).contains(param) {
                return Err(SearchError::NonPropositional(
                    "dependent Sigma type is outside propositional proof search".to_string(),
                ));
            }
            let d = surface_to_prop(domain, bound)?;
            let mut next_bound = bound.clone();
            if param != "_" {
                next_bound.insert(param.clone());
            }
            let c = surface_to_prop(codomain, &next_bound)?;
            Ok(PropType::Prod(Box::new(d), Box::new(c)))
        }
        _ => Err(SearchError::NonPropositional(format!(
            "expression '{}' is outside the non-dependent propositional fragment",
            expr
        ))),
    }
}

fn collect_atoms(prop: &PropType, atoms: &mut BTreeSet<String>) {
    match prop {
        PropType::Atom(name) => {
            atoms.insert(name.clone());
        }
        PropType::Arrow(a, b) | PropType::Prod(a, b) | PropType::Sum(a, b) => {
            collect_atoms(a, atoms);
            collect_atoms(b, atoms);
        }
        PropType::Top | PropType::Bot => {}
    }
}

#[derive(Clone)]
struct Hyp {
    term: PropTerm,
    ty: PropType,
}

fn fresh_name(counter: &mut usize, prefix: &str) -> String {
    let name = format!("{}{}", prefix, *counter);
    *counter += 1;
    name
}

fn immediate_proof(hyps: &[Hyp], goal: &PropType) -> Option<PropTerm> {
    if *goal == PropType::Top {
        return Some(PropTerm::Unit);
    }
    if let Some(bot_hyp) = hyps.iter().find(|h| h.ty == PropType::Bot) {
        return Some(if *goal == PropType::Bot {
            bot_hyp.term.clone()
        } else {
            PropTerm::Absurd(Box::new(bot_hyp.term.clone()))
        });
    }
    if let Some(match_hyp) = hyps.iter().find(|h| &h.ty == goal) {
        return Some(match_hyp.term.clone());
    }
    None
}

fn reduce_left_invertible(
    hyps: &mut Vec<Hyp>,
    goal: &PropType,
    counter: &mut usize,
) -> Option<PropTerm> {
    loop {
        if let Some(proof) = immediate_proof(hyps, goal) {
            return Some(proof);
        }
        let mut changed = false;
        for i in 0..hyps.len() {
            match &hyps[i].ty {
                PropType::Top => {
                    hyps.remove(i);
                    changed = true;
                    break;
                }
                PropType::Prod(_, _) => {
                    let hyp = hyps.remove(i);
                    if let PropType::Prod(a, b) = hyp.ty {
                        hyps.push(Hyp {
                            term: PropTerm::Fst(Box::new(hyp.term.clone())),
                            ty: *a,
                        });
                        hyps.push(Hyp {
                            term: PropTerm::Snd(Box::new(hyp.term)),
                            ty: *b,
                        });
                    }
                    changed = true;
                    break;
                }
                PropType::Arrow(p, _) if **p == PropType::Top => {
                    let hyp = hyps.remove(i);
                    if let PropType::Arrow(_, q) = hyp.ty {
                        hyps.push(Hyp {
                            term: PropTerm::App(Box::new(hyp.term), Box::new(PropTerm::Unit)),
                            ty: *q,
                        });
                    }
                    changed = true;
                    break;
                }
                PropType::Arrow(p, _) if **p == PropType::Bot => {
                    hyps.remove(i);
                    changed = true;
                    break;
                }
                PropType::Arrow(p, _) if matches!(p.as_ref(), PropType::Prod(_, _)) => {
                    let hyp = hyps.remove(i);
                    if let PropType::Arrow(p_box, q) = hyp.ty {
                        if let PropType::Prod(c, d) = *p_box {
                            let xc = fresh_name(counter, "x");
                            let xd = fresh_name(counter, "x");
                            let pair_term = PropTerm::Pair(
                                Box::new(PropTerm::Var(xc.clone())),
                                Box::new(PropTerm::Var(xd.clone())),
                            );
                            let curried = PropTerm::Lam(
                                xc,
                                Some((*c).clone()),
                                Box::new(PropTerm::Lam(
                                    xd,
                                    Some((*d).clone()),
                                    Box::new(PropTerm::App(
                                        Box::new(hyp.term),
                                        Box::new(pair_term),
                                    )),
                                )),
                            );
                            hyps.push(Hyp {
                                term: curried,
                                ty: PropType::Arrow(c, Box::new(PropType::Arrow(d, q))),
                            });
                        }
                    }
                    changed = true;
                    break;
                }
                PropType::Arrow(p, _) if matches!(p.as_ref(), PropType::Sum(_, _)) => {
                    let hyp = hyps.remove(i);
                    if let PropType::Arrow(p_box, q) = hyp.ty {
                        if let PropType::Sum(c, d) = *p_box {
                            let xc = fresh_name(counter, "x");
                            let xd = fresh_name(counter, "x");
                            let left_fn = PropTerm::Lam(
                                xc.clone(),
                                Some((*c).clone()),
                                Box::new(PropTerm::App(
                                    Box::new(hyp.term.clone()),
                                    Box::new(PropTerm::Inl(Box::new(PropTerm::Var(xc)))),
                                )),
                            );
                            let right_fn = PropTerm::Lam(
                                xd.clone(),
                                Some((*d).clone()),
                                Box::new(PropTerm::App(
                                    Box::new(hyp.term),
                                    Box::new(PropTerm::Inr(Box::new(PropTerm::Var(xd)))),
                                )),
                            );
                            hyps.push(Hyp {
                                term: left_fn,
                                ty: PropType::Arrow(c, q.clone()),
                            });
                            hyps.push(Hyp {
                                term: right_fn,
                                ty: PropType::Arrow(d, q),
                            });
                        }
                    }
                    changed = true;
                    break;
                }
                PropType::Arrow(p, _) if matches!(p.as_ref(), PropType::Atom(_)) => {
                    let atom_match = hyps
                        .iter()
                        .enumerate()
                        .find(|(j, h)| *j != i && h.ty == **p)
                        .map(|(_, h)| h.term.clone());
                    if let Some(arg_term) = atom_match {
                        let hyp = hyps.remove(i);
                        if let PropType::Arrow(_, q) = hyp.ty {
                            hyps.push(Hyp {
                                term: PropTerm::App(Box::new(hyp.term), Box::new(arg_term)),
                                ty: *q,
                            });
                        }
                        changed = true;
                        break;
                    }
                }
                _ => {}
            }
        }
        if !changed {
            return None;
        }
    }
}

fn search_sequent(
    mut hyps: Vec<Hyp>,
    goal: &PropType,
    depth: usize,
    counter: &mut usize,
) -> Option<PropTerm> {
    if let Some(proof) = immediate_proof(&hyps, goal) {
        return Some(proof);
    }
    if depth == 0 {
        return None;
    }

    match goal {
        PropType::Arrow(a, b) => {
            let x = fresh_name(counter, "x");
            hyps.push(Hyp {
                term: PropTerm::Var(x.clone()),
                ty: (**a).clone(),
            });
            let body = search_sequent(hyps, b, depth - 1, counter)?;
            return Some(PropTerm::Lam(x, Some((**a).clone()), Box::new(body)));
        }
        PropType::Prod(a, b) => {
            let left = search_sequent(hyps.clone(), a, depth - 1, counter)?;
            let right = search_sequent(hyps, b, depth - 1, counter)?;
            return Some(PropTerm::Pair(Box::new(left), Box::new(right)));
        }
        _ => {}
    }

    if let Some(proof) = reduce_left_invertible(&mut hyps, goal, counter) {
        return Some(proof);
    }

    if let Some(sum_idx) = hyps.iter().position(|h| matches!(h.ty, PropType::Sum(_, _))) {
        let sum_hyp = hyps.remove(sum_idx);
        if let PropType::Sum(a, b) = sum_hyp.ty {
            let xl = fresh_name(counter, "x");
            let mut left_hyps = hyps.clone();
            left_hyps.push(Hyp {
                term: PropTerm::Var(xl.clone()),
                ty: *a,
            });
            let left_body = search_sequent(left_hyps, goal, depth - 1, counter)?;

            let xr = fresh_name(counter, "x");
            let mut right_hyps = hyps;
            right_hyps.push(Hyp {
                term: PropTerm::Var(xr.clone()),
                ty: *b,
            });
            let right_body = search_sequent(right_hyps, goal, depth - 1, counter)?;

            return Some(PropTerm::Case {
                scrutinee: Box::new(sum_hyp.term),
                left_var: xl,
                left_body: Box::new(left_body),
                right_var: xr,
                right_body: Box::new(right_body),
            });
        }
    }

    if let PropType::Sum(a, b) = goal {
        if let Some(left_term) = search_sequent(hyps.clone(), a, depth - 1, counter) {
            return Some(PropTerm::Inl(Box::new(left_term)));
        }
        if let Some(right_term) = search_sequent(hyps.clone(), b, depth - 1, counter) {
            return Some(PropTerm::Inr(Box::new(right_term)));
        }
    }

    for i in 0..hyps.len() {
        if let PropType::Arrow(p, q) = &hyps[i].ty {
            if let PropType::Arrow(c, d) = p.as_ref() {
                let f = hyps[i].term.clone();
                let c_ty = (**c).clone();
                let d_ty = (**d).clone();
                let q_ty = (**q).clone();

                let mut rest = hyps.clone();
                rest.remove(i);

                let xc = fresh_name(counter, "x");
                let xd = fresh_name(counter, "x");
                let xu = fresh_name(counter, "x");
                let helper = PropTerm::Lam(
                    xd.clone(),
                    Some(d_ty.clone()),
                    Box::new(PropTerm::App(
                        Box::new(f.clone()),
                        Box::new(PropTerm::Lam(
                            xu,
                            Some(c_ty.clone()),
                            Box::new(PropTerm::Var(xd)),
                        )),
                    )),
                );

                let mut sub_hyps = rest.clone();
                sub_hyps.push(Hyp {
                    term: PropTerm::Var(xc.clone()),
                    ty: c_ty.clone(),
                });
                sub_hyps.push(Hyp {
                    term: helper,
                    ty: PropType::Arrow(Box::new(d_ty.clone()), Box::new(q_ty.clone())),
                });

                if let Some(body_d) = search_sequent(sub_hyps, &d_ty, depth - 1, counter) {
                    let arg_cd = PropTerm::Lam(xc, Some(c_ty), Box::new(body_d));
                    let mut cont_hyps = rest;
                    cont_hyps.push(Hyp {
                        term: PropTerm::App(Box::new(f), Box::new(arg_cd)),
                        ty: q_ty,
                    });
                    if let Some(goal_term) = search_sequent(cont_hyps, goal, depth - 1, counter) {
                        return Some(goal_term);
                    }
                }
            }
        }
    }

    None
}

pub fn prove(goal: &SurfaceExpr, max_depth: usize) -> Result<Option<SurfaceExpr>, SearchError> {
    let prop = surface_to_prop(goal, &BTreeSet::new())?;
    let mut counter = 0usize;
    let Some(raw) = search_sequent(Vec::new(), &prop, max_depth, &mut counter) else {
        return Ok(None);
    };

    let mut atoms = BTreeSet::new();
    collect_atoms(&prop, &mut atoms);
    let mut ctx = Context::new();
    for atom in atoms {
        ctx = ctx.bind(atom, Rc::new(Value::Universe(0)));
    }

    let (goal_core, _) = check_is_type(&ctx, goal).map_err(|e| {
        SearchError::NonPropositional(format!("goal is not a valid type: {}", e))
    })?;
    let goal_val = eval(&ctx.env, &goal_core);
    let candidate = raw.to_surface();
    let Ok(checked_core) = check(&ctx, &candidate, &goal_val) else {
        return Ok(None);
    };
    let val = eval(&ctx.env, &checked_core);
    let norm_core = quote_typed(ctx.depth, &goal_val, &val);
    Ok(Some(core_to_surface(&norm_core, &ctx.names)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_expr;

    fn assert_provable(prop: &str) -> SurfaceExpr {
        let expr = parse_expr(prop).unwrap();
        prove(&expr, DEFAULT_SEARCH_DEPTH)
            .unwrap_or_else(|e| panic!("unexpected search error for '{}': {}", prop, e))
            .unwrap_or_else(|| panic!("expected '{}' to be provable", prop))
    }

    fn assert_unprovable(prop: &str) {
        let expr = parse_expr(prop).unwrap();
        let res = prove(&expr, DEFAULT_SEARCH_DEPTH)
            .unwrap_or_else(|e| panic!("unexpected search error for '{}': {}", prop, e));
        assert!(res.is_none(), "expected '{}' to be unprovable", prop);
    }

    #[test]
    fn proves_propositional_fragment() {
        for prop in [
            "A -> A",
            "A -> B -> A",
            "(A -> B -> C) -> (A -> B) -> A -> C",
            "A -> (A -> B) -> B",
            "(A * B -> C) -> A -> B -> C",
            "(A -> B -> C) -> A * B -> C",
            "A * (B + C) -> (A * B) + (A * C)",
            "~(A + B) -> ~A * ~B",
            "~A * ~B -> ~(A + B)",
            "~A + ~B -> ~(A * B)",
            "~~(A + ~A)",
        ] {
            assert_provable(prop);
        }
    }

    #[test]
    fn rejects_classical_and_dependent_goals() {
        assert_unprovable("A + ~A");
        assert_unprovable("~~A -> A");
        assert_unprovable("((A -> B) -> A) -> A");

        let dep1 = parse_expr("(n : Nat) -> Eq Nat n n").unwrap();
        assert!(matches!(
            prove(&dep1, DEFAULT_SEARCH_DEPTH),
            Err(SearchError::NonPropositional(_))
        ));

        let dep2 = parse_expr("(A : Type) -> A -> A").unwrap();
        assert!(matches!(
            prove(&dep2, DEFAULT_SEARCH_DEPTH),
            Err(SearchError::NonPropositional(_))
        ));
    }

    #[test]
    fn respects_depth_bound() {
        let expr = parse_expr("A -> B -> A").unwrap();
        assert_eq!(prove(&expr, 0).unwrap(), None);
        assert_eq!(prove(&expr, 1).unwrap(), None);
        assert!(prove(&expr, 2).unwrap().is_some());
    }
}
