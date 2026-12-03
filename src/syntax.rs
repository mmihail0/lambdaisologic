use std::collections::HashSet;
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

impl Span {
    pub fn new(line: usize, col: usize) -> Self {
        Self { line, col }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ix(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HoleId(pub usize);

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SurfaceExpr {
    Var(String),
    Hole(Option<String>),
    Universe(usize),
    Pi {
        param: String,
        domain: Box<SurfaceExpr>,
        codomain: Box<SurfaceExpr>,
    },
    Lam {
        param: String,
        param_ty: Option<Box<SurfaceExpr>>,
        body: Box<SurfaceExpr>,
    },
    App(Box<SurfaceExpr>, Box<SurfaceExpr>),
    Sigma {
        param: String,
        domain: Box<SurfaceExpr>,
        codomain: Box<SurfaceExpr>,
    },
    Pair(Box<SurfaceExpr>, Box<SurfaceExpr>),
    Fst(Box<SurfaceExpr>),
    Snd(Box<SurfaceExpr>),
    Nat,
    Zero,
    Succ(Box<SurfaceExpr>),
    NatElim {
        motive: Box<SurfaceExpr>,
        base: Box<SurfaceExpr>,
        step: Box<SurfaceExpr>,
        target: Box<SurfaceExpr>,
    },
    Eq {
        ty: Option<Box<SurfaceExpr>>,
        lhs: Box<SurfaceExpr>,
        rhs: Box<SurfaceExpr>,
    },
    Refl,
    J {
        ty: Box<SurfaceExpr>,
        motive: Box<SurfaceExpr>,
        refl_case: Box<SurfaceExpr>,
        lhs: Box<SurfaceExpr>,
        rhs: Box<SurfaceExpr>,
        eq_proof: Box<SurfaceExpr>,
    },
    UnitTy,
    Unit,
    Void,
    Absurd(Box<SurfaceExpr>, Option<Box<SurfaceExpr>>),
    Either(Box<SurfaceExpr>, Box<SurfaceExpr>),
    Inl(Box<SurfaceExpr>),
    Inr(Box<SurfaceExpr>),
    Case {
        scrutinee: Box<SurfaceExpr>,
        motive: Option<(String, Box<SurfaceExpr>)>,
        left_var: String,
        left_body: Box<SurfaceExpr>,
        right_var: String,
        right_body: Box<SurfaceExpr>,
    },
    Ann(Box<SurfaceExpr>, Box<SurfaceExpr>),
    Let {
        name: String,
        ty: Option<Box<SurfaceExpr>>,
        value: Box<SurfaceExpr>,
        body: Box<SurfaceExpr>,
    },
}

impl SurfaceExpr {
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    pub fn hole(name: Option<String>) -> Self {
        Self::Hole(name)
    }

    pub fn pi(param: impl Into<String>, domain: SurfaceExpr, codomain: SurfaceExpr) -> Self {
        Self::Pi {
            param: param.into(),
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }

    pub fn arrow(domain: SurfaceExpr, codomain: SurfaceExpr) -> Self {
        Self::pi("_", domain, codomain)
    }

    pub fn lam(param: impl Into<String>, param_ty: Option<SurfaceExpr>, body: SurfaceExpr) -> Self {
        Self::Lam {
            param: param.into(),
            param_ty: param_ty.map(Box::new),
            body: Box::new(body),
        }
    }

    pub fn app(func: SurfaceExpr, arg: SurfaceExpr) -> Self {
        Self::App(Box::new(func), Box::new(arg))
    }

    pub fn sigma(param: impl Into<String>, domain: SurfaceExpr, codomain: SurfaceExpr) -> Self {
        Self::Sigma {
            param: param.into(),
            domain: Box::new(domain),
            codomain: Box::new(codomain),
        }
    }

    pub fn prod(left: SurfaceExpr, right: SurfaceExpr) -> Self {
        Self::sigma("_", left, right)
    }

    pub fn pair(left: SurfaceExpr, right: SurfaceExpr) -> Self {
        Self::Pair(Box::new(left), Box::new(right))
    }

    pub fn fst(inner: SurfaceExpr) -> Self {
        Self::Fst(Box::new(inner))
    }

    pub fn snd(inner: SurfaceExpr) -> Self {
        Self::Snd(Box::new(inner))
    }

    pub fn succ(inner: SurfaceExpr) -> Self {
        Self::Succ(Box::new(inner))
    }

    pub fn either(left: SurfaceExpr, right: SurfaceExpr) -> Self {
        Self::Either(Box::new(left), Box::new(right))
    }

    pub fn inl(inner: SurfaceExpr) -> Self {
        Self::Inl(Box::new(inner))
    }

    pub fn inr(inner: SurfaceExpr) -> Self {
        Self::Inr(Box::new(inner))
    }

    pub fn absurd(proof: SurfaceExpr, ty: Option<SurfaceExpr>) -> Self {
        Self::Absurd(Box::new(proof), ty.map(Box::new))
    }

    pub fn ann(expr: SurfaceExpr, ty: SurfaceExpr) -> Self {
        Self::Ann(Box::new(expr), Box::new(ty))
    }

    pub fn eq_typed(ty: SurfaceExpr, lhs: SurfaceExpr, rhs: SurfaceExpr) -> Self {
        Self::Eq {
            ty: Some(Box::new(ty)),
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub fn eq_untyped(lhs: SurfaceExpr, rhs: SurfaceExpr) -> Self {
        Self::Eq {
            ty: None,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
        }
    }

    pub fn not(inner: SurfaceExpr) -> Self {
        Self::arrow(inner, Self::Void)
    }

    fn nat_as_uint(&self) -> Option<usize> {
        let mut cur = self;
        let mut count = 0usize;
        while let SurfaceExpr::Succ(inner) = cur {
            count += 1;
            cur = inner;
        }
        if matches!(cur, SurfaceExpr::Zero) {
            Some(count)
        } else {
            None
        }
    }

    fn precedence(&self) -> u8 {
        match self {
            SurfaceExpr::Pi { .. }
            | SurfaceExpr::Lam { .. }
            | SurfaceExpr::Case { .. }
            | SurfaceExpr::Let { .. } => 0,
            SurfaceExpr::Eq { ty: None, .. } => 1,
            SurfaceExpr::Either(_, _) => 2,
            SurfaceExpr::Sigma { .. } => 3,
            SurfaceExpr::App(_, _) => 5,
            SurfaceExpr::Fst(_)
            | SurfaceExpr::Snd(_)
            | SurfaceExpr::Inl(_)
            | SurfaceExpr::Inr(_)
            | SurfaceExpr::Succ(_)
            | SurfaceExpr::Absurd(_, _)
            | SurfaceExpr::NatElim { .. }
            | SurfaceExpr::Eq { ty: Some(_), .. }
            | SurfaceExpr::J { .. } => 6,
            SurfaceExpr::Var(_)
            | SurfaceExpr::Hole(_)
            | SurfaceExpr::Universe(_)
            | SurfaceExpr::Pair(_, _)
            | SurfaceExpr::Nat
            | SurfaceExpr::Zero
            | SurfaceExpr::Refl
            | SurfaceExpr::UnitTy
            | SurfaceExpr::Unit
            | SurfaceExpr::Void
            | SurfaceExpr::Ann(_, _) => 7,
        }
    }

    fn fmt_with_prec(&self, f: &mut fmt::Formatter<'_>, min_prec: u8) -> fmt::Result {
        if let Some(n) = self.nat_as_uint() {
            return write!(f, "{}", n);
        }
        let prec = self.precedence();
        let needs_parens = prec < min_prec;
        if needs_parens {
            write!(f, "(")?;
        }
        match self {
            SurfaceExpr::Var(name) => write!(f, "{}", name)?,
            SurfaceExpr::Hole(None) => write!(f, "?")?,
            SurfaceExpr::Hole(Some(name)) => write!(f, "?{}", name)?,
            SurfaceExpr::Universe(0) => write!(f, "Type")?,
            SurfaceExpr::Universe(u) => write!(f, "Type {}", u)?,
            SurfaceExpr::Nat => write!(f, "Nat")?,
            SurfaceExpr::Zero => write!(f, "0")?,
            SurfaceExpr::Refl => write!(f, "refl")?,
            SurfaceExpr::UnitTy => write!(f, "Top")?,
            SurfaceExpr::Unit => write!(f, "()")?,
            SurfaceExpr::Void => write!(f, "Bot")?,
            SurfaceExpr::Pi {
                param,
                domain,
                codomain,
            } => {
                if param == "_" || !surface_free_vars(codomain).contains(param) {
                    domain.fmt_with_prec(f, 1)?;
                    write!(f, " -> ")?;
                    codomain.fmt_with_prec(f, 0)?;
                } else {
                    write!(f, "({} : ", param)?;
                    domain.fmt_with_prec(f, 0)?;
                    write!(f, ") -> ")?;
                    codomain.fmt_with_prec(f, 0)?;
                }
            }
            SurfaceExpr::Lam {
                param,
                param_ty,
                body,
            } => {
                match param_ty {
                    Some(ty) => {
                        write!(f, "\\({} : ", param)?;
                        ty.fmt_with_prec(f, 0)?;
                        write!(f, "). ")?;
                    }
                    None => write!(f, "\\{}. ", param)?,
                }
                body.fmt_with_prec(f, 0)?;
            }
            SurfaceExpr::App(func, arg) => {
                func.fmt_with_prec(f, 5)?;
                write!(f, " ")?;
                arg.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Sigma {
                param,
                domain,
                codomain,
            } => {
                if param == "_" || !surface_free_vars(codomain).contains(param) {
                    domain.fmt_with_prec(f, 3)?;
                    write!(f, " * ")?;
                    codomain.fmt_with_prec(f, 4)?;
                } else {
                    write!(f, "({} : ", param)?;
                    domain.fmt_with_prec(f, 0)?;
                    write!(f, ") * ")?;
                    codomain.fmt_with_prec(f, 3)?;
                }
            }
            SurfaceExpr::Pair(left, right) => {
                write!(f, "(")?;
                left.fmt_with_prec(f, 0)?;
                write!(f, ", ")?;
                right.fmt_with_prec(f, 0)?;
                write!(f, ")")?;
            }
            SurfaceExpr::Fst(inner) => {
                write!(f, "fst ")?;
                inner.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Snd(inner) => {
                write!(f, "snd ")?;
                inner.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Succ(inner) => {
                write!(f, "succ ")?;
                inner.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::NatElim {
                motive,
                base,
                step,
                target,
            } => {
                write!(f, "natElim ")?;
                motive.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                base.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                step.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                target.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Eq {
                ty: Some(t),
                lhs,
                rhs,
            } => {
                write!(f, "Eq ")?;
                t.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                lhs.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                rhs.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Eq { ty: None, lhs, rhs } => {
                lhs.fmt_with_prec(f, 2)?;
                write!(f, " == ")?;
                rhs.fmt_with_prec(f, 2)?;
            }
            SurfaceExpr::J {
                ty,
                motive,
                refl_case,
                lhs,
                rhs,
                eq_proof,
            } => {
                write!(f, "J ")?;
                ty.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                motive.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                refl_case.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                lhs.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                rhs.fmt_with_prec(f, 7)?;
                write!(f, " ")?;
                eq_proof.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Absurd(proof, ty) => {
                match ty {
                    Some(t) => {
                        write!(f, "absurd[")?;
                        t.fmt_with_prec(f, 0)?;
                        write!(f, "] ")?;
                    }
                    None => write!(f, "absurd ")?,
                }
                proof.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Either(left, right) => {
                left.fmt_with_prec(f, 2)?;
                write!(f, " + ")?;
                right.fmt_with_prec(f, 3)?;
            }
            SurfaceExpr::Inl(inner) => {
                write!(f, "inl ")?;
                inner.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Inr(inner) => {
                write!(f, "inr ")?;
                inner.fmt_with_prec(f, 7)?;
            }
            SurfaceExpr::Case {
                scrutinee,
                motive,
                left_var,
                left_body,
                right_var,
                right_body,
            } => {
                write!(f, "case ")?;
                scrutinee.fmt_with_prec(f, 0)?;
                if let Some((z, mot)) = motive {
                    write!(f, " as {} return ", z)?;
                    mot.fmt_with_prec(f, 0)?;
                }
                write!(f, " of inl {} => ", left_var)?;
                left_body.fmt_with_prec(f, 0)?;
                write!(f, " | inr {} => ", right_var)?;
                right_body.fmt_with_prec(f, 0)?;
            }
            SurfaceExpr::Ann(expr, ty) => {
                write!(f, "(")?;
                expr.fmt_with_prec(f, 0)?;
                write!(f, " : ")?;
                ty.fmt_with_prec(f, 0)?;
                write!(f, ")")?;
            }
            SurfaceExpr::Let {
                name,
                ty,
                value,
                body,
            } => {
                write!(f, "let {}", name)?;
                if let Some(t) = ty {
                    write!(f, " : ")?;
                    t.fmt_with_prec(f, 0)?;
                }
                write!(f, " = ")?;
                value.fmt_with_prec(f, 0)?;
                write!(f, " in ")?;
                body.fmt_with_prec(f, 0)?;
            }
        }
        if needs_parens {
            write!(f, ")")?;
        }
        Ok(())
    }
}

impl fmt::Display for SurfaceExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.fmt_with_prec(f, 0)
    }
}

pub fn surface_free_vars(expr: &SurfaceExpr) -> HashSet<String> {
    match expr {
        SurfaceExpr::Var(name) => {
            let mut set = HashSet::new();
            set.insert(name.clone());
            set
        }
        SurfaceExpr::Hole(_)
        | SurfaceExpr::Universe(_)
        | SurfaceExpr::Nat
        | SurfaceExpr::Zero
        | SurfaceExpr::Refl
        | SurfaceExpr::UnitTy
        | SurfaceExpr::Unit
        | SurfaceExpr::Void => HashSet::new(),
        SurfaceExpr::Pi {
            param,
            domain,
            codomain,
        }
        | SurfaceExpr::Sigma {
            param,
            domain,
            codomain,
        } => {
            let mut set = surface_free_vars(domain);
            let mut cod = surface_free_vars(codomain);
            cod.remove(param);
            set.extend(cod);
            set
        }
        SurfaceExpr::Lam {
            param,
            param_ty,
            body,
        } => {
            let mut set = surface_free_vars(body);
            set.remove(param);
            if let Some(t) = param_ty {
                set.extend(surface_free_vars(t));
            }
            set
        }
        SurfaceExpr::App(a, b)
        | SurfaceExpr::Pair(a, b)
        | SurfaceExpr::Either(a, b)
        | SurfaceExpr::Ann(a, b) => {
            let mut set = surface_free_vars(a);
            set.extend(surface_free_vars(b));
            set
        }
        SurfaceExpr::Fst(e)
        | SurfaceExpr::Snd(e)
        | SurfaceExpr::Succ(e)
        | SurfaceExpr::Inl(e)
        | SurfaceExpr::Inr(e) => surface_free_vars(e),
        SurfaceExpr::Absurd(e, ty) => {
            let mut set = surface_free_vars(e);
            if let Some(t) = ty {
                set.extend(surface_free_vars(t));
            }
            set
        }
        SurfaceExpr::NatElim {
            motive,
            base,
            step,
            target,
        } => {
            let mut set = surface_free_vars(motive);
            set.extend(surface_free_vars(base));
            set.extend(surface_free_vars(step));
            set.extend(surface_free_vars(target));
            set
        }
        SurfaceExpr::Eq { ty, lhs, rhs } => {
            let mut set = surface_free_vars(lhs);
            set.extend(surface_free_vars(rhs));
            if let Some(t) = ty {
                set.extend(surface_free_vars(t));
            }
            set
        }
        SurfaceExpr::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => {
            let mut set = surface_free_vars(ty);
            set.extend(surface_free_vars(motive));
            set.extend(surface_free_vars(refl_case));
            set.extend(surface_free_vars(lhs));
            set.extend(surface_free_vars(rhs));
            set.extend(surface_free_vars(eq_proof));
            set
        }
        SurfaceExpr::Case {
            scrutinee,
            motive,
            left_var,
            left_body,
            right_var,
            right_body,
        } => {
            let mut set = surface_free_vars(scrutinee);
            if let Some((z, m)) = motive {
                let mut mf = surface_free_vars(m);
                mf.remove(z);
                set.extend(mf);
            }
            let mut lf = surface_free_vars(left_body);
            lf.remove(left_var);
            let mut rf = surface_free_vars(right_body);
            rf.remove(right_var);
            set.extend(lf);
            set.extend(rf);
            set
        }
        SurfaceExpr::Let {
            name,
            ty,
            value,
            body,
        } => {
            let mut set = surface_free_vars(value);
            if let Some(t) = ty {
                set.extend(surface_free_vars(t));
            }
            let mut bf = surface_free_vars(body);
            bf.remove(name);
            set.extend(bf);
            set
        }
    }
}

pub fn surface_has_holes(expr: &SurfaceExpr) -> bool {
    match expr {
        SurfaceExpr::Hole(_) => true,
        SurfaceExpr::Var(_)
        | SurfaceExpr::Universe(_)
        | SurfaceExpr::Nat
        | SurfaceExpr::Zero
        | SurfaceExpr::Refl
        | SurfaceExpr::UnitTy
        | SurfaceExpr::Unit
        | SurfaceExpr::Void => false,
        SurfaceExpr::Pi {
            domain, codomain, ..
        }
        | SurfaceExpr::Sigma {
            domain, codomain, ..
        } => surface_has_holes(domain) || surface_has_holes(codomain),
        SurfaceExpr::Lam { param_ty, body, .. } => {
            param_ty.as_ref().is_some_and(|t| surface_has_holes(t)) || surface_has_holes(body)
        }
        SurfaceExpr::App(a, b)
        | SurfaceExpr::Pair(a, b)
        | SurfaceExpr::Either(a, b)
        | SurfaceExpr::Ann(a, b) => surface_has_holes(a) || surface_has_holes(b),
        SurfaceExpr::Fst(e)
        | SurfaceExpr::Snd(e)
        | SurfaceExpr::Succ(e)
        | SurfaceExpr::Inl(e)
        | SurfaceExpr::Inr(e) => surface_has_holes(e),
        SurfaceExpr::Absurd(e, ty) => {
            surface_has_holes(e) || ty.as_ref().is_some_and(|t| surface_has_holes(t))
        }
        SurfaceExpr::NatElim {
            motive,
            base,
            step,
            target,
        } => {
            surface_has_holes(motive)
                || surface_has_holes(base)
                || surface_has_holes(step)
                || surface_has_holes(target)
        }
        SurfaceExpr::Eq { ty, lhs, rhs } => {
            ty.as_ref().is_some_and(|t| surface_has_holes(t))
                || surface_has_holes(lhs)
                || surface_has_holes(rhs)
        }
        SurfaceExpr::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => {
            surface_has_holes(ty)
                || surface_has_holes(motive)
                || surface_has_holes(refl_case)
                || surface_has_holes(lhs)
                || surface_has_holes(rhs)
                || surface_has_holes(eq_proof)
        }
        SurfaceExpr::Case {
            scrutinee,
            motive,
            left_body,
            right_body,
            ..
        } => {
            surface_has_holes(scrutinee)
                || motive.as_ref().is_some_and(|(_, m)| surface_has_holes(m))
                || surface_has_holes(left_body)
                || surface_has_holes(right_body)
        }
        SurfaceExpr::Let {
            ty, value, body, ..
        } => {
            ty.as_ref().is_some_and(|t| surface_has_holes(t))
                || surface_has_holes(value)
                || surface_has_holes(body)
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SurfaceDecl {
    Def {
        name: String,
        ty: SurfaceExpr,
        body: SurfaceExpr,
        span: Span,
    },
    Axiom {
        name: String,
        ty: SurfaceExpr,
        span: Span,
    },
}

impl SurfaceDecl {
    pub fn name(&self) -> &str {
        match self {
            SurfaceDecl::Def { name, .. } | SurfaceDecl::Axiom { name, .. } => name,
        }
    }

    pub fn span(&self) -> Span {
        match self {
            SurfaceDecl::Def { span, .. } | SurfaceDecl::Axiom { span, .. } => *span,
        }
    }
}

impl fmt::Display for SurfaceDecl {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SurfaceDecl::Def { name, ty, body, .. } => {
                write!(f, "theorem {} : {} = {}", name, ty, body)
            }
            SurfaceDecl::Axiom { name, ty, .. } => {
                write!(f, "axiom {} : {}", name, ty)
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum CoreTerm {
    Var(Ix),
    Hole {
        id: HoleId,
        name: String,
        args: Vec<CoreTerm>,
    },
    Ann(Box<CoreTerm>, Box<CoreTerm>),
    Universe(usize),
    Pi {
        name: String,
        domain: Box<CoreTerm>,
        codomain: Box<CoreTerm>,
    },
    Lam {
        name: String,
        body: Box<CoreTerm>,
    },
    App(Box<CoreTerm>, Box<CoreTerm>),
    Sigma {
        name: String,
        domain: Box<CoreTerm>,
        codomain: Box<CoreTerm>,
    },
    Pair(Box<CoreTerm>, Box<CoreTerm>),
    Fst(Box<CoreTerm>),
    Snd(Box<CoreTerm>),
    Nat,
    Zero,
    Succ(Box<CoreTerm>),
    NatElim {
        motive: Box<CoreTerm>,
        base: Box<CoreTerm>,
        step: Box<CoreTerm>,
        target: Box<CoreTerm>,
    },
    Eq {
        ty: Box<CoreTerm>,
        lhs: Box<CoreTerm>,
        rhs: Box<CoreTerm>,
    },
    Refl,
    J {
        ty: Box<CoreTerm>,
        motive: Box<CoreTerm>,
        refl_case: Box<CoreTerm>,
        lhs: Box<CoreTerm>,
        rhs: Box<CoreTerm>,
        eq_proof: Box<CoreTerm>,
    },
    UnitTy,
    Unit,
    Void,
    Absurd {
        target_ty: Box<CoreTerm>,
        proof: Box<CoreTerm>,
    },
    Either(Box<CoreTerm>, Box<CoreTerm>),
    Inl(Box<CoreTerm>),
    Inr(Box<CoreTerm>),
    Case {
        scrutinee: Box<CoreTerm>,
        motive: Box<CoreTerm>,
        left_name: String,
        left_body: Box<CoreTerm>,
        right_name: String,
        right_body: Box<CoreTerm>,
    },
    Let {
        name: String,
        val: Box<CoreTerm>,
        body: Box<CoreTerm>,
    },
}

pub fn core_uses_var(term: &CoreTerm, target: usize) -> bool {
    match term {
        CoreTerm::Var(Ix(i)) => *i == target,
        CoreTerm::Hole { args, .. } => args.iter().any(|a| core_uses_var(a, target)),
        CoreTerm::Ann(e, t) => core_uses_var(e, target) || core_uses_var(t, target),
        CoreTerm::Universe(_)
        | CoreTerm::Nat
        | CoreTerm::Zero
        | CoreTerm::Refl
        | CoreTerm::UnitTy
        | CoreTerm::Unit
        | CoreTerm::Void => false,
        CoreTerm::Pi {
            domain, codomain, ..
        }
        | CoreTerm::Sigma {
            domain, codomain, ..
        } => core_uses_var(domain, target) || core_uses_var(codomain, target + 1),
        CoreTerm::Lam { body, .. } => core_uses_var(body, target + 1),
        CoreTerm::Let { val, body, .. } => {
            core_uses_var(val, target) || core_uses_var(body, target + 1)
        }
        CoreTerm::App(a, b)
        | CoreTerm::Pair(a, b)
        | CoreTerm::Either(a, b)
        | CoreTerm::Absurd {
            target_ty: a,
            proof: b,
        } => core_uses_var(a, target) || core_uses_var(b, target),
        CoreTerm::Fst(e)
        | CoreTerm::Snd(e)
        | CoreTerm::Succ(e)
        | CoreTerm::Inl(e)
        | CoreTerm::Inr(e) => core_uses_var(e, target),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target: t,
        } => {
            core_uses_var(motive, target)
                || core_uses_var(base, target)
                || core_uses_var(step, target)
                || core_uses_var(t, target)
        }
        CoreTerm::Eq { ty, lhs, rhs } => {
            core_uses_var(ty, target) || core_uses_var(lhs, target) || core_uses_var(rhs, target)
        }
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => {
            core_uses_var(ty, target)
                || core_uses_var(motive, target)
                || core_uses_var(refl_case, target)
                || core_uses_var(lhs, target)
                || core_uses_var(rhs, target)
                || core_uses_var(eq_proof, target)
        }
        CoreTerm::Case {
            scrutinee,
            motive,
            left_body,
            right_body,
            ..
        } => {
            core_uses_var(scrutinee, target)
                || core_uses_var(motive, target)
                || core_uses_var(left_body, target + 1)
                || core_uses_var(right_body, target + 1)
        }
    }
}

pub fn alloc_surface_name(base: &str, env_names: &[String]) -> String {
    let candidate_base = if base.is_empty() || base == "_" {
        "x"
    } else {
        base
    };
    if !env_names.iter().any(|n| n == candidate_base) {
        return candidate_base.to_string();
    }
    let trimmed = candidate_base.trim_end_matches(|c: char| c.is_ascii_digit());
    let stem = if trimmed.is_empty() {
        candidate_base
    } else {
        trimmed
    };
    let mut idx = 1usize;
    loop {
        let cand = format!("{}{}", stem, idx);
        if !env_names.iter().any(|n| n == &cand) {
            return cand;
        }
        idx += 1;
    }
}

pub fn core_to_surface(term: &CoreTerm, env_names: &[String]) -> SurfaceExpr {
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i < env_names.len() {
                SurfaceExpr::Var(env_names[env_names.len() - 1 - i].clone())
            } else {
                SurfaceExpr::Var(format!("_v{}", i))
            }
        }
        CoreTerm::Hole { name, .. } => SurfaceExpr::Hole(Some(name.clone())),
        CoreTerm::Ann(expr, ty) => SurfaceExpr::ann(
            core_to_surface(expr, env_names),
            core_to_surface(ty, env_names),
        ),
        CoreTerm::Universe(u) => SurfaceExpr::Universe(*u),
        CoreTerm::Nat => SurfaceExpr::Nat,
        CoreTerm::Zero => SurfaceExpr::Zero,
        CoreTerm::Refl => SurfaceExpr::Refl,
        CoreTerm::UnitTy => SurfaceExpr::UnitTy,
        CoreTerm::Unit => SurfaceExpr::Unit,
        CoreTerm::Void => SurfaceExpr::Void,
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => {
            let dom = core_to_surface(domain, env_names);
            if name == "_" || !core_uses_var(codomain, 0) {
                let mut next = env_names.to_vec();
                next.push("_".to_string());
                let cod = core_to_surface(codomain, &next);
                SurfaceExpr::pi("_", dom, cod)
            } else {
                let fresh = alloc_surface_name(name, env_names);
                let mut next = env_names.to_vec();
                next.push(fresh.clone());
                let cod = core_to_surface(codomain, &next);
                SurfaceExpr::pi(fresh, dom, cod)
            }
        }
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => {
            let dom = core_to_surface(domain, env_names);
            if name == "_" || !core_uses_var(codomain, 0) {
                let mut next = env_names.to_vec();
                next.push("_".to_string());
                let cod = core_to_surface(codomain, &next);
                SurfaceExpr::sigma("_", dom, cod)
            } else {
                let fresh = alloc_surface_name(name, env_names);
                let mut next = env_names.to_vec();
                next.push(fresh.clone());
                let cod = core_to_surface(codomain, &next);
                SurfaceExpr::sigma(fresh, dom, cod)
            }
        }
        CoreTerm::Lam { name, body } => {
            let fresh = alloc_surface_name(name, env_names);
            let mut next = env_names.to_vec();
            next.push(fresh.clone());
            let b = core_to_surface(body, &next);
            SurfaceExpr::lam(fresh, None, b)
        }
        CoreTerm::App(f, a) => {
            SurfaceExpr::app(core_to_surface(f, env_names), core_to_surface(a, env_names))
        }
        CoreTerm::Pair(l, r) => {
            SurfaceExpr::pair(core_to_surface(l, env_names), core_to_surface(r, env_names))
        }
        CoreTerm::Fst(e) => SurfaceExpr::fst(core_to_surface(e, env_names)),
        CoreTerm::Snd(e) => SurfaceExpr::snd(core_to_surface(e, env_names)),
        CoreTerm::Succ(e) => SurfaceExpr::succ(core_to_surface(e, env_names)),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => SurfaceExpr::NatElim {
            motive: Box::new(core_to_surface(motive, env_names)),
            base: Box::new(core_to_surface(base, env_names)),
            step: Box::new(core_to_surface(step, env_names)),
            target: Box::new(core_to_surface(target, env_names)),
        },
        CoreTerm::Eq { ty, lhs, rhs } => SurfaceExpr::eq_typed(
            core_to_surface(ty, env_names),
            core_to_surface(lhs, env_names),
            core_to_surface(rhs, env_names),
        ),
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => SurfaceExpr::J {
            ty: Box::new(core_to_surface(ty, env_names)),
            motive: Box::new(core_to_surface(motive, env_names)),
            refl_case: Box::new(core_to_surface(refl_case, env_names)),
            lhs: Box::new(core_to_surface(lhs, env_names)),
            rhs: Box::new(core_to_surface(rhs, env_names)),
            eq_proof: Box::new(core_to_surface(eq_proof, env_names)),
        },
        CoreTerm::Absurd { target_ty, proof } => SurfaceExpr::absurd(
            core_to_surface(proof, env_names),
            Some(core_to_surface(target_ty, env_names)),
        ),
        CoreTerm::Either(l, r) => {
            SurfaceExpr::either(core_to_surface(l, env_names), core_to_surface(r, env_names))
        }
        CoreTerm::Inl(e) => SurfaceExpr::inl(core_to_surface(e, env_names)),
        CoreTerm::Inr(e) => SurfaceExpr::inr(core_to_surface(e, env_names)),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => {
            let s = core_to_surface(scrutinee, env_names);
            let mot_surface = if let CoreTerm::Lam {
                name: z_name,
                body: mot_body,
            } = motive.as_ref()
            {
                if core_uses_var(mot_body, 0) {
                    let z_fresh = alloc_surface_name(z_name, env_names);
                    let mut next_z = env_names.to_vec();
                    next_z.push(z_fresh.clone());
                    Some((z_fresh, Box::new(core_to_surface(mot_body, &next_z))))
                } else {
                    None
                }
            } else {
                None
            };
            let xl = alloc_surface_name(left_name, env_names);
            let mut next_l = env_names.to_vec();
            next_l.push(xl.clone());
            let lb = core_to_surface(left_body, &next_l);

            let xr = alloc_surface_name(right_name, env_names);
            let mut next_r = env_names.to_vec();
            next_r.push(xr.clone());
            let rb = core_to_surface(right_body, &next_r);

            SurfaceExpr::Case {
                scrutinee: Box::new(s),
                motive: mot_surface,
                left_var: xl,
                left_body: Box::new(lb),
                right_var: xr,
                right_body: Box::new(rb),
            }
        }
        CoreTerm::Let { name, val, body } => {
            let v = core_to_surface(val, env_names);
            let fresh = alloc_surface_name(name, env_names);
            let mut next = env_names.to_vec();
            next.push(fresh.clone());
            let b = core_to_surface(body, &next);
            SurfaceExpr::Let {
                name: fresh,
                ty: None,
                value: Box::new(v),
                body: Box::new(b),
            }
        }
    }
}

pub fn core_has_holes(term: &CoreTerm) -> bool {
    match term {
        CoreTerm::Hole { .. } => true,
        CoreTerm::Var(_)
        | CoreTerm::Universe(_)
        | CoreTerm::Nat
        | CoreTerm::Zero
        | CoreTerm::Refl
        | CoreTerm::UnitTy
        | CoreTerm::Unit
        | CoreTerm::Void => false,
        CoreTerm::Ann(a, b)
        | CoreTerm::App(a, b)
        | CoreTerm::Pair(a, b)
        | CoreTerm::Either(a, b)
        | CoreTerm::Absurd {
            target_ty: a,
            proof: b,
        } => core_has_holes(a) || core_has_holes(b),
        CoreTerm::Pi {
            domain, codomain, ..
        }
        | CoreTerm::Sigma {
            domain, codomain, ..
        } => core_has_holes(domain) || core_has_holes(codomain),
        CoreTerm::Lam { body, .. } => core_has_holes(body),
        CoreTerm::Fst(e)
        | CoreTerm::Snd(e)
        | CoreTerm::Succ(e)
        | CoreTerm::Inl(e)
        | CoreTerm::Inr(e) => core_has_holes(e),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => {
            core_has_holes(motive)
                || core_has_holes(base)
                || core_has_holes(step)
                || core_has_holes(target)
        }
        CoreTerm::Eq { ty, lhs, rhs } => {
            core_has_holes(ty) || core_has_holes(lhs) || core_has_holes(rhs)
        }
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => {
            core_has_holes(ty)
                || core_has_holes(motive)
                || core_has_holes(refl_case)
                || core_has_holes(lhs)
                || core_has_holes(rhs)
                || core_has_holes(eq_proof)
        }
        CoreTerm::Case {
            scrutinee,
            motive,
            left_body,
            right_body,
            ..
        } => {
            core_has_holes(scrutinee)
                || core_has_holes(motive)
                || core_has_holes(left_body)
                || core_has_holes(right_body)
        }
        CoreTerm::Let { val, body, .. } => core_has_holes(val) || core_has_holes(body),
    }
}

pub fn shift_core(term: &CoreTerm, cutoff: usize, amount: usize) -> CoreTerm {
    if amount == 0 {
        return term.clone();
    }
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i >= cutoff {
                CoreTerm::Var(Ix(*i + amount))
            } else {
                CoreTerm::Var(Ix(*i))
            }
        }
        CoreTerm::Hole { id, name, args } => CoreTerm::Hole {
            id: *id,
            name: name.clone(),
            args: args.iter().map(|a| shift_core(a, cutoff, amount)).collect(),
        },
        CoreTerm::Ann(e, t) => CoreTerm::Ann(
            Box::new(shift_core(e, cutoff, amount)),
            Box::new(shift_core(t, cutoff, amount)),
        ),
        CoreTerm::Universe(u) => CoreTerm::Universe(*u),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => CoreTerm::Pi {
            name: name.clone(),
            domain: Box::new(shift_core(domain, cutoff, amount)),
            codomain: Box::new(shift_core(codomain, cutoff + 1, amount)),
        },
        CoreTerm::Lam { name, body } => CoreTerm::Lam {
            name: name.clone(),
            body: Box::new(shift_core(body, cutoff + 1, amount)),
        },
        CoreTerm::App(f, a) => CoreTerm::App(
            Box::new(shift_core(f, cutoff, amount)),
            Box::new(shift_core(a, cutoff, amount)),
        ),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => CoreTerm::Sigma {
            name: name.clone(),
            domain: Box::new(shift_core(domain, cutoff, amount)),
            codomain: Box::new(shift_core(codomain, cutoff + 1, amount)),
        },
        CoreTerm::Pair(l, r) => CoreTerm::Pair(
            Box::new(shift_core(l, cutoff, amount)),
            Box::new(shift_core(r, cutoff, amount)),
        ),
        CoreTerm::Fst(e) => CoreTerm::Fst(Box::new(shift_core(e, cutoff, amount))),
        CoreTerm::Snd(e) => CoreTerm::Snd(Box::new(shift_core(e, cutoff, amount))),
        CoreTerm::Nat => CoreTerm::Nat,
        CoreTerm::Zero => CoreTerm::Zero,
        CoreTerm::Succ(e) => CoreTerm::Succ(Box::new(shift_core(e, cutoff, amount))),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => CoreTerm::NatElim {
            motive: Box::new(shift_core(motive, cutoff, amount)),
            base: Box::new(shift_core(base, cutoff, amount)),
            step: Box::new(shift_core(step, cutoff, amount)),
            target: Box::new(shift_core(target, cutoff, amount)),
        },
        CoreTerm::Eq { ty, lhs, rhs } => CoreTerm::Eq {
            ty: Box::new(shift_core(ty, cutoff, amount)),
            lhs: Box::new(shift_core(lhs, cutoff, amount)),
            rhs: Box::new(shift_core(rhs, cutoff, amount)),
        },
        CoreTerm::Refl => CoreTerm::Refl,
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => CoreTerm::J {
            ty: Box::new(shift_core(ty, cutoff, amount)),
            motive: Box::new(shift_core(motive, cutoff, amount)),
            refl_case: Box::new(shift_core(refl_case, cutoff, amount)),
            lhs: Box::new(shift_core(lhs, cutoff, amount)),
            rhs: Box::new(shift_core(rhs, cutoff, amount)),
            eq_proof: Box::new(shift_core(eq_proof, cutoff, amount)),
        },
        CoreTerm::UnitTy => CoreTerm::UnitTy,
        CoreTerm::Unit => CoreTerm::Unit,
        CoreTerm::Void => CoreTerm::Void,
        CoreTerm::Absurd { target_ty, proof } => CoreTerm::Absurd {
            target_ty: Box::new(shift_core(target_ty, cutoff, amount)),
            proof: Box::new(shift_core(proof, cutoff, amount)),
        },
        CoreTerm::Either(l, r) => CoreTerm::Either(
            Box::new(shift_core(l, cutoff, amount)),
            Box::new(shift_core(r, cutoff, amount)),
        ),
        CoreTerm::Inl(e) => CoreTerm::Inl(Box::new(shift_core(e, cutoff, amount))),
        CoreTerm::Inr(e) => CoreTerm::Inr(Box::new(shift_core(e, cutoff, amount))),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => CoreTerm::Case {
            scrutinee: Box::new(shift_core(scrutinee, cutoff, amount)),
            motive: Box::new(shift_core(motive, cutoff, amount)),
            left_name: left_name.clone(),
            left_body: Box::new(shift_core(left_body, cutoff + 1, amount)),
            right_name: right_name.clone(),
            right_body: Box::new(shift_core(right_body, cutoff + 1, amount)),
        },
        CoreTerm::Let { name, val, body } => CoreTerm::Let {
            name: name.clone(),
            val: Box::new(shift_core(val, cutoff, amount)),
            body: Box::new(shift_core(body, cutoff + 1, amount)),
        },
    }
}

pub fn subst_parallel(term: &CoreTerm, args: &[CoreTerm], offset: usize) -> CoreTerm {
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i < offset {
                CoreTerm::Var(Ix(*i))
            } else {
                let rel = *i - offset;
                if rel < args.len() {
                    shift_core(&args[args.len() - 1 - rel], 0, offset)
                } else {
                    CoreTerm::Var(Ix(*i))
                }
            }
        }
        CoreTerm::Hole {
            id,
            name,
            args: hole_args,
        } => CoreTerm::Hole {
            id: *id,
            name: name.clone(),
            args: hole_args
                .iter()
                .map(|a| subst_parallel(a, args, offset))
                .collect(),
        },
        CoreTerm::Ann(e, t) => CoreTerm::Ann(
            Box::new(subst_parallel(e, args, offset)),
            Box::new(subst_parallel(t, args, offset)),
        ),
        CoreTerm::Universe(u) => CoreTerm::Universe(*u),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => CoreTerm::Pi {
            name: name.clone(),
            domain: Box::new(subst_parallel(domain, args, offset)),
            codomain: Box::new(subst_parallel(codomain, args, offset + 1)),
        },
        CoreTerm::Lam { name, body } => CoreTerm::Lam {
            name: name.clone(),
            body: Box::new(subst_parallel(body, args, offset + 1)),
        },
        CoreTerm::App(f, a) => CoreTerm::App(
            Box::new(subst_parallel(f, args, offset)),
            Box::new(subst_parallel(a, args, offset)),
        ),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => CoreTerm::Sigma {
            name: name.clone(),
            domain: Box::new(subst_parallel(domain, args, offset)),
            codomain: Box::new(subst_parallel(codomain, args, offset + 1)),
        },
        CoreTerm::Pair(l, r) => CoreTerm::Pair(
            Box::new(subst_parallel(l, args, offset)),
            Box::new(subst_parallel(r, args, offset)),
        ),
        CoreTerm::Fst(e) => CoreTerm::Fst(Box::new(subst_parallel(e, args, offset))),
        CoreTerm::Snd(e) => CoreTerm::Snd(Box::new(subst_parallel(e, args, offset))),
        CoreTerm::Nat => CoreTerm::Nat,
        CoreTerm::Zero => CoreTerm::Zero,
        CoreTerm::Succ(e) => CoreTerm::Succ(Box::new(subst_parallel(e, args, offset))),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => CoreTerm::NatElim {
            motive: Box::new(subst_parallel(motive, args, offset)),
            base: Box::new(subst_parallel(base, args, offset)),
            step: Box::new(subst_parallel(step, args, offset)),
            target: Box::new(subst_parallel(target, args, offset)),
        },
        CoreTerm::Eq { ty, lhs, rhs } => CoreTerm::Eq {
            ty: Box::new(subst_parallel(ty, args, offset)),
            lhs: Box::new(subst_parallel(lhs, args, offset)),
            rhs: Box::new(subst_parallel(rhs, args, offset)),
        },
        CoreTerm::Refl => CoreTerm::Refl,
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => CoreTerm::J {
            ty: Box::new(subst_parallel(ty, args, offset)),
            motive: Box::new(subst_parallel(motive, args, offset)),
            refl_case: Box::new(subst_parallel(refl_case, args, offset)),
            lhs: Box::new(subst_parallel(lhs, args, offset)),
            rhs: Box::new(subst_parallel(rhs, args, offset)),
            eq_proof: Box::new(subst_parallel(eq_proof, args, offset)),
        },
        CoreTerm::UnitTy => CoreTerm::UnitTy,
        CoreTerm::Unit => CoreTerm::Unit,
        CoreTerm::Void => CoreTerm::Void,
        CoreTerm::Absurd { target_ty, proof } => CoreTerm::Absurd {
            target_ty: Box::new(subst_parallel(target_ty, args, offset)),
            proof: Box::new(subst_parallel(proof, args, offset)),
        },
        CoreTerm::Either(l, r) => CoreTerm::Either(
            Box::new(subst_parallel(l, args, offset)),
            Box::new(subst_parallel(r, args, offset)),
        ),
        CoreTerm::Inl(e) => CoreTerm::Inl(Box::new(subst_parallel(e, args, offset))),
        CoreTerm::Inr(e) => CoreTerm::Inr(Box::new(subst_parallel(e, args, offset))),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => CoreTerm::Case {
            scrutinee: Box::new(subst_parallel(scrutinee, args, offset)),
            motive: Box::new(subst_parallel(motive, args, offset)),
            left_name: left_name.clone(),
            left_body: Box::new(subst_parallel(left_body, args, offset + 1)),
            right_name: right_name.clone(),
            right_body: Box::new(subst_parallel(right_body, args, offset + 1)),
        },
        CoreTerm::Let { name, val, body } => CoreTerm::Let {
            name: name.clone(),
            val: Box::new(subst_parallel(val, args, offset)),
            body: Box::new(subst_parallel(body, args, offset + 1)),
        },
    }
}

pub fn instantiate_hole(term: &CoreTerm, target: HoleId, replacement: &CoreTerm) -> CoreTerm {
    match term {
        CoreTerm::Var(ix) => CoreTerm::Var(*ix),
        CoreTerm::Hole { id, name, args } => {
            let inst_args: Vec<CoreTerm> = args
                .iter()
                .map(|a| instantiate_hole(a, target, replacement))
                .collect();
            if *id == target {
                subst_parallel(replacement, &inst_args, 0)
            } else {
                CoreTerm::Hole {
                    id: *id,
                    name: name.clone(),
                    args: inst_args,
                }
            }
        }
        CoreTerm::Ann(e, t) => CoreTerm::Ann(
            Box::new(instantiate_hole(e, target, replacement)),
            Box::new(instantiate_hole(t, target, replacement)),
        ),
        CoreTerm::Universe(u) => CoreTerm::Universe(*u),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => CoreTerm::Pi {
            name: name.clone(),
            domain: Box::new(instantiate_hole(domain, target, replacement)),
            codomain: Box::new(instantiate_hole(codomain, target, replacement)),
        },
        CoreTerm::Lam { name, body } => CoreTerm::Lam {
            name: name.clone(),
            body: Box::new(instantiate_hole(body, target, replacement)),
        },
        CoreTerm::App(f, a) => CoreTerm::App(
            Box::new(instantiate_hole(f, target, replacement)),
            Box::new(instantiate_hole(a, target, replacement)),
        ),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => CoreTerm::Sigma {
            name: name.clone(),
            domain: Box::new(instantiate_hole(domain, target, replacement)),
            codomain: Box::new(instantiate_hole(codomain, target, replacement)),
        },
        CoreTerm::Pair(l, r) => CoreTerm::Pair(
            Box::new(instantiate_hole(l, target, replacement)),
            Box::new(instantiate_hole(r, target, replacement)),
        ),
        CoreTerm::Fst(e) => CoreTerm::Fst(Box::new(instantiate_hole(e, target, replacement))),
        CoreTerm::Snd(e) => CoreTerm::Snd(Box::new(instantiate_hole(e, target, replacement))),
        CoreTerm::Nat => CoreTerm::Nat,
        CoreTerm::Zero => CoreTerm::Zero,
        CoreTerm::Succ(e) => CoreTerm::Succ(Box::new(instantiate_hole(e, target, replacement))),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target: t,
        } => CoreTerm::NatElim {
            motive: Box::new(instantiate_hole(motive, target, replacement)),
            base: Box::new(instantiate_hole(base, target, replacement)),
            step: Box::new(instantiate_hole(step, target, replacement)),
            target: Box::new(instantiate_hole(t, target, replacement)),
        },
        CoreTerm::Eq { ty, lhs, rhs } => CoreTerm::Eq {
            ty: Box::new(instantiate_hole(ty, target, replacement)),
            lhs: Box::new(instantiate_hole(lhs, target, replacement)),
            rhs: Box::new(instantiate_hole(rhs, target, replacement)),
        },
        CoreTerm::Refl => CoreTerm::Refl,
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => CoreTerm::J {
            ty: Box::new(instantiate_hole(ty, target, replacement)),
            motive: Box::new(instantiate_hole(motive, target, replacement)),
            refl_case: Box::new(instantiate_hole(refl_case, target, replacement)),
            lhs: Box::new(instantiate_hole(lhs, target, replacement)),
            rhs: Box::new(instantiate_hole(rhs, target, replacement)),
            eq_proof: Box::new(instantiate_hole(eq_proof, target, replacement)),
        },
        CoreTerm::UnitTy => CoreTerm::UnitTy,
        CoreTerm::Unit => CoreTerm::Unit,
        CoreTerm::Void => CoreTerm::Void,
        CoreTerm::Absurd { target_ty, proof } => CoreTerm::Absurd {
            target_ty: Box::new(instantiate_hole(target_ty, target, replacement)),
            proof: Box::new(instantiate_hole(proof, target, replacement)),
        },
        CoreTerm::Either(l, r) => CoreTerm::Either(
            Box::new(instantiate_hole(l, target, replacement)),
            Box::new(instantiate_hole(r, target, replacement)),
        ),
        CoreTerm::Inl(e) => CoreTerm::Inl(Box::new(instantiate_hole(e, target, replacement))),
        CoreTerm::Inr(e) => CoreTerm::Inr(Box::new(instantiate_hole(e, target, replacement))),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => CoreTerm::Case {
            scrutinee: Box::new(instantiate_hole(scrutinee, target, replacement)),
            motive: Box::new(instantiate_hole(motive, target, replacement)),
            left_name: left_name.clone(),
            left_body: Box::new(instantiate_hole(left_body, target, replacement)),
            right_name: right_name.clone(),
            right_body: Box::new(instantiate_hole(right_body, target, replacement)),
        },
        CoreTerm::Let { name, val, body } => CoreTerm::Let {
            name: name.clone(),
            val: Box::new(instantiate_hole(val, target, replacement)),
            body: Box::new(instantiate_hole(body, target, replacement)),
        },
    }
}

pub fn abstract_var_to_binder(
    term: &CoreTerm,
    target_ix: usize,
    inner_binders: usize,
) -> CoreTerm {
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i < inner_binders {
                CoreTerm::Var(Ix(*i))
            } else if *i == target_ix + inner_binders {
                CoreTerm::Var(Ix(inner_binders))
            } else {
                CoreTerm::Var(Ix(*i + 1))
            }
        }
        CoreTerm::Hole { id, name, args } => CoreTerm::Hole {
            id: *id,
            name: name.clone(),
            args: args
                .iter()
                .map(|a| abstract_var_to_binder(a, target_ix, inner_binders))
                .collect(),
        },
        CoreTerm::Ann(e, t) => CoreTerm::Ann(
            Box::new(abstract_var_to_binder(e, target_ix, inner_binders)),
            Box::new(abstract_var_to_binder(t, target_ix, inner_binders)),
        ),
        CoreTerm::Universe(u) => CoreTerm::Universe(*u),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => CoreTerm::Pi {
            name: name.clone(),
            domain: Box::new(abstract_var_to_binder(domain, target_ix, inner_binders)),
            codomain: Box::new(abstract_var_to_binder(
                codomain,
                target_ix,
                inner_binders + 1,
            )),
        },
        CoreTerm::Lam { name, body } => CoreTerm::Lam {
            name: name.clone(),
            body: Box::new(abstract_var_to_binder(body, target_ix, inner_binders + 1)),
        },
        CoreTerm::App(f, a) => CoreTerm::App(
            Box::new(abstract_var_to_binder(f, target_ix, inner_binders)),
            Box::new(abstract_var_to_binder(a, target_ix, inner_binders)),
        ),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => CoreTerm::Sigma {
            name: name.clone(),
            domain: Box::new(abstract_var_to_binder(domain, target_ix, inner_binders)),
            codomain: Box::new(abstract_var_to_binder(
                codomain,
                target_ix,
                inner_binders + 1,
            )),
        },
        CoreTerm::Pair(l, r) => CoreTerm::Pair(
            Box::new(abstract_var_to_binder(l, target_ix, inner_binders)),
            Box::new(abstract_var_to_binder(r, target_ix, inner_binders)),
        ),
        CoreTerm::Fst(e) => {
            CoreTerm::Fst(Box::new(abstract_var_to_binder(e, target_ix, inner_binders)))
        }
        CoreTerm::Snd(e) => {
            CoreTerm::Snd(Box::new(abstract_var_to_binder(e, target_ix, inner_binders)))
        }
        CoreTerm::Nat => CoreTerm::Nat,
        CoreTerm::Zero => CoreTerm::Zero,
        CoreTerm::Succ(e) => {
            CoreTerm::Succ(Box::new(abstract_var_to_binder(e, target_ix, inner_binders)))
        }
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => CoreTerm::NatElim {
            motive: Box::new(abstract_var_to_binder(motive, target_ix, inner_binders)),
            base: Box::new(abstract_var_to_binder(base, target_ix, inner_binders)),
            step: Box::new(abstract_var_to_binder(step, target_ix, inner_binders)),
            target: Box::new(abstract_var_to_binder(target, target_ix, inner_binders)),
        },
        CoreTerm::Eq { ty, lhs, rhs } => CoreTerm::Eq {
            ty: Box::new(abstract_var_to_binder(ty, target_ix, inner_binders)),
            lhs: Box::new(abstract_var_to_binder(lhs, target_ix, inner_binders)),
            rhs: Box::new(abstract_var_to_binder(rhs, target_ix, inner_binders)),
        },
        CoreTerm::Refl => CoreTerm::Refl,
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => CoreTerm::J {
            ty: Box::new(abstract_var_to_binder(ty, target_ix, inner_binders)),
            motive: Box::new(abstract_var_to_binder(motive, target_ix, inner_binders)),
            refl_case: Box::new(abstract_var_to_binder(refl_case, target_ix, inner_binders)),
            lhs: Box::new(abstract_var_to_binder(lhs, target_ix, inner_binders)),
            rhs: Box::new(abstract_var_to_binder(rhs, target_ix, inner_binders)),
            eq_proof: Box::new(abstract_var_to_binder(eq_proof, target_ix, inner_binders)),
        },
        CoreTerm::UnitTy => CoreTerm::UnitTy,
        CoreTerm::Unit => CoreTerm::Unit,
        CoreTerm::Void => CoreTerm::Void,
        CoreTerm::Absurd { target_ty, proof } => CoreTerm::Absurd {
            target_ty: Box::new(abstract_var_to_binder(target_ty, target_ix, inner_binders)),
            proof: Box::new(abstract_var_to_binder(proof, target_ix, inner_binders)),
        },
        CoreTerm::Either(l, r) => CoreTerm::Either(
            Box::new(abstract_var_to_binder(l, target_ix, inner_binders)),
            Box::new(abstract_var_to_binder(r, target_ix, inner_binders)),
        ),
        CoreTerm::Inl(e) => {
            CoreTerm::Inl(Box::new(abstract_var_to_binder(e, target_ix, inner_binders)))
        }
        CoreTerm::Inr(e) => {
            CoreTerm::Inr(Box::new(abstract_var_to_binder(e, target_ix, inner_binders)))
        }
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => CoreTerm::Case {
            scrutinee: Box::new(abstract_var_to_binder(scrutinee, target_ix, inner_binders)),
            motive: Box::new(abstract_var_to_binder(motive, target_ix, inner_binders)),
            left_name: left_name.clone(),
            left_body: Box::new(abstract_var_to_binder(
                left_body,
                target_ix,
                inner_binders + 1,
            )),
            right_name: right_name.clone(),
            right_body: Box::new(abstract_var_to_binder(
                right_body,
                target_ix,
                inner_binders + 1,
            )),
        },
        CoreTerm::Let { name, val, body } => CoreTerm::Let {
            name: name.clone(),
            val: Box::new(abstract_var_to_binder(val, target_ix, inner_binders)),
            body: Box::new(abstract_var_to_binder(body, target_ix, inner_binders + 1)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn surface_display_precedence() {
        let a = SurfaceExpr::var("A");
        let b = SurfaceExpr::var("B");
        let c = SurfaceExpr::var("C");

        let right_arrow = SurfaceExpr::arrow(a.clone(), SurfaceExpr::arrow(b.clone(), c.clone()));
        assert_eq!(right_arrow.to_string(), "A -> B -> C");

        let left_arrow = SurfaceExpr::arrow(SurfaceExpr::arrow(a.clone(), b.clone()), c.clone());
        assert_eq!(left_arrow.to_string(), "(A -> B) -> C");

        let dep_pi = SurfaceExpr::pi(
            "A",
            SurfaceExpr::Universe(0),
            SurfaceExpr::arrow(SurfaceExpr::var("A"), SurfaceExpr::var("A")),
        );
        assert_eq!(dep_pi.to_string(), "(A : Type) -> A -> A");

        let dep_sigma = SurfaceExpr::sigma(
            "n",
            SurfaceExpr::Nat,
            SurfaceExpr::eq_typed(SurfaceExpr::Nat, SurfaceExpr::var("n"), SurfaceExpr::Zero),
        );
        assert_eq!(dep_sigma.to_string(), "(n : Nat) * Eq Nat n 0");
    }

    #[test]
    fn core_to_surface_avoids_shadowing() {
        let core = CoreTerm::Lam {
            name: "x".to_string(),
            body: Box::new(CoreTerm::Lam {
                name: "x".to_string(),
                body: Box::new(CoreTerm::Var(Ix(1))),
            }),
        };
        let surf = core_to_surface(&core, &[]);
        assert_eq!(surf.to_string(), "\\x. \\x1. x");
    }
}
