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

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SurfaceExpr {
    Var(String),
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
        SurfaceExpr::Universe(_)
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

fn core_uses_var(term: &CoreTerm, target: usize) -> bool {
    match term {
        CoreTerm::Var(Ix(i)) => *i == target,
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

fn alloc_surface_name(base: &str, env_names: &[String]) -> String {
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
            motive: _,
            left_name,
            left_body,
            right_name,
            right_body,
        } => {
            let s = core_to_surface(scrutinee, env_names);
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
                motive: None,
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
