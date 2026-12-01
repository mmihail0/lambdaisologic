use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::rc::Rc;
use std::time::{SystemTime, UNIX_EPOCH};

use curry_howard::nbe::{conv, do_fst, do_snd, eval, quote, Closure, Env, Lvl, Value};
use curry_howard::parser::{parse_expr, parse_program};
use curry_howard::search::{prove, SearchError, DEFAULT_SEARCH_DEPTH};
use curry_howard::syntax::{core_to_surface, CoreTerm, Ix, SurfaceDecl};
use curry_howard::typecheck::{check, check_program, infer, Context, TypeError};

fn unique_temp_path(name: &str) -> PathBuf {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    std::env::temp_dir().join(format!(
        "curry_howard_{}_{}_{}.ch",
        name,
        std::process::id(),
        nanos
    ))
}

#[test]
fn examples_dependent_file_checks_and_evaluates() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("dependent.ch");
    let source = fs::read_to_string(&path).unwrap();
    let decls = parse_program(&source).unwrap();
    assert_eq!(decls.len(), 14);

    let (ctx, checked) = check_program(&decls).unwrap();
    assert_eq!(checked.len(), 14);

    let mut sub_ctx = Context::new();
    for (decl, item) in decls.iter().zip(checked.iter()) {
        if let Some(norm_surf) = &item.norm_surface {
            check(&sub_ctx, norm_surf, &item.ty_val).unwrap_or_else(|e| {
                panic!(
                    "normalized term '{}' for '{}' failed subject reduction: {}",
                    norm_surf, item.name, e
                )
            });
        }
        match decl {
            SurfaceDecl::Axiom { .. } => {
                sub_ctx = sub_ctx.bind(item.name.clone(), item.ty_val.clone());
            }
            SurfaceDecl::Def { .. } => {
                let val = eval(&sub_ctx.env, item.body_core.as_ref().unwrap());
                sub_ctx = sub_ctx.define(item.name.clone(), item.ty_val.clone(), val);
            }
        }
    }

    for (expr_str, expected_str) in [
        ("add 2 2", "4"),
        ("mul 2 3", "6"),
        ("id Nat 5", "5"),
        ("sym Nat 2 2 refl", "refl"),
        ("add_zero_right 3", "refl"),
    ] {
        let (core, _) = infer(&ctx, &parse_expr(expr_str).unwrap()).unwrap();
        let val = eval(&ctx.env, &core);
        let norm = core_to_surface(&quote(ctx.depth, &val), &ctx.names);
        assert_eq!(norm.to_string(), expected_str);
    }
}

#[test]
fn nbe_conversion_and_eta_equality() {
    let src = "
        def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m
        def mul : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) 0 (\\k rec. add n rec) m
        theorem conv_add : Eq Nat (add 2 2) 4 = refl
        theorem conv_mul : Eq Nat (mul 2 3) 6 = refl
        theorem conv_zero : (n : Nat) -> Eq Nat (add zero n) n = \\n. refl
    ";
    let decls = parse_program(src).unwrap();
    let (ctx, checked) = check_program(&decls).unwrap();
    assert_eq!(checked.len(), 5);

    let bad_conv = check(
        &ctx,
        &parse_expr("refl").unwrap(),
        &eval(
            &ctx.env,
            &infer(&ctx, &parse_expr("Eq Nat (add 2 2) 5").unwrap()).unwrap().0,
        ),
    )
    .unwrap_err();
    assert!(matches!(bad_conv, TypeError::ConversionFailure { .. }));

    let f = Value::var(Lvl(0));
    let eta_f = Rc::new(Value::Lam {
        name: "x".to_string(),
        body: Closure {
            env: Env::new().extend(f.clone()),
            body: CoreTerm::App(Box::new(CoreTerm::Var(Ix(1))), Box::new(CoreTerm::Var(Ix(0)))),
        },
    });
    assert!(conv(1, &f, &eta_f));

    let p = Value::var(Lvl(0));
    let eta_p = Rc::new(Value::Pair(do_fst(p.clone()), do_snd(p.clone())));
    assert!(conv(1, &p, &eta_p));
}

#[test]
fn propositional_logic_file_checks_under_lambda_pi() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("logic.ch");
    let raw = fs::read_to_string(&path).unwrap();
    let src = format!("axiom A : Type\naxiom B : Type\naxiom C : Type\n{}", raw);
    let decls = parse_program(&src).unwrap();
    let (_, checked) = check_program(&decls).unwrap();
    assert_eq!(checked.len(), 12);
}

#[test]
fn ill_typed_dependent_cases_and_parser_errors() {
    let empty = Context::new();
    assert!(matches!(
        infer(&empty, &parse_expr("missing").unwrap()).unwrap_err(),
        TypeError::UnboundVariable { .. }
    ));

    let src = "
        def VecPred : Nat -> Type = \\n. Eq Nat n 0
        def needZero : (n : Nat) -> VecPred n -> Nat = \\n p. n
    ";
    let decls = parse_program(src).unwrap();
    let (ctx, _) = check_program(&decls).unwrap();

    let bad_family = infer(&ctx, &parse_expr("needZero 1 refl").unwrap()).unwrap_err();
    assert!(matches!(bad_family, TypeError::ConversionFailure { .. }));

    let bad_unann = infer(&ctx, &parse_expr("(\\x. x) 0").unwrap()).unwrap_err();
    assert!(matches!(bad_unann, TypeError::CannotInfer { .. }));

    let bad_snd = infer(&ctx, &parse_expr("snd 0").unwrap()).unwrap_err();
    assert!(matches!(bad_snd, TypeError::ExpectedSigma { .. }));

    let bad_parse = parse_expr("forall (n : Nat) Eq Nat n n").unwrap_err();
    assert_eq!(bad_parse.line, 1);
    assert_eq!(bad_parse.col, 18);

    let bad_case_parse = parse_expr("case x of\n  inl a => a").unwrap_err();
    assert_eq!(bad_case_parse.line, 2);
    assert_eq!(bad_case_parse.col, 13);
}

#[test]
fn induction_equational_and_dependent_case() {
    let src = "
        def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m
        theorem sym : (A : Type) -> (x y : A) -> Eq A x y -> Eq A y x =
          \\A x y p. J A (\\a b q. Eq A b a) (\\a. refl) x y p
        theorem trans : (A : Type) -> (x y z : A) -> Eq A x y -> Eq A y z -> Eq A x z =
          \\A x y z p q. J A (\\a b r. Eq A b z -> Eq A a z) (\\a h. h) x y p q
        theorem cong : (A B : Type) -> (f : A -> B) -> (x y : A) -> Eq A x y -> Eq B (f x) (f y) =
          \\A B f x y p. J A (\\a b q. Eq B (f a) (f b)) (\\a. refl) x y p
        theorem subst : (A : Type) -> (P : A -> Type) -> (x y : A) -> Eq A x y -> P x -> P y =
          \\A P x y p px. J A (\\a b q. P a -> P b) (\\a h. h) x y p px
        theorem add_zero_left : forall (n : Nat), Eq Nat (add zero n) n = \\n. refl
        theorem add_zero_right : forall (n : Nat), Eq Nat (add n zero) n =
          \\n. natElim (\\k. Eq Nat (add k zero) k) refl (\\k ih. cong Nat Nat (\\x. succ x) (add k zero) k ih) n
        def dep_case : (s : Either Top Nat) -> (case s as z return Type of inl u => Top | inr n => Nat) =
          \\s. case s as z return (case z as w return Type of inl u => Top | inr n => Nat) of inl u => () | inr n => succ n
    ";
    let decls = parse_program(src).unwrap();
    let (_, checked) = check_program(&decls).unwrap();
    assert_eq!(checked.len(), 8);
}

#[test]
fn propositional_search_roundtrips_and_rejects_dependent_goals() {
    for prop in [
        "A -> A",
        "A -> (A -> B) -> B",
        "A * B -> B * A",
        "A + B -> B + A",
        "~(A + B) -> ~A * ~B",
        "~~(A + ~A)",
    ] {
        let goal = parse_expr(prop).unwrap();
        let proof = prove(&goal, DEFAULT_SEARCH_DEPTH).unwrap().unwrap();
        let reparsed = parse_expr(&proof.to_string()).unwrap();
        let mut ctx = Context::new();
        for atom in ["A", "B", "C"] {
            ctx = ctx.bind(atom, Rc::new(Value::Universe(0)));
        }
        let goal_core = infer(&ctx, &goal).unwrap().0;
        let goal_val = eval(&ctx.env, &goal_core);
        check(&ctx, &reparsed, &goal_val).unwrap();
    }

    for dep in [
        "(n : Nat) -> Eq Nat n n",
        "(A : Type) -> A -> A",
        "(n : Nat) * Eq Nat n 0",
    ] {
        let goal = parse_expr(dep).unwrap();
        assert!(matches!(
            prove(&goal, DEFAULT_SEARCH_DEPTH),
            Err(SearchError::NonPropositional(_))
        ));
    }
}

#[test]
fn cli_check_eval_and_prove_workflows() {
    let bin = env!("CARGO_BIN_EXE_curry-howard");
    let dep_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("dependent.ch");

    let check_dep = Command::new(bin)
        .arg("check")
        .arg(&dep_path)
        .output()
        .unwrap();
    assert!(check_dep.status.success());
    let dep_stdout = String::from_utf8_lossy(&check_dep.stdout);
    assert!(dep_stdout.contains("[OK] id"));
    assert!(dep_stdout.contains("[OK] add_zero_right"));
    assert!(dep_stdout.contains("[OK] two_plus_two"));

    let bad_path = unique_temp_path("bad_v03");
    fs::write(&bad_path, "theorem bad : Eq Nat 2 3 = refl\n").unwrap();
    let fail = Command::new(bin).arg("check").arg(&bad_path).output().unwrap();
    let _ = fs::remove_file(&bad_path);
    assert!(!fail.status.success());
    assert!(String::from_utf8_lossy(&fail.stderr).contains("[FAIL] bad"));

    let eval_standalone = Command::new(bin).args(["eval", "succ 2"]).output().unwrap();
    assert!(eval_standalone.status.success());
    assert!(String::from_utf8_lossy(&eval_standalone.stdout).contains("3 : Nat"));

    let eval_with_file = Command::new(bin)
        .arg("eval")
        .arg("-f")
        .arg(&dep_path)
        .arg("add 2 2")
        .output()
        .unwrap();
    assert!(eval_with_file.status.success());
    assert!(String::from_utf8_lossy(&eval_with_file.stdout).contains("4 : Nat"));

    let prove_ok = Command::new(bin)
        .args(["prove", "A * B -> B * A"])
        .output()
        .unwrap();
    assert!(prove_ok.status.success());
    assert!(String::from_utf8_lossy(&prove_ok.stdout).contains("[PROVED]"));

    let prove_unprovable = Command::new(bin)
        .args(["prove", "A + ~A"])
        .output()
        .unwrap();
    assert!(!prove_unprovable.status.success());
    assert!(String::from_utf8_lossy(&prove_unprovable.stderr).contains("[UNPROVABLE]"));

    let prove_dep = Command::new(bin)
        .args(["prove", "(n : Nat) -> Eq Nat n n"])
        .output()
        .unwrap();
    assert!(!prove_dep.status.success());
    assert!(String::from_utf8_lossy(&prove_dep.stderr).contains("[ERROR]"));

    let help = Command::new(bin).arg("--help").output().unwrap();
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("eval [-f <file.ch>]"));
}
