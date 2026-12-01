use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::rc::Rc;
use std::time::{SystemTime, UNIX_EPOCH};

use curry_howard::nbe::{eval, quote, Value};
use curry_howard::parser::{parse_expr, parse_program};
use curry_howard::search::{prove, SearchError, DEFAULT_SEARCH_DEPTH};
use curry_howard::syntax::core_to_surface;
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
fn dependent_polymorphic_and_arithmetic_checking() {
    let src = "
        def id : (A : Type) -> A -> A = \\A x. x
        def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m
        theorem two_plus_two : Eq Nat (add 2 2) 4 = refl
        theorem add_zero_left : forall (n : Nat), Eq Nat (add 0 n) n = \\n. refl
    ";
    let decls = parse_program(src).unwrap();
    let (ctx, checked) = check_program(&decls).unwrap();
    assert_eq!(checked.len(), 4);
    let (core, ty) = infer(&ctx, &parse_expr("add 2 2").unwrap()).unwrap();
    assert!(matches!(ty.as_ref(), Value::Nat));
    let val = eval(&ctx.env, &core);
    let norm = core_to_surface(&quote(ctx.depth, &val), &ctx.names);
    assert_eq!(norm.to_string(), "4");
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
fn error_diagnostics_and_ill_typed_dependent_cases() {
    let empty = Context::new();
    let e1 = infer(&empty, &parse_expr("missing").unwrap()).unwrap_err();
    assert!(matches!(e1, TypeError::UnboundVariable { .. }));

    let bad_eq = parse_expr("(refl : Eq Nat 2 3)").unwrap();
    let e2 = infer(&empty, &bad_eq).unwrap_err();
    assert!(matches!(e2, TypeError::ConversionFailure { .. }));

    let ctx = empty
        .bind("A", Rc::new(Value::Universe(0)))
        .bind("B", Rc::new(Value::Universe(0)));
    let bad_app = check(
        &ctx,
        &parse_expr("\\x. ()").unwrap(),
        &eval(
            &ctx.env,
            &infer(&ctx, &parse_expr("A -> B").unwrap()).unwrap().0,
        ),
    )
    .unwrap_err();
    assert!(matches!(bad_app, TypeError::TypeMismatch { .. }));

    let dep_search = prove(&parse_expr("(n : Nat) -> Eq Nat n n").unwrap(), DEFAULT_SEARCH_DEPTH);
    assert!(matches!(dep_search, Err(SearchError::NonPropositional(_))));

    let ok_search = prove(&parse_expr("A -> (A -> B) -> B").unwrap(), DEFAULT_SEARCH_DEPTH)
        .unwrap()
        .unwrap();
    assert_eq!(ok_search.to_string(), "\\x0. \\x1. x1 x0");
}

#[test]
fn cli_check_eval_and_prove() {
    let bin = env!("CARGO_BIN_EXE_curry-howard");
    let bad_path = unique_temp_path("bad_v03");
    fs::write(&bad_path, "theorem bad : Eq Nat 2 3 = refl\n").unwrap();
    let fail = Command::new(bin).arg("check").arg(&bad_path).output().unwrap();
    let _ = fs::remove_file(&bad_path);
    assert!(!fail.status.success());

    let eval_out = Command::new(bin).args(["eval", "succ 2"]).output().unwrap();
    assert!(eval_out.status.success());
    assert!(String::from_utf8_lossy(&eval_out.stdout).contains("3 : Nat"));

    let prove_out = Command::new(bin)
        .args(["prove", "A * B -> B * A"])
        .output()
        .unwrap();
    assert!(prove_out.status.success());
    assert!(String::from_utf8_lossy(&prove_out.stdout).contains("[PROVED]"));
}
