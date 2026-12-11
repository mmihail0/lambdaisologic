use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::rc::Rc;
use std::time::{SystemTime, UNIX_EPOCH};

use curry_howard::nbe::{conv, do_fst, do_snd, eval, quote, Closure, Env, Lvl, Value};
use curry_howard::parser::{parse_expr, parse_goal_spec, parse_program};
use curry_howard::search::{prove, SearchError, DEFAULT_SEARCH_DEPTH};
use curry_howard::syntax::{
    core_has_holes, core_to_surface, instantiate_hole, surface_has_holes, CoreTerm, HoleId, Ix,
    SurfaceDecl,
};
use curry_howard::tactics::{format_expr_display, ProofSession};
use curry_howard::typecheck::{
    check, check_program, check_program_with_holes, check_with_holes, infer, Context,
    HoleCollector, TypeError,
};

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
    let help_stdout = String::from_utf8_lossy(&help.stdout);
    assert!(help_stdout.contains("eval [-f <file.ch>]"));
    assert!(help_stdout.contains("tui <file.ch> [theorem]"));
}

#[test]
fn typed_holes_nbe_and_instantiation() {
    let anon = parse_expr("\\x. ?").unwrap();
    let named = parse_expr("\\x. ?step_case").unwrap();
    assert!(surface_has_holes(&anon));
    assert!(surface_has_holes(&named));
    assert_eq!(anon.to_string(), "\\x. ?");
    assert_eq!(named.to_string(), "\\x. ?step_case");

    let mut ctx = Context::new();
    ctx = ctx.bind("A", Rc::new(Value::Universe(0)));
    let a_arrow_a = eval(&ctx.env, &infer(&ctx, &parse_expr("A -> A").unwrap()).unwrap().0);
    assert!(matches!(
        check(&ctx, &anon, &a_arrow_a).unwrap_err(),
        TypeError::UnsolvedHole { .. }
    ));

    let mut collector = HoleCollector::new(ctx.depth, 0);
    let core_with_hole = check_with_holes(&ctx, &named, &a_arrow_a, &mut collector).unwrap();
    assert!(core_has_holes(&core_with_hole));
    assert_eq!(collector.goals.len(), 1);
    assert_eq!(collector.goals[0].name, "step_case");
    assert_eq!(collector.goals[0].target_surface.to_string(), "A");

    let partial_app = eval(
        &ctx.env,
        &CoreTerm::App(Box::new(core_with_hole.clone()), Box::new(CoreTerm::Var(Ix(0)))),
    );
    let quoted_partial = quote(ctx.depth, &partial_app);
    assert!(core_has_holes(&quoted_partial));

    let instantiated = instantiate_hole(&core_with_hole, HoleId(0), &CoreTerm::Var(Ix(0)));
    assert!(!core_has_holes(&instantiated));
    let roundtrip = parse_expr(&core_to_surface(&instantiated, &ctx.names).to_string()).unwrap();
    check(&ctx, &roundtrip, &a_arrow_a).unwrap();
}

#[test]
fn interactive_examples_solve_all_skeletons_and_save_to_disk() {
    let orig_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("interactive.ch");
    let orig_src = fs::read_to_string(&orig_path).unwrap();
    let decls = parse_program(&orig_src).unwrap();
    let (_, checked) = check_program_with_holes(&decls).unwrap();
    assert_eq!(
        checked.iter().filter(|c| c.goals.is_empty() && c.norm_surface.is_some()).count(),
        5
    );
    assert_eq!(checked.iter().filter(|c| !c.goals.is_empty()).count(), 6);

    let tmp_path = unique_temp_path("interactive_save");
    fs::write(&tmp_path, &orig_src).unwrap();

    let scripts: [(&str, &[&str]); 6] = [
        ("try_eq_symm", &["intro A x y p", "rewrite p", "refl"]),
        (
            "try_pair_swap",
            &["intros A B p", "destruct p as a b", "split", "assumption", "assumption"],
        ),
        (
            "try_either_comm",
            &[
                "intros A B s",
                "destruct s as a b",
                "right",
                "assumption",
                "left",
                "assumption",
            ],
        ),
        (
            "try_add_zero_right",
            &["intro n", "induction n as k ih", "refl", "rewrite ih", "refl"],
        ),
        (
            "try_add_succ_right",
            &["intros n m", "induction n as k ih", "refl", "rewrite ih", "refl"],
        ),
        (
            "try_add_comm",
            &[
                "intros n m",
                "induction n as k ih",
                "apply eq_symm",
                "apply add_zero_right",
                "rewrite ih",
                "rewrite <- (add_succ_right m k)",
                "refl",
            ],
        ),
    ];

    for (thm, cmds) in scripts {
        let mut session = ProofSession::from_file(&tmp_path, Some(thm)).unwrap();
        for cmd in cmds {
            session.apply_tactic_str(cmd).unwrap();
        }
        assert!(session.is_complete());
        session.verify_completed().unwrap();
        session.save_to_file(None).unwrap();
    }

    let final_src = fs::read_to_string(&tmp_path).unwrap();
    let _ = fs::remove_file(&tmp_path);
    let final_decls = parse_program(&final_src).unwrap();
    let (_, final_checked) = check_program(&final_decls).unwrap();
    assert_eq!(final_checked.len(), 11);
}

#[test]
fn dependent_case_and_apply_cong_tactics() {
    let src = "
        def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m
        def cong : (A B : Type) -> (f : A -> B) -> (x y : A) -> Eq A x y -> Eq B (f x) (f y) =
          \\A B f x y p. J A (\\a b q. Eq B (f a) (f b)) (\\a. refl) x y p
    ";
    let (ctx, _) = check_program(&parse_program(src).unwrap()).unwrap();

    let add_zero = parse_expr("forall (n : Nat), Eq Nat (add n 0) n").unwrap();
    let mut sess = ProofSession::new(ctx.clone(), "z".to_string(), &add_zero, None, None).unwrap();
    sess.apply_tactic_str("intro n").unwrap();
    sess.apply_tactic_str("induction n as k ih").unwrap();
    sess.apply_tactic_str("refl").unwrap();
    sess.apply_tactic_str("apply (cong Nat Nat (\\x. succ x))")
        .unwrap();
    sess.apply_tactic_str("assumption").unwrap();
    sess.verify_completed().unwrap();

    let dep_sum_ty = parse_expr(
        "(s : Either Top Nat) -> (case s as z return Type of inl u => Top | inr n => Nat)",
    )
    .unwrap();
    let mut sess_sum =
        ProofSession::new(ctx, "dep_sum".to_string(), &dep_sum_ty, None, None).unwrap();
    sess_sum.apply_tactic_str("intro s").unwrap();
    sess_sum.apply_tactic_str("cases s as u n").unwrap();
    sess_sum.apply_tactic_str("exact ()").unwrap();
    sess_sum.apply_tactic_str("exact (succ n)").unwrap();
    sess_sum.verify_completed().unwrap();
}

#[test]
fn headless_session_api_undo_redo_inspection_and_file_roundtrip() {
    let bin = env!("CARGO_BIN_EXE_curry-howard");
    let skeleton_src = "\
def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m
theorem pair_dup : (A : Type) -> A -> A * A = ?
theorem add_zero_r : forall (n : Nat), Eq Nat (add n 0) n = ?
";
    let tmp_path = unique_temp_path("headless_gui_roundtrip");
    fs::write(&tmp_path, skeleton_src).unwrap();

    let list = ProofSession::list_theorems_in_file(&tmp_path).unwrap();
    assert_eq!(list.len(), 3);
    assert!(!list[0].has_holes);
    assert!(list[1].has_holes);
    assert!(list[2].has_holes);

    let mut s1 = ProofSession::from_file(&tmp_path, Some("pair_dup")).unwrap();
    assert!(!s1.can_undo());
    assert!(!s1.can_redo());
    let uni_sig = format_expr_display(&s1.theorem_ty_surface, true);
    assert!(uni_sig.contains('→'));
    assert!(uni_sig.contains('×'));

    s1.apply_tactic_str("intros A x").unwrap();
    assert!(s1.can_undo());
    s1.apply_tactic_str("split").unwrap();
    assert_eq!(s1.open_goals().len(), 2);

    s1.next_goal().unwrap();
    assert_eq!(s1.active_goal_index(), 1);
    s1.apply_tactic_str("assumption").unwrap();
    assert_eq!(s1.open_goals().len(), 1);

    s1.undo().unwrap();
    assert_eq!(s1.open_goals().len(), 2);
    assert!(s1.can_redo());

    s1.redo().unwrap();
    assert_eq!(s1.open_goals().len(), 1);
    s1.apply_tactic_str("assumption").unwrap();
    assert!(s1.is_complete());
    assert!(s1.verification_status().is_ok());
    s1.save_to_file(None).unwrap();

    let mut s2 = ProofSession::from_file(&tmp_path, Some("add_zero_r")).unwrap();
    s2.apply_tactic_str("intro n").unwrap();
    let hyps = s2.active_hypotheses_with_actions();
    assert_eq!(hyps.len(), 1);
    assert!(hyps[0].1.iter().any(|a| a.starts_with("induction n")));
    s2.apply_tactic_str(&hyps[0].1[0]).unwrap();
    s2.apply_tactic_str("refl").unwrap();
    let step_hyps = s2.active_hypotheses_with_actions();
    let rw_cmd = step_hyps
        .iter()
        .flat_map(|(_, acts)| acts.iter())
        .find(|a| a.starts_with("rewrite ih"))
        .unwrap()
        .clone();
    s2.apply_tactic_str(&rw_cmd).unwrap();
    s2.apply_tactic_str("refl").unwrap();
    assert!(s2.verification_status().is_ok());
    s2.save_to_file(None).unwrap();

    let check_out = Command::new(bin).arg("check").arg(&tmp_path).output().unwrap();
    let _ = fs::remove_file(&tmp_path);
    assert!(check_out.status.success());
    let stdout = String::from_utf8_lossy(&check_out.stdout);
    assert!(stdout.contains("[OK] pair_dup"));
    assert!(stdout.contains("[OK] add_zero_r"));
    assert!(!stdout.contains("[HOLE]"));

    let (gname, gty) = parse_goal_spec("k : (A B : Type) -> A -> B -> A").unwrap();
    let s3 = ProofSession::new(Context::new(), gname, &gty, None, None).unwrap();
    assert!(s3.suggested_goal_tactics().iter().any(|(l, _)| *l == "intro"));
}

#[test]
fn cli_check_interactive_and_tui_arg_validation() {
    let bin = env!("CARGO_BIN_EXE_curry-howard");
    let inter_path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("examples")
        .join("interactive.ch");

    let check_inter = Command::new(bin).arg("check").arg(&inter_path).output().unwrap();
    assert!(check_inter.status.success());
    let stdout = String::from_utf8_lossy(&check_inter.stdout);
    assert!(stdout.contains("[OK] eq_symm"));
    assert!(stdout.contains("[OK] add_zero_right"));
    assert!(stdout.contains("[OK] add_succ_right"));
    assert!(stdout.contains("[OK] add_comm"));
    assert!(stdout.contains("[HOLE] try_add_comm"));

    let eval_inter = Command::new(bin)
        .arg("eval")
        .arg("-f")
        .arg(&inter_path)
        .arg("add 2 3")
        .output()
        .unwrap();
    assert!(eval_inter.status.success());
    assert!(String::from_utf8_lossy(&eval_inter.stdout).contains("5 : Nat"));

    let bad_tui = Command::new(bin).arg("tui").output().unwrap();
    assert!(!bad_tui.status.success());
    assert!(String::from_utf8_lossy(&bad_tui.stderr).contains("missing"));

    let bad_goal = Command::new(bin)
        .args(["tui", "--goal", "bad spec without colon"])
        .output()
        .unwrap();
    assert!(!bad_goal.status.success());

    let bad_gui_goal = Command::new(bin)
        .args(["gui", "--goal", "bad spec without colon"])
        .output()
        .unwrap();
    assert!(!bad_gui_goal.status.success());

    let help = Command::new(bin).arg("--help").output().unwrap();
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout).contains("curry-howard gui"));
}
