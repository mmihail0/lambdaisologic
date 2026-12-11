mod ui;

use std::env;
use std::fs;
use std::path::Path;
use std::process;

use curry_howard::nbe::{eval, quote};
use curry_howard::parser::{parse_expr, parse_goal_spec, parse_program};
use curry_howard::search::{prove, DEFAULT_SEARCH_DEPTH};
use curry_howard::syntax::core_to_surface;
use curry_howard::tactics::ProofSession;
use curry_howard::typecheck::{check_program_with_holes, infer, Context};
use ui::gui::run_gui;
use ui::tui::run_tui;

fn usage() -> String {
    format!(
        "usage:\n  curry-howard check <file.ch>\n  curry-howard eval [-f <file.ch>] <expr>\n  curry-howard prove <proposition> [--depth <n>]\n  curry-howard tui <file.ch> [theorem]\n  curry-howard tui --goal \"<name> : <type>\" [-f <file.ch>]\n  curry-howard gui [<file.ch> [theorem] | --goal \"<name> : <type>\" [-f <file.ch>]]\n\noptions:\n  --check <file.ch>          elaborate, check, and normalize a dependent file\n  --eval <expr>              evaluate an expression to normal form\n  -f, --file <file.ch>       load context definitions for eval, tui, or gui\n  --prove <proposition>      search for an intuitionistic proof term\n  -d, --depth <n>            maximum proof search depth (default: {})\n  --tui, interactive         launch interactive tactic prover TUI\n  --gui                      launch native desktop GUI proof assistant\n  -g, --goal \"<n> : <ty>\"    prove a statement interactively in tui or gui\n  -h, --help                 show this help message",
        DEFAULT_SEARCH_DEPTH
    )
}

fn run_check(path: &str) -> i32 {
    let source = match fs::read_to_string(path) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("error reading '{}': {}", path, err);
            return 1;
        }
    };

    let decls = match parse_program(&source) {
        Ok(d) => d,
        Err(err) => {
            eprintln!("{}: {}", path, err);
            return 1;
        }
    };

    if decls.is_empty() {
        println!("no declarations found in {}", path);
        return 0;
    }

    match check_program_with_holes(&decls) {
        Ok((_, checked)) => {
            for item in checked {
                if !item.goals.is_empty() {
                    println!(
                        "[HOLE] {} : {} ({} unsolved goal(s))",
                        item.name,
                        item.ty_surface,
                        item.goals.len()
                    );
                    for g in &item.goals {
                        println!("  ?{} : {}", g.name, g.target_surface);
                    }
                } else {
                    match item.norm_surface {
                        Some(norm) => {
                            println!("[OK] {} : {}", item.name, item.ty_surface);
                            println!("  normalized: {}", norm);
                        }
                        None => {
                            println!("[AXIOM] {} : {}", item.name, item.ty_surface);
                        }
                    }
                }
            }
            0
        }
        Err((name, span, err)) => {
            eprintln!(
                "[FAIL] {} (line {}, col {}): {}",
                name, span.line, span.col, err
            );
            1
        }
    }
}

fn run_eval(file: Option<&str>, expr_str: &str) -> i32 {
    let ctx = if let Some(path) = file {
        let source = match fs::read_to_string(path) {
            Ok(s) => s,
            Err(err) => {
                eprintln!("error reading '{}': {}", path, err);
                return 1;
            }
        };
        let decls = match parse_program(&source) {
            Ok(d) => d,
            Err(err) => {
                eprintln!("{}: {}", path, err);
                return 1;
            }
        };
        match check_program_with_holes(&decls) {
            Ok((c, _)) => c,
            Err((name, span, err)) => {
                eprintln!(
                    "[FAIL] {} (line {}, col {}): {}",
                    name, span.line, span.col, err
                );
                return 1;
            }
        }
    } else {
        Context::new()
    };

    let expr = match parse_expr(expr_str) {
        Ok(e) => e,
        Err(err) => {
            eprintln!("{}", err);
            return 1;
        }
    };

    match infer(&ctx, &expr) {
        Ok((core, ty_val)) => {
            let val = eval(&ctx.env, &core);
            let norm_core = quote(ctx.depth, &val);
            let norm_surf = core_to_surface(&norm_core, &ctx.names);
            let ty_surf = core_to_surface(&quote(ctx.depth, &ty_val), &ctx.names);
            println!("{} : {}", norm_surf, ty_surf);
            0
        }
        Err(err) => {
            eprintln!("[FAIL] {}", err);
            1
        }
    }
}

fn run_prove(prop_str: &str, depth: usize) -> i32 {
    let expr = match parse_expr(prop_str) {
        Ok(e) => e,
        Err(err) => {
            eprintln!("{}", err);
            return 1;
        }
    };

    match prove(&expr, depth) {
        Ok(Some(proof)) => {
            println!("[PROVED] {}", expr);
            println!("  proof: {}", proof);
            0
        }
        Ok(None) => {
            eprintln!(
                "[UNPROVABLE] no intuitionistic proof found for {} within depth {}",
                expr, depth
            );
            1
        }
        Err(err) => {
            eprintln!("[ERROR] {}", err);
            1
        }
    }
}

fn parse_eval_args(args: &[String]) -> Result<(Option<String>, String), String> {
    let mut file: Option<String> = None;
    let mut expr: Option<String> = None;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "-f" | "--file" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing path for --file".to_string());
                }
                file = Some(args[i].clone());
            }
            arg => {
                if expr.is_some() {
                    return Err(format!("unexpected argument '{}'", arg));
                }
                expr = Some(arg.to_string());
            }
        }
        i += 1;
    }

    let expr_str = expr.ok_or_else(|| "missing expression for eval".to_string())?;
    Ok((file, expr_str))
}

fn parse_prove_args(args: &[String]) -> Result<(String, usize), String> {
    let mut depth = DEFAULT_SEARCH_DEPTH;
    let mut prop: Option<String> = None;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--depth" | "-d" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing value for --depth".to_string());
                }
                depth = args[i]
                    .parse::<usize>()
                    .map_err(|_| format!("invalid depth '{}'", args[i]))?;
            }
            flag if flag.starts_with("--depth=") => {
                let raw = &flag["--depth=".len()..];
                depth = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid depth '{}'", raw))?;
            }
            arg => {
                if prop.is_some() {
                    return Err(format!("unexpected argument '{}'", arg));
                }
                prop = Some(arg.to_string());
            }
        }
        i += 1;
    }

    let proposition = prop.ok_or_else(|| "missing proposition for prove".to_string())?;
    Ok((proposition, depth))
}

enum TuiTarget {
    File {
        path: String,
        theorem: Option<String>,
    },
    Goal {
        spec: String,
        context_file: Option<String>,
    },
}

fn parse_tui_args(args: &[String]) -> Result<TuiTarget, String> {
    let mut goal_spec: Option<String> = None;
    let mut context_file: Option<String> = None;
    let mut positional: Vec<String> = Vec::new();
    let mut i = 0usize;

    while i < args.len() {
        match args[i].as_str() {
            "-g" | "--goal" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing specification for --goal".to_string());
                }
                goal_spec = Some(args[i].clone());
            }
            flag if flag.starts_with("--goal=") => {
                goal_spec = Some(flag["--goal=".len()..].to_string());
            }
            "-f" | "--file" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing path for --file".to_string());
                }
                context_file = Some(args[i].clone());
            }
            flag if flag.starts_with("--file=") => {
                context_file = Some(flag["--file=".len()..].to_string());
            }
            arg => positional.push(arg.to_string()),
        }
        i += 1;
    }

    if let Some(spec) = goal_spec {
        if !positional.is_empty() {
            return Err(format!("unexpected positional argument '{}'", positional[0]));
        }
        return Ok(TuiTarget::Goal { spec, context_file });
    }

    if let Some(file_flag) = context_file {
        if positional.len() > 1 {
            return Err(format!("unexpected argument '{}'", positional[1]));
        }
        return Ok(TuiTarget::File {
            path: file_flag,
            theorem: positional.into_iter().next(),
        });
    }

    if positional.is_empty() {
        return Err("missing file path or --goal specification for tui".to_string());
    }
    if positional.len() > 2 {
        return Err(format!("unexpected argument '{}'", positional[2]));
    }
    let path = positional[0].clone();
    let theorem = positional.get(1).cloned();
    Ok(TuiTarget::File { path, theorem })
}

fn build_session_from_target(target: TuiTarget) -> Result<ProofSession, String> {
    match target {
        TuiTarget::File { path, theorem } => {
            ProofSession::from_file(Path::new(&path), theorem.as_deref())
        }
        TuiTarget::Goal { spec, context_file } => {
            let ctx = if let Some(path) = context_file {
                let source = fs::read_to_string(&path)
                    .map_err(|err| format!("error reading '{}': {}", path, err))?;
                let decls = parse_program(&source).map_err(|err| format!("{}: {}", path, err))?;
                check_program_with_holes(&decls)
                    .map_err(|(name, span, err)| {
                        format!(
                            "[FAIL] {} (line {}, col {}): {}",
                            name, span.line, span.col, err
                        )
                    })?
                    .0
            } else {
                Context::new()
            };

            let (name, ty) =
                parse_goal_spec(&spec).map_err(|err| format!("invalid --goal specification: {}", err))?;
            ProofSession::new(ctx, name, &ty, None, None)
        }
    }
}

fn run_tui_cmd(target: TuiTarget) -> i32 {
    let session = match build_session_from_target(target) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("[ERROR] {}", err);
            return 1;
        }
    };

    if let Err(err) = run_tui(session) {
        eprintln!("TUI error: {}", err);
        return 1;
    }
    0
}

fn run_gui_cmd(args: &[String]) -> i32 {
    let initial_session = if args.is_empty() {
        None
    } else {
        match parse_tui_args(args) {
            Ok(target) => match build_session_from_target(target) {
                Ok(s) => Some(s),
                Err(err) => {
                    eprintln!("[ERROR] {}", err);
                    return 1;
                }
            },
            Err(msg) => {
                eprintln!("{}\n{}", msg, usage());
                return 1;
            }
        }
    };

    if let Err(err) = run_gui(initial_session) {
        eprintln!("GUI error: {}", err);
        return 1;
    }
    0
}

fn run(args: &[String]) -> i32 {
    if args.is_empty() {
        eprintln!("{}", usage());
        return 1;
    }

    match args[0].as_str() {
        "-h" | "--help" | "help" => {
            println!("{}", usage());
            0
        }
        "check" | "--check" => {
            if args.len() != 2 {
                eprintln!("expected exactly one file path for check\n{}", usage());
                return 1;
            }
            run_check(&args[1])
        }
        "eval" | "--eval" => match parse_eval_args(&args[1..]) {
            Ok((file, expr)) => run_eval(file.as_deref(), &expr),
            Err(msg) => {
                eprintln!("{}\n{}", msg, usage());
                1
            }
        },
        "prove" | "--prove" => match parse_prove_args(&args[1..]) {
            Ok((prop, depth)) => run_prove(&prop, depth),
            Err(msg) => {
                eprintln!("{}\n{}", msg, usage());
                1
            }
        },
        "tui" | "--tui" | "interactive" => match parse_tui_args(&args[1..]) {
            Ok(target) => run_tui_cmd(target),
            Err(msg) => {
                eprintln!("{}\n{}", msg, usage());
                1
            }
        },
        "gui" | "--gui" => run_gui_cmd(&args[1..]),
        other => {
            eprintln!("unknown command '{}'\n{}", other, usage());
            1
        }
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let code = run(&args);
    process::exit(code);
}
