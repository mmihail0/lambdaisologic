use std::env;
use std::fs;
use std::process;

use curry_howard::nbe::{eval, quote};
use curry_howard::parser::{parse_expr, parse_program};
use curry_howard::search::{prove, DEFAULT_SEARCH_DEPTH};
use curry_howard::syntax::core_to_surface;
use curry_howard::typecheck::{check_program, infer, Context};

fn usage() -> String {
    format!(
        "usage:\n  curry-howard check <file.ch>\n  curry-howard eval [-f <file.ch>] <expr>\n  curry-howard prove <proposition> [--depth <n>]\n\noptions:\n  --check <file.ch>      elaborate, check, and normalize a dependent file\n  --eval <expr>          evaluate an expression to normal form\n  -f, --file <file.ch>   load context definitions for eval\n  --prove <proposition>  search for an intuitionistic proof term\n  -d, --depth <n>        maximum proof search depth (default: {})\n  -h, --help             show this help message",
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

    match check_program(&decls) {
        Ok((_, checked)) => {
            for item in checked {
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
        match check_program(&decls) {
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
