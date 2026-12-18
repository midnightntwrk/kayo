#![forbid(unsafe_code)]
//! Compiler refusal inventory and surface mutation coverage.

use std::collections::BTreeSet;
use std::path::PathBuf;

use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::load_kayo_cases;
use kayo_dsl::lang::core_eval::{eval_program, EvalOutcome};
use kayo_dsl::lang::hillclimb::generate_surface_mutants;
use kayo_dsl::lang::parser::parse_program;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn corpus_dir() -> PathBuf {
    repo_root().join("semantics/kayo-lang/corpus")
}

fn eval_outcome(src: &str) -> Result<EvalOutcome, kayo_dsl::lang::LangError> {
    let prog = parse_program(src)?;
    let core = check_and_elaborate(&prog)?;
    Ok(eval_program(&core))
}

fn assert_refused(label: &str, src: &str, expected_code: &str) {
    let err = eval_outcome(src)
        .expect_err(&format!("[{label}] expected static refusal `{expected_code}`, but succeeded"));
    assert_eq!(
        err.refusal_code(),
        Some(expected_code),
        "[{label}] expected refusal code `{expected_code}`, got: {err}"
    );
}

/// Extract every static refusal code emitted by `check.rs` and `compose/`.
fn collect_compiler_refusal_codes() -> BTreeSet<String> {
    let mut codes = BTreeSet::new();
    let src_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("src/lang");
    let mut files = vec![src_dir.join("check.rs")];
    let compose_dir = src_dir.join("compose");
    for entry in std::fs::read_dir(&compose_dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", compose_dir.display()))
    {
        let path = entry.expect("dir entry").path();
        if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            files.push(path);
        }
    }
    for path in files {
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
        // Match `LangError::refusal(\n? *"<code-name>"`
        let bytes = text.as_bytes();
        let needle = b"LangError::refusal(";
        let mut i = 0;
        while i + needle.len() < bytes.len() {
            if &bytes[i..i + needle.len()] == needle {
                let mut j = i + needle.len();
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'"' {
                    let start = j + 1;
                    let mut end = start;
                    while end < bytes.len() && bytes[end] != b'"' {
                        end += 1;
                    }
                    if end < bytes.len() {
                        codes.insert(text[start..end].to_owned());
                    }
                }
                i += needle.len();
            } else {
                i += 1;
            }
        }
    }
    // Dynamic linear/affine scope-exit codes computed from `Linearity` enum in `compose.rs`
    codes.insert("linear-unconsumed".to_owned());
    codes.insert("affine-unconsumed".to_owned());
    codes
}

#[test]
fn all_compiler_static_refusal_codes_covered_in_flow_corpus() {
    let required = collect_compiler_refusal_codes();
    assert!(
        required.len() >= 34,
        "expected at least 34 refusal codes in check.rs + compose.rs, found {}",
        required.len()
    );

    let lang = repo_root().join("semantics/kayo-lang");
    let mut covered = BTreeSet::new();
    for (_, _, src) in load_kayo_cases(&lang.join("hillclimb.toml")).expect("flow corpus") {
        if let Ok(prog) = parse_program(&src)
            && let Err(err) = check_and_elaborate(&prog)
            && let Some(code) = err.refusal_code()
        {
            covered.insert(code.to_owned());
        }
    }
    for (code, _, src) in load_kayo_cases(&lang.join("compiler-refusals")).expect("compiler corpus") {
        assert_refused(&code, &src, &code);
        covered.insert(code);
    }

    let missing: Vec<&String> = required.difference(&covered).collect();
    assert!(
        missing.is_empty(),
        "static refusal codes in check.rs/compose.rs missing from flow and compiler refusal corpora: {missing:?}"
    );
}

#[test]
fn corpus_64_to_79_deep_surface_mutation_kill_rate_exceeds_85_percent() {
    let programs = [
        "64-pipe-and-soacs.kayo",
        "65-compose-foldiboy-refines.kayo",
        "66-compose-ecs-battle-pool.kayo",
        "67-compose-sigma-protocol-run.kayo",
        "68-compose-nested-character-and-linear-exchange.kayo",
        "69-compose-law-and-z3.kayo",
        "77-compose-emits-and-nested-while.kayo",
        "78-transitive-linearity-and-move.kayo",
        "79-compose-map-step-and-guarded-typestate.kayo",
    ];

    let mut total = 0usize;
    let mut killed = 0usize;
    let mut survivors = Vec::new();

    for file in programs {
        let src = std::fs::read_to_string(corpus_dir().join(file))
            .unwrap_or_else(|e| panic!("read {file}: {e}"));
        let prog = parse_program(&src).unwrap_or_else(|e| panic!("parse {file}: {e}"));
        let core = check_and_elaborate(&prog).unwrap_or_else(|e| panic!("elab {file}: {e}"));
        let baseline = eval_program(&core);
        assert!(
            matches!(baseline, EvalOutcome::Finished(_)),
            "[{file}] expected Finished baseline, got {baseline:?}"
        );

        let mutants = generate_surface_mutants(&prog, 16);
        assert!(
            !mutants.is_empty(),
            "[{file}] expected at least 1 surface mutant"
        );
        for (tag, mcore) in mutants {
            total += 1;
            let mout = eval_program(&mcore);
            if mout == baseline {
                survivors.push(format!("{file}::{tag}"));
            } else {
                killed += 1;
            }
        }
    }

    let pct_whole = (killed * 100) / total;
    eprintln!(
        "Deep surface AST mutation score (64..79, cap=16): {killed}/{total} ({pct_whole}%), survivors={survivors:?}"
    );
    assert!(
        total >= 40,
        "expected >= 40 deep surface mutants across 64..79, got {total}"
    );
    assert!(
        killed * 100 >= total * 85,
        "expected >= 85% deep surface mutation kill rate across 64..79, got {killed}/{total} ({pct_whole}%), survivors={survivors:?}"
    );
}
