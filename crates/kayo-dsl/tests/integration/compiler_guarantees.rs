//! Compiler refusal inventory and surface mutation coverage.

use std::collections::BTreeSet;
use std::path::PathBuf;

use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::compare::load_kayo_cases;
use kayo_dsl::lang::core_eval::{eval_program, EvalOutcome};
use kayo_dsl::lang::diagnostics;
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

fn monomorphization_refusals() -> Vec<String> {
    use kayo_dsl::lang::ast::{ConstNatExpr, TypeExpr};
    use kayo_dsl::lang::instantiate::InstantiationSpec;

    let nat = |n| TypeExpr::ConstNat(ConstNatExpr::lit(n).expect("literal"));
    let open = TypeExpr::ConstNat(ConstNatExpr::var("K".to_owned()));
    let generic = "machine M<const N: Nat> { tapes { w: U8 } rule step() { w: x => x } }\n";
    let bodies = [
        (String::new(), InstantiationSpec::machine("Absent", vec![nat(1)])),
        (String::new(), InstantiationSpec::machine("M", vec![])),
        (String::new(), InstantiationSpec::machine("M", vec![open])),
        ("struct M__1 { x: U8 }\n".to_owned(), InstantiationSpec::machine("M", vec![nat(1)])),
    ];
    bodies
        .into_iter()
        .map(|(extra, spec)| {
            let program = parse_program(&format!("{generic}{extra}")).expect("parse");
            let core = check_and_elaborate(&program).expect("elaborate");
            core.instantiate(&[spec])
                .expect_err("the request is refused")
                .refusal_code()
                .expect("refusal code")
                .to_owned()
        })
        .collect()
}

/// Drive static refusal coverage directly from the authoritative `diagnostics.rs` registry.
fn collect_compiler_refusal_codes() -> BTreeSet<String> {
    diagnostics::static_refusal_codes()
        .map(str::to_owned)
        .collect()
}

#[test]
fn all_compiler_static_refusal_codes_covered_in_flow_corpus() {
    let required = collect_compiler_refusal_codes();
    assert!(
        required.len() >= 50,
        "expected at least 50 static refusal codes in diagnostics.rs, found {}",
        required.len()
    );

    let lang = repo_root().join("semantics/kayo-lang");
    let manifest = lang.join("hillclimb.toml");
    let mut covered = BTreeSet::new();

    // 1. Single-file corpus entries in hillclimb.toml
    for (_, _, src) in load_kayo_cases(&manifest).expect("flow corpus") {
        if let Ok(prog) = parse_program(&src)
            && let Err(err) = check_and_elaborate(&prog)
            && let Some(code) = err.refusal_code()
        {
            covered.insert(code.to_owned());
        }
    }
    // 2. Multi-file project entries in hillclimb.toml (e.g. private-import, duplicate-declaration)
    let flow_meta = kayo_dsl::lang::flow::KayoFlowManifest::load(&manifest).expect("load flow meta");
    for proj in &flow_meta.program {
        if proj.files.len() > 1 {
            let entry = lang.join(proj.files.last().expect("entry"));
            if let Err(err) = kayo_dsl::lang::elaborate_project_or_path(&entry)
                && let Some(code) = err.refusal_code()
            {
                covered.insert(code.to_owned());
            }
        }
    }
    // 3. Dedicated compiler_cases fixtures in hillclimb.toml
    let audit_meta = kayo_dsl::lang::audit::load_flow_audit_metadata(&manifest)
        .expect("load flow audit metadata");
    let cc_hits = kayo_dsl::lang::audit::compiler_cases::check(
        &manifest,
        &audit_meta.audit.compiler_cases,
    )
    .expect("compiler_cases check");
    covered.extend(cc_hits.into_keys());
    // 4. Dedicated compiler-refusals directory
    let expected_by_file: std::collections::BTreeMap<&std::path::Path, &str> = audit_meta
        .audit
        .compiler_cases
        .iter()
        .map(|c| (c.file(), c.expect()))
        .collect();
    for (stem, _, src) in load_kayo_cases(&lang.join("compiler-refusals")).expect("compiler corpus")
    {
        let rel = std::path::PathBuf::from(format!("compiler-refusals/{stem}.kayo"));
        let expected = if let Some(expected) = expected_by_file.get(rel.as_path()).copied() {
            expected
        } else {
            assert!(
                required.contains(&stem),
                "compiler-refusals/{stem}.kayo is not named after a static code of DIAGNOSTIC_CATALOG \
                 and has no explicit `expect` in compiler_cases; move it to corpus/compiler with an \
                 explicit `expect`"
            );
            stem.as_str()
        };
        assert_refused(&stem, &src, expected);
        covered.insert(expected.to_owned());
    }
    // 5. Refusals of the monomorphization API, which no source file can trigger
    covered.extend(monomorphization_refusals());

    let missing: Vec<&String> = required.difference(&covered).collect();
    assert!(
        missing.is_empty(),
        "static refusal codes in diagnostics.rs missing from hillclimb.toml / compiler_cases / compiler-refusals: {missing:?}"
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

        let mutants = generate_surface_mutants(&prog, 16, &BTreeSet::new());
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
