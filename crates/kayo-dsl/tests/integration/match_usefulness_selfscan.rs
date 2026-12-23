//! Self-scan: the Maranget `match` usefulness checker must not refuse any program that is
//! expected to elaborate (the self-hosted spec, the Core IR spec, the K self-hosting specs, and every
//! non-refusal corpus case and project).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use kayo_dsl::lang::LangError;
use kayo_dsl::lang::ast::{Expr, Program};
use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::load_program_with_overrides;
use kayo_dsl::lang::project::load_project_with_overrides;
use kayo_dsl::lang::usefulness::{analyze_match, check_program_matches, enum_sigs};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn load(path: &Path) -> Result<Program, LangError> {
    if path.file_name().is_some_and(|n| n == "kayo.toml") {
        load_project_with_overrides(path, &BTreeMap::new()).map(|p| p.program)
    } else {
        load_program_with_overrides(path, &BTreeMap::new())
    }
}

/// Whether the name of a corpus file or project declares that it is refused.
fn expects_refusal(path: &Path) -> bool {
    path.file_name()
        .is_some_and(|n| n.to_string_lossy().contains("-refuse-"))
}

fn targets() -> Vec<PathBuf> {
    let root = repo_root();
    let mut out = vec![
        root.join("semantics/kayo-lang/spec/kayo.toml"),
        root.join("semantics/kayo-lang-ir/kayo.toml"),
    ];
    let mut k_specs: Vec<PathBuf> = fs::read_dir(root.join("semantics/k-in-kayo"))
        .expect("read k-in-kayo dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo"))
        .collect();
    k_specs.sort();
    out.extend(k_specs);
    let corpus = root.join("semantics/kayo-lang/corpus");
    let mut cases: Vec<PathBuf> = fs::read_dir(&corpus)
        .expect("read corpus dir")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "kayo") && !expects_refusal(p))
        .collect();
    cases.sort();
    out.extend(cases);
    let mut projects: Vec<PathBuf> = fs::read_dir(corpus.join("projects"))
        .expect("read corpus projects")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| !expects_refusal(p))
        .map(|p| p.join("kayo.toml"))
        .filter(|p| p.is_file())
        .collect();
    projects.sort();
    out.extend(projects);
    out
}

#[test]
fn usefulness_checker_has_no_false_refusals_on_spec_and_positive_corpus() {
    let mut refusals = Vec::new();
    let mut scanned = 0_usize;
    for path in targets() {
        let program = load(&path).unwrap_or_else(|e| panic!("load {}: {e}", path.display()));
        scanned += 1;
        match check_and_elaborate(&program) {
            Ok(core) => {
                if let Err(e) =
                    check_program_matches(&program, &enum_sigs(&core.enums, &core.machines))
                {
                    refusals.push(format!("{}: {e}", path.display()));
                }
            }
            Err(e) => refusals.push(format!("{}: elaboration: {e}", path.display())),
        }
    }
    assert!(
        scanned >= 50,
        "expected the spec, self-hosting specs and corpus, scanned {scanned}"
    );
    assert!(
        refusals.is_empty(),
        "{} false refusal(s):\n{}",
        refusals.len(),
        refusals.join("\n")
    );
}

#[test]
fn spec_matches_report_redundant_arms_as_metadata_only() {
    let spec = repo_root().join("semantics/kayo-lang/spec/kayo.toml");
    let program = load(&spec).expect("load spec");
    let core = check_and_elaborate(&program).expect("elaborate spec");
    let sigs = enum_sigs(&core.enums, &core.machines);
    let mut matches = 0_usize;
    let mut redundant = 0_usize;
    for item in &program.items {
        let kayo_dsl::lang::ast::TopItem::Fn(f) = item else {
            continue;
        };
        let mut stack = vec![&f.body];
        while let Some(e) = stack.pop() {
            if let Expr::Match {
                scrutinee, arms, ..
            } = e
            {
                matches += 1;
                let cov = analyze_match(arms, &sigs);
                redundant += cov.redundant_arms.len();
                stack.push(scrutinee);
                stack.extend(arms.iter().map(|(_, b)| b));
            } else if let Expr::Let { value, body, .. } = e {
                stack.push(value);
                stack.push(body);
            }
        }
    }
    eprintln!(
        "spec: {matches} top-level/let-nested matches, {redundant} redundant arm(s) (hygiene metadata)"
    );
    assert!(
        matches > 100,
        "expected many matches in the spec, found {matches}"
    );
}
