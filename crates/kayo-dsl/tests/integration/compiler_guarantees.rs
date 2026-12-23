//! Compiler refusal fixtures and surface mutation coverage.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use kayo_dsl::lang::check::check_and_elaborate;
use kayo_dsl::lang::core_eval::{EvalOutcome, eval_program};
use kayo_dsl::lang::flow::source_corpus_files;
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

/// Corpus files that a named test consumes instead of the manifest, relative to `semantics/`.
const CONSUMED_BY_TEST: [(&str, &str); 8] = [
    (
        "kayo-lang/corpus/grammar-tiers/t08-cst.kayo",
        "kayo-dsl/tests/integration/audit_lighthouse.rs",
    ),
    (
        "kayo-lang/corpus/grammar-tiers/tier-a-unparse-and-fmt-edges.kayo",
        "kayo-dsl/tests/integration/audit_lighthouse.rs",
    ),
    (
        "kayo-lang/corpus/grammar-tiers/tier-a.kayo",
        "kayo-dsl/tests/integration/audit_lighthouse.rs",
    ),
    (
        "kayo-lang/corpus/grammar-tiers/tier-b-modes.kayo",
        "kayo-dsl/tests/integration/audit_lighthouse.rs",
    ),
    (
        "kayo-lang/corpus/grammar-tiers/tier-b.kayo",
        "kayo-dsl/tests/integration/audit_lighthouse.rs",
    ),
    (
        "kayo-lang/corpus/grammar-tiers/tier-c-str-guards-and-bijective.kayo",
        "kayo-lang-eval/src/lang/core_eval/grammar_codec.rs",
    ),
    (
        "kayo-lang/corpus/grammar-tiers/tier-c.kayo",
        "kayo-dsl/tests/integration/audit_lighthouse.rs",
    ),
    (
        "kayo-lang/corpus/refusal-matrix.toml",
        "kayo-dsl/tests/integration/redteam_fixes_sym_lang.rs",
    ),
];

fn files_under(dir: &Path, out: &mut BTreeSet<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display())) {
        let path = entry.expect("directory entry").path();
        if path.is_dir() {
            files_under(&path, out);
        } else {
            out.insert(path.canonicalize().expect("canonical path"));
        }
    }
}

#[test]
fn every_corpus_file_is_run_by_its_manifest_or_a_named_test() {
    let semantics = repo_root().join("semantics").canonicalize().expect("root");
    let mut unreferenced = BTreeSet::new();
    for (lang, dirs) in [
        ("kayo-lang", ["corpus", "compiler-refusals"].as_slice()),
        ("kayo-lang-ir", &["corpus", "syntax-refusals"]),
        ("kayo-regex", &["corpus"]),
    ] {
        let lang = semantics.join(lang);
        let referenced: BTreeSet<PathBuf> = source_corpus_files(&lang)
            .expect("corpus files")
            .iter()
            .map(|p| p.canonicalize().expect("referenced file"))
            .collect();
        let packages: BTreeSet<&Path> = referenced.iter().filter_map(|p| p.parent()).collect();
        let mut present = BTreeSet::new();
        for dir in dirs {
            files_under(&lang.join(dir), &mut present);
        }
        unreferenced.extend(present.into_iter().filter(|p| {
            let package = p.file_name().is_some_and(|n| n == "kayo.toml")
                && p.parent().is_some_and(|dir| packages.contains(dir));
            !(package || referenced.contains(p))
        }));
    }
    let exempt: BTreeSet<PathBuf> = CONSUMED_BY_TEST
        .iter()
        .map(|(file, test)| {
            let source = std::fs::read_to_string(repo_root().join("crates").join(test))
                .unwrap_or_else(|e| panic!("{test}: {e}"));
            assert!(source.contains(file), "`{test}` does not read `{file}`");
            semantics.join(file)
        })
        .collect();
    assert_eq!(
        unreferenced, exempt,
        "left: files no `[[case]]` or `compiler_cases` entry runs; right: files a test consumes"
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
