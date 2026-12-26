//! Regenerate and audit the frozen language and machine proofs with the pinned toolchain.

use crate::support::{self, cli};
use kayo_dsl::lang::backend::lean::audit::discover_package_theorems;
use kayo_process::ProcessSpec;
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

fn checked(spec: &ProcessSpec) -> String {
    let start = Instant::now();
    let output = kayo_process::run(spec).expect("launch proof tool");
    let log = format!("{}{}", output.stdout_lossy(), output.stderr_lossy());
    eprintln!("{spec:?} took {:?}", start.elapsed());
    assert!(
        output.success() && !log.contains("warning:") && !log.contains("error:"),
        "{spec:?}\n{log}"
    );
    log
}

/// The only package whose proofs relate a specification to `kore-in-lean`.
const KORE_EQUIVALENCE_PACKAGE: &str = "kore-in-kayo/lean";

fn check_imports(dir: &Path) {
    for item in fs::read_dir(dir).expect("read Lean project") {
        let path = item.expect("read entry").path();
        if path.is_dir() {
            let skipped = path.file_name().is_some_and(|name| name == ".lake")
                || path.ends_with(Path::new(KORE_EQUIVALENCE_PACKAGE).join("Equiv"));
            if !skipped {
                check_imports(&path);
            }
        } else if path.extension().is_some_and(|ext| ext == "lean") {
            let src = fs::read_to_string(&path).expect("read Lean source");
            assert!(
                !src.contains("KoreLean"),
                "unexpected dependency in {}",
                path.display()
            );
        }
    }
}

fn package_path(path: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../semantics")
        .join(path)
}

const LIBRARIES: [(&str, &str); 4] = [
    ("kayo-lang-ir/lean", "IrSpec"),
    ("kayo-regex/lean", "RegexSpec"),
    ("kayo-varint/lean", "Spec"),
    ("kayo-lang/lean", "Spec"),
];

fn check_freshness(package: &Path, root: &str) {
    use kayo_dsl::lang::backend::lean::{LeanBackend, SpecRoot};
    let core = kayo_dsl::lang::elaborate_project_or_path(&package.join("../spec/main.kayo"))
        .expect("elaborate checked-in specification");
    LeanBackend::check_library(&core, SpecRoot::new(root).expect("library root"), package)
        .expect("checked-in Lean must be current before regeneration");
}

#[test]
fn checked_in_lean_is_fresh() {
    for (path, root) in LIBRARIES {
        check_freshness(&package_path(path), root);
    }
}

#[test]
fn dogfood_proofs() {
    let kayo = cli();
    for (path, specs) in [
        ("kayo-lang/lean", 1),
        ("kayo-lang-ir/lean", 1),
        ("kayo-regex/lean", 1),
        ("k-in-kayo/lean", 1),
        ("kayo-lang/examples-lean", 2),
    ] {
        check_package(kayo, &package_path(path), specs);
    }
}

#[test]
fn varint_and_kore_equivalence_proofs() {
    for path in ["kayo-varint/lean", KORE_EQUIVALENCE_PACKAGE] {
        check_package(cli(), &package_path(path), 1);
    }
}

/// No generated module of `spec` declares a type of the packages that it requires.
fn check_libraries_are_imported(spec: &Path) {
    let mut imported = BTreeSet::new();
    for entry in fs::read_dir(spec).expect("read generated modules").flatten() {
        let source = fs::read_to_string(entry.path()).unwrap_or_default();
        for copy in ["inductive CoreExpr", "inductive Re "] {
            assert!(!source.contains(copy), "{copy} in {}", entry.path().display());
        }
        for root in ["IrSpec", "RegexSpec"] {
            if source.contains(&format!("public import {root}.")) {
                imported.insert(root);
            }
        }
    }
    assert_eq!(imported, BTreeSet::from(["IrSpec", "RegexSpec"]));
}

fn check_package(kayo: &Path, package: &Path, specs: usize) {
    let generate = || {
        checked(
            &ProcessSpec::new("./generate.sh")
                .current_dir(package)
                .env("KAYO", kayo.to_string_lossy().into_owned())
                .timeout(Duration::from_secs(300)),
        )
    };
    let build = || {
        checked(
            &ProcessSpec::new("lake")
                .current_dir(package)
                .arg("build")
                .timeout(Duration::from_secs(300)),
        )
    };
    assert_eq!(
        fs::read_to_string(package.join("lean-toolchain"))
            .expect("Lean pin")
            .trim(),
        "leanprover/lean4:v4.37.0"
    );
    let version = checked(&ProcessSpec::new("lean").current_dir(package).arg("--version"));
    assert!(version.contains("version 4.37.0,"), "{version}");
    if let Some((_, root)) = LIBRARIES.iter().find(|(path, _)| package.ends_with(path)) {
        check_freshness(package, root);
    }
    let first = generate();
    assert_eq!(
        first.matches("Wrote 0 changed files").count(),
        specs,
        "{first}"
    );
    for (library, root) in [
        ("kayo-lang-ir/lean", "IrSpec"),
        ("kayo-regex/lean", "RegexSpec"),
    ] {
        if package.ends_with(library) {
            assert!(!package.join("Spec").exists());
            assert!(!package.join("Spec.lean").exists());
            let types =
                fs::read_to_string(package.join(root).join("Types.lean")).expect("library types");
            assert!(types.contains(&format!("namespace KayoSpec.{root}\n")));
        }
    }
    if package.ends_with("kayo-lang/lean") {
        check_libraries_are_imported(&package.join("Spec"));
    }
    check_imports(package);
    build();
    let unchanged = generate();
    assert_eq!(
        unchanged.matches("Wrote 0 changed files").count(),
        specs,
        "{unchanged}"
    );
    let replay = build();
    assert!(!replay.contains("Built "), "{replay}");
    let mut audit_args = vec!["prove", "lean", "audit", "."];
    if package.ends_with(KORE_EQUIVALENCE_PACKAGE) {
        audit_args.extend(["--allow-kore-lean-root", "Equiv"]);
        let theorems = discover_package_theorems(package).expect("package theorems");
        for theorem in ["KoreEquiv.finals_agree_iff", "KoreProofs.norm_pat_idempotent"] {
            assert!(theorems.contains(theorem), "missing {theorem}");
        }
    }
    let audit = checked(
        &ProcessSpec::new(kayo)
            .current_dir(package)
            .args(audit_args)
            .timeout(Duration::from_secs(300)),
    );
    assert!(
        audit.contains("lake check accepted"),
        "{audit}"
    );
}

#[test]
fn workspace_clippy() {
    checked(&support::cargo().args([
        "clippy",
        "--workspace",
        "--all-targets",
        "--",
        "-D",
        "warnings",
    ]));
}

#[test]
fn benchmark_covers_frozen_proofs() {
    check_benchmark(
        "kayo-lang/lean",
        "KayoLangProofs.",
        &[
            "match_useful_sound",
            "match_coverage_sound",
            "ctor_payload_refines_variant",
            "tuple_matrix_completeness",
            "u256_checked_bounds",
            "u256_ne_negative",
        ],
    );
    check_benchmark(
        "kayo-lang-ir/lean",
        "CoreIrProofs.",
        &[
            "residue_bounds",
            "euclidean_reconstruction",
            "u256_add_overflow",
            "eval_fuel_mono",
        ],
    );
}

fn check_benchmark(path: &str, _namespace: &str, required: &[&str]) {
    let package = package_path(path);
    let report: toml::Table = fs::read_to_string(package.join("BENCHMARK.toml"))
        .expect("read proof measurements")
        .parse()
        .expect("parse benchmark TOML");
    let current = &report["current"];
    let measured = current["raw_heartbeats"].as_table().expect("theorem costs");
    for &name in required {
        assert!(measured.contains_key(name), "missing benchmarked theorem {name}");
    }
    let mut rows = vec![current];
    if path == "kayo-lang/lean" {
        let iterations = report["iteration"].as_array().expect("measurements");
        assert_eq!(iterations.len(), 4);
        rows.extend(iterations);
        rows.push(&report["rejected"]);
    }
    for row in rows {
        let costs = row["raw_heartbeats"].as_table().expect("theorem costs");
        assert_eq!(
            row["theorems"].as_integer(),
            i64::try_from(costs.len()).ok()
        );
        let mut total = 0;
        for cost in costs.values() {
            total += cost.as_integer().expect("raw heartbeats");
        }
        assert_eq!(row["heartbeats"].as_integer(), Some(total));
    }
}
