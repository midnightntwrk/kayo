//! Regenerate and audit the frozen language and machine proofs with the pinned toolchain.

use crate::support::{self, cli};
use kayo_dsl::lang::backend::lean::audit::{AuditPolicy, Mode, run_with_policy};
use kayo_process::ProcessSpec;
use std::{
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
    generate();
    if package.ends_with("kayo-lang-ir/lean") {
        assert!(!package.join("Spec").exists());
        assert!(!package.join("Spec.lean").exists());
        let facade = fs::read_to_string(package.join("IrSpec.lean")).expect("IR facade");
        assert!(facade.contains("public import IrSpec.EvalCoreEqns"));
        let types = fs::read_to_string(package.join("IrSpec/Types.lean")).expect("IR types");
        assert!(types.contains("namespace KayoSpec.IrSpec\n"));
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
    if package.ends_with(KORE_EQUIVALENCE_PACKAGE) {
        // `kayo lean audit` has no option that permits `KoreLean` imports.
        let policy = AuditPolicy {
            allow_kore_lean: true,
        };
        let summary = run_with_policy(package, Mode::Audit { paranoid: false }, policy)
            .expect("Lean audit");
        assert_eq!(summary.judgement, "accepted", "{summary:?}");
        for theorem in ["KoreEquiv.finals_agree_iff", "KoreProofs.norm_pat_idempotent"] {
            assert!(summary.theorem_names.iter().any(|n| n == theorem), "missing {theorem}");
        }
        return;
    }
    let audit = checked(
        &ProcessSpec::new(kayo)
            .current_dir(package)
            .args(["lean", "audit", "."])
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
