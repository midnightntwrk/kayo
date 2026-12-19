#![forbid(unsafe_code)]
//! Regenerate and audit the frozen language and machine proofs with the pinned toolchain.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
};

fn checked(command: &mut Command) -> String {
    let start = Instant::now();
    let output = command.output().expect("launch proof tool");
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    eprintln!("{command:?} took {:?}", start.elapsed());
    assert!(
        output.status.success() && !log.contains("warning:") && !log.contains("error:"),
        "{command:?}\n{log}"
    );
    log
}

fn cli() -> PathBuf {
    let messages = checked(Command::new(env!("CARGO")).args([
        "build",
        "-p",
        "kayo-cli",
        "--message-format=json",
    ]));
    messages
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find_map(|msg| {
            if msg["target"]["name"] == "kayo" {
                msg["executable"].as_str().map(PathBuf::from)
            } else {
                None
            }
        })
        .expect("kayo executable")
}

fn check_imports(dir: &Path) {
    for item in fs::read_dir(dir).expect("read Lean project") {
        let path = item.expect("read entry").path();
        if path.is_dir() {
            if path.file_name().is_some_and(|name| name != ".lake") {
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
        ("k-in-kayo/lean", 1),
        ("kayo-lang/examples-lean", 2),
    ] {
        check_package(&kayo, &package_path(path), specs);
    }
}

fn check_package(kayo: &Path, package: &Path, specs: usize) {
    let generate = || {
        checked(
            Command::new("./generate.sh")
                .current_dir(package)
                .env("KAYO", kayo),
        )
    };
    let build = || checked(Command::new("lake").current_dir(package).arg("build"));
    let lean = |args: &[&str]| {
        checked(
            Command::new(kayo)
                .current_dir(package)
                .arg("lean")
                .args(args),
        )
    };

    assert_eq!(
        fs::read_to_string(package.join("lean-toolchain"))
            .expect("Lean pin")
            .trim(),
        "leanprover/lean4:v4.37.0"
    );
    let version = checked(Command::new("lean").current_dir(package).arg("--version"));
    assert!(version.contains("version 4.37.0,"), "{version}");
    generate();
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
    let audit = lean(&["audit", "."]);
    assert!(
        audit.contains("axioms #[propext, Classical.choice, Quot.sound], 0 forbidden tokens"),
        "{audit}"
    );
    let freeze = lean(&["freeze-check", ".", "--freeze", "freeze.txt"]);
    let roots = fs::read_to_string(package.join("freeze.txt")).expect("theorem freeze");
    let count = roots.lines().skip(3).count();
    let required: &[&str] = if package.ends_with("k-in-kayo/lean") {
        &[
            "minik_substitution_iff",
            "minik_step",
            "minik_kore_preserved",
            "minik_trace_length",
        ]
    } else if package.ends_with("examples-lean") {
        &[
            "sm83_terminal_unique",
            "sm83_opcode_roundtrip",
            "evm_terminal_unique",
            "evm_schedule_step",
            "evm_schedule_preserved",
        ]
    } else {
        &[]
    };
    for name in required {
        let prefix = format!("KayoLangProofs.{name} ");
        assert!(
            roots.lines().skip(3).any(|line| line.starts_with(&prefix)),
            "missing {name}"
        );
    }
    assert!(
        freeze.contains(&format!("Verified {count} theorems")),
        "{freeze}"
    );
    let replay = lean(&["freeze-check", ".", "--freeze", "freeze.txt"]);
    assert!(
        replay.contains("Verified cached Lean freeze receipt"),
        "{replay}"
    );
    assert!(
        replay.contains(&format!("Verified {count} theorems")),
        "{replay}"
    );
}

#[test]
fn workspace_clippy() {
    checked(Command::new(env!("CARGO")).args([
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

fn check_benchmark(path: &str, namespace: &str, required: &[&str]) {
    let package = package_path(path);
    let report: toml::Table = fs::read_to_string(package.join("BENCHMARK.toml"))
        .expect("read proof measurements")
        .parse()
        .expect("parse benchmark TOML");
    let frozen = fs::read_to_string(package.join("freeze.txt")).expect("read theorem freeze");
    assert!(frozen.len() < 32_000, "freeze is {} bytes", frozen.len());
    let mut lines = frozen.lines();
    assert_eq!(lines.next(), Some("kayo-freeze/v3"));
    assert!(lines.next().expect("freeze roots").starts_with("roots "));
    let check_digest = |digest: &str| {
        assert_eq!(digest.len(), 64);
        assert!(digest.bytes().all(|b| b.is_ascii_hexdigit()));
    };
    check_digest(
        lines
            .next()
            .and_then(|s| s.strip_prefix("sha256 "))
            .expect("closure digest"),
    );
    let roots = lines
        .map(|line| {
            let (name, digest) = line.split_once(' ').expect("root digest");
            check_digest(digest);
            name
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(
        report["frozen_theorems"].as_integer(),
        i64::try_from(roots.len()).ok()
    );
    let proofs = roots
        .iter()
        .filter_map(|name| name.strip_prefix(namespace))
        .collect::<BTreeSet<_>>();
    assert_eq!(
        report["generated_theorems"].as_integer(),
        i64::try_from(roots.len() - proofs.len()).ok()
    );
    for &name in required {
        assert!(proofs.contains(name), "missing frozen theorem {name}");
    }
    let current = &report["current"];
    assert_eq!(
        current["theorems"].as_integer(),
        i64::try_from(proofs.len()).ok()
    );
    let measured = current["raw_heartbeats"].as_table().expect("theorem costs");
    assert_eq!(
        measured.keys().map(String::as_str).collect::<BTreeSet<_>>(),
        proofs
    );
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
