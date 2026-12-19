#![forbid(unsafe_code)]
//! Deterministic `kayo fmt` throughput & stage-breakdown benchmark harness (`FMT-17`, Wave B `FMT-20`/`FMT-21`).
//!
//! Run in release mode to measure or hill-climb formatting throughput on the unified compiled
//! `syntax.kayo` flat-arena CST engine:
//! ```bash
//! cargo test --release -p kayo-dsl --test fmt_throughput_bench -- --ignored --nocapture
//! ```

use std::path::{Path, PathBuf};
use std::time::Instant;

use kayo_dsl::lang::fmt::{
    format_parsed_detailed, format_source, format_source_with_lints, lint_kayo_smashed_lines,
    parse_kayo_cst,
};

fn collect_kayo_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_kayo_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("kayo") {
            out.push(p);
        }
    }
}

fn usize_to_f64(n: usize) -> f64 {
    f64::from(u32::try_from(n).unwrap_or(u32::MAX))
}

fn mb_per_sec(bytes: usize, secs: f64) -> f64 {
    if secs <= 0.0 {
        0.0
    } else {
        (usize_to_f64(bytes) / (1024.0 * 1024.0)) / secs
    }
}

fn time_avg_us(iters: u32, mut f: impl FnMut()) -> f64 {
    let t0 = Instant::now();
    for _ in 0..iters {
        f();
    }
    t0.elapsed().as_secs_f64() * 1e6 / f64::from(iters)
}

fn bench_check_kayo(repo_root: &Path) {
    let check_path = repo_root.join("semantics/kayo-lang/spec/check.kayo");
    let raw_src = std::fs::read_to_string(&check_path).expect("read spec/check.kayo");
    // Format once to ensure clean fixed-point input for the clean-path timing.
    let check_src = format_source(&raw_src).expect("canonicalize check.kayo");
    let check_dirty = format!("   {check_src}");
    let iters = 10_u32;

    for _ in 0..2 {
        let _ = format_source(&check_src);
    }

    let parse_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(parse_kayo_cst(&check_src));
    });
    let parsed = parse_kayo_cst(&check_src);
    let lint_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(lint_kayo_smashed_lines(&check_src, &parsed));
    });
    let fmt_only_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(
            format_parsed_detailed(&check_src, &parsed, false).expect("fmt clean"),
        );
    });
    let clean_e2e_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(format_source_with_lints(&check_src).expect("fmt clean e2e"));
    });
    let dirty_e2e_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(format_source_with_lints(&check_dirty).expect("fmt dirty e2e"));
    });

    println!(
        "\n=== spec/check.kayo ({:.1} KB, {} lines) — Wave B unified syntax.kayo engine (avg {iters} runs) ===",
        usize_to_f64(check_src.len()) / 1024.0,
        check_src.lines().count()
    );
    for (label, us) in [
        ("parse_kayo_cst", parse_us),
        ("lint_smashed_lines", lint_us),
        ("fmt_only (clean)", fmt_only_us),
        ("e2e clean --check", clean_e2e_us),
        ("e2e dirty (oracle)", dirty_e2e_us),
    ] {
        println!(
            "  {label:<22}: {:8.1} us ({:6.1} MB/s)",
            us,
            mb_per_sec(check_src.len(), us / 1e6)
        );
    }
}

fn bench_full_corpus(repo_root: &Path) {
    let mut files = Vec::new();
    for dir in [
        repo_root.join("semantics/kayo-lang/spec"),
        repo_root.join("semantics/kayo-lang/corpus"),
    ] {
        collect_kayo_files(&dir, &mut files);
    }
    files.sort();
    let mut raw_sources: Vec<String> = Vec::new();
    let mut clean_sources: Vec<String> = Vec::new();
    let mut total_bytes = 0usize;
    for path in &files {
        if let Ok(src) = std::fs::read_to_string(path)
            && parse_kayo_cst(&src).is_ok()
            && let Ok(canon) = format_source(&src)
        {
            total_bytes += canon.len();
            raw_sources.push(src);
            clean_sources.push(canon);
        }
    }

    let t0 = Instant::now();
    for src in &clean_sources {
        let _ = std::hint::black_box(parse_kayo_cst(src));
    }
    let parse_s = t0.elapsed().as_secs_f64();

    let t0 = Instant::now();
    for src in &clean_sources {
        let _ = std::hint::black_box(format_source_with_lints(src).expect("clean fmt"));
    }
    let clean_s = t0.elapsed().as_secs_f64();

    let dirty_sources: Vec<String> = clean_sources.iter().map(|s| format!("   {s}")).collect();
    let t0 = Instant::now();
    for src in &dirty_sources {
        let _ = std::hint::black_box(format_source_with_lints(src).expect("dirty fmt"));
    }
    let dirty_s = t0.elapsed().as_secs_f64();

    let t0 = Instant::now();
    for src in &raw_sources {
        let _ = std::hint::black_box(format_source_with_lints(src).expect("raw fmt"));
    }
    let raw_s = t0.elapsed().as_secs_f64();

    println!(
        "\n=== Full corpus+spec ({} files, {:.1} KB) — single-threaded Wave B ===",
        clean_sources.len(),
        usize_to_f64(total_bytes) / 1024.0
    );
    println!(
        "  parse_kayo_cst        : {:7.2} ms ({:6.1} MB/s)",
        parse_s * 1e3,
        mb_per_sec(total_bytes, parse_s)
    );
    println!(
        "  e2e clean (fixed-pt)  : {:7.2} ms ({:6.1} MB/s)",
        clean_s * 1e3,
        mb_per_sec(total_bytes, clean_s)
    );
    println!(
        "  e2e raw corpus mix    : {:7.2} ms ({:6.1} MB/s)",
        raw_s * 1e3,
        mb_per_sec(total_bytes, raw_s)
    );
    println!(
        "  e2e dirty (oracle)    : {:7.2} ms ({:6.1} MB/s)",
        dirty_s * 1e3,
        mb_per_sec(total_bytes, dirty_s)
    );
}

#[test]
#[ignore = "throughput benchmark; run with --release -- --ignored --nocapture"]
fn fmt_throughput_baseline_check_kayo_and_full_corpus() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    bench_check_kayo(&repo_root);
    bench_full_corpus(&repo_root);
}
