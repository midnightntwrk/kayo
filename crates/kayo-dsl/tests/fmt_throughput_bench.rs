#![forbid(unsafe_code)]
//! Deterministic `kayo fmt` throughput & stage-breakdown benchmark harness (`FMT-17`).
//!
//! Run in release mode to establish or hill-climb formatting performance baselines:
//! ```bash
//! cargo test --release -p kayo-dsl --test fmt_throughput_bench -- --ignored --nocapture
//! ```

use std::path::{Path, PathBuf};
use std::time::Instant;

use kayo_dsl::lang::cst::format_grammar_source;
use kayo_dsl::lang::fmt::{
    FormatOptions, format_parsed_detailed, format_source_with_options, lint_smashed_lines,
};
use kayo_dsl::lang::parser::parse_cst;
use kayo_dsl::lang::token::lex_lossless;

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

fn bench_check_kayo(repo_root: &Path, opts: FormatOptions) {
    let check_path = repo_root.join("semantics/kayo-lang/spec/check.kayo");
    let check_src = std::fs::read_to_string(&check_path).expect("read spec/check.kayo");
    let check_dirty = format!("   {check_src}");
    let iters = 10_u32;

    for _ in 0..2 {
        let _ = format_source_with_options(&check_src, opts);
    }

    let lex_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(lex_lossless(&check_src));
    });
    let parse_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(parse_cst(&check_src));
    });
    let parsed = parse_cst(&check_src);
    let lint_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(lint_smashed_lines(&check_src, &parsed.root));
    });
    let fmt_only_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(
            format_parsed_detailed(&check_src, &parsed, opts, false).expect("fmt clean"),
        );
    });
    let clean_e2e_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(
            format_source_with_options(&check_src, opts).expect("fmt clean e2e"),
        );
    });
    let dirty_e2e_us = time_avg_us(iters, || {
        let _ = std::hint::black_box(
            format_source_with_options(&check_dirty, opts).expect("fmt dirty e2e"),
        );
    });

    println!(
        "\n=== spec/check.kayo ({:.1} KB, {} lines) — avg over {iters} runs ===",
        usize_to_f64(check_src.len()) / 1024.0,
        check_src.lines().count()
    );
    for (label, us) in [
        ("lex_lossless", lex_us),
        ("parse_cst", parse_us),
        ("lint_smashed_lines", lint_us),
        ("fmt_only (clean)", fmt_only_us),
        ("e2e clean --check", clean_e2e_us),
        ("e2e dirty (5-oracle)", dirty_e2e_us),
    ] {
        println!(
            "  {label:<22}: {:8.1} us ({:6.1} MB/s)",
            us,
            mb_per_sec(check_src.len(), us / 1e6)
        );
    }
}

fn bench_full_corpus(repo_root: &Path, opts: FormatOptions) {
    let mut files = Vec::new();
    for dir in [
        repo_root.join("semantics/kayo-lang/spec"),
        repo_root.join("semantics/kayo-lang/corpus"),
    ] {
        collect_kayo_files(&dir, &mut files);
    }
    files.sort();
    let mut sources: Vec<String> = Vec::new();
    let mut total_bytes = 0usize;
    for path in &files {
        if let Ok(src) = std::fs::read_to_string(path)
            && parse_cst(&src).is_ok()
        {
            total_bytes += src.len();
            sources.push(src);
        }
    }

    let t0 = Instant::now();
    for src in &sources {
        let _ = std::hint::black_box(format_source_with_options(src, opts).expect("clean fmt"));
    }
    let corpus_clean_s = t0.elapsed().as_secs_f64();

    let dirty_sources: Vec<String> = sources.iter().map(|s| format!("   {s}")).collect();
    let t0 = Instant::now();
    for src in &dirty_sources {
        let _ = std::hint::black_box(format_source_with_options(src, opts).expect("dirty fmt"));
    }
    let corpus_dirty_s = t0.elapsed().as_secs_f64();

    let spec_path = repo_root.join("semantics/kayo-lang/spec/kayo.toml");
    let core = kayo_dsl::lang::elaborate_project_or_path(&spec_path).expect("elaborate spec");
    let kayo_lang = core
        .grammars
        .iter()
        .find(|g| g.name == "KayoLang")
        .expect("KayoLang");

    let t0 = Instant::now();
    let mut generic_ok = 0usize;
    for src in &sources {
        if format_grammar_source(kayo_lang, src).is_ok() {
            generic_ok += 1;
        }
    }
    let corpus_generic_s = t0.elapsed().as_secs_f64();

    println!(
        "\n=== Full corpus+spec ({} files, {:.1} KB) — single-threaded ===",
        sources.len(),
        usize_to_f64(total_bytes) / 1024.0
    );
    println!(
        "  native clean          : {:7.2} ms ({:6.1} MB/s)",
        corpus_clean_s * 1e3,
        mb_per_sec(total_bytes, corpus_clean_s)
    );
    println!(
        "  native dirty (oracle) : {:7.2} ms ({:6.1} MB/s)",
        corpus_dirty_s * 1e3,
        mb_per_sec(total_bytes, corpus_dirty_s)
    );
    println!(
        "  generic KayoLang ({generic_ok}): {:7.2} ms ({:6.1} MB/s)",
        corpus_generic_s * 1e3,
        mb_per_sec(total_bytes, corpus_generic_s)
    );
}

#[test]
#[ignore = "throughput benchmark; run with --release -- --ignored --nocapture"]
fn fmt_throughput_baseline_check_kayo_and_full_corpus() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let opts = FormatOptions::default();
    bench_check_kayo(&repo_root, opts);
    bench_full_corpus(&repo_root, opts);
}
