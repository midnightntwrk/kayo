#![forbid(unsafe_code)]
//! Unit tests for `kayo-lang` CST formatting, dynamic CRLF, cleanups, resilient & range formatting.

use std::path::Path;

use super::{
    FormatOptions, SourceCorpusExclusionCache, expand_smashed_lines, format_range, format_source,
    format_source_detailed, format_source_resilient, is_source_corpus_excluded, sort_imports,
    synthesize_crlf,
};

#[test]
fn cst_fmt_preserves_hex_literals_pipes_trailing_commas_and_trailing_comments() {
    let src = concat!(
        "// header\n",
        "pub fn demo(x: U8) -> U8 {\n",
        "    let mask = 0xC7; // keep on mask\n",
        "    let env = new Env {\n",
        "        a: 0x01,\n",
        "        b: 0x02,\n",
        "    };\n",
        "    let res = x\n",
        "        |> add_one()\n",
        "        |> mask_with(mask);\n",
        "    res\n",
        "}\n",
    );
    let out = format_source(src).expect("format cleanly");
    assert!(out.contains("0xC7"), "hex literal must survive:\n{out}");
    assert!(out.contains("0x01"), "hex literal must survive:\n{out}");
    assert!(out.contains("|> add_one()"), "pipe operator must survive:\n{out}");
    assert!(
        out.contains("let mask = 0xC7; // keep on mask\n"),
        "trailing comment must stay on same line:\n{out}"
    );
    assert!(
        out.contains("new Env {\n        a: 0x01,\n        b: 0x02,\n    }"),
        "multi-line trailing-comma struct must NOT be smashed:\n{out}"
    );
}

#[test]
fn non_destructive_steering_preserves_multiline_even_if_trailing_comma_omitted() {
    let src = "fn f() -> S {\n    new S {\n        a: 1,\n        b: 2\n    }\n}\n";
    let out = format_source(src).expect("format cleanly");
    assert_eq!(
        out,
        "fn f() -> S {\n    new S {\n        a: 1,\n        b: 2,\n    }\n}\n"
    );
}

#[test]
fn trailing_comma_never_corrupts_string_containing_double_slash() {
    let src = concat!(
        "fn urls() -> List<Str> {\n",
        "    [\n",
        "        \"http://a\",\n",
        "        \"http://b // not a comment\"\n",
        "    ]\n",
        "}\n",
    );
    let out = format_source(src).expect("format string with // cleanly");
    assert!(
        out.contains("\"http://b // not a comment\",\n"),
        "comma must be appended AFTER closing quote, not inside string:\n{out}"
    );
}

#[test]
fn dynamic_crlf_formats_identically_to_lf_with_line_comments() {
    let lf = concat!(
        "// file header\n",
        "pub fn demo(x: U8) -> U8 {\n",
        "    let s = \"keep\\ninside\"; // trailing comment\n",
        "    x + 1\n",
        "}\n",
    );
    let crlf = synthesize_crlf(lf);
    assert!(crlf.contains("\r\n"), "synthesized CRLF must contain \\r\\n");
    assert!(!crlf.contains("keep\r\ninside"), "string must not be mutated");
    let out_lf = format_source(lf).expect("format LF");
    let out_crlf = format_source(&crlf).expect("format CRLF");
    assert_eq!(out_crlf, out_lf);
    assert!(!out_crlf.contains('\r'), "formatted output must normalize to LF");
}

#[test]
fn sort_imports_preserves_headers_eof_comments_blank_groups_multiline_and_fmt_off() {
    // 1. File header stays pinned above sorted imports; EOF `//` comment does not swallow next import.
    let src = "// File header\n\nimport zeta::{b, a};\nimport alpha::{c}; // eof comment";
    let (sorted, changed) = sort_imports(src, FormatOptions::default()).expect("sort imports");
    assert!(changed);
    assert!(
        sorted.starts_with("// File header\n\nimport alpha::{c}; // eof comment\nimport zeta::{a, b};\n"),
        "unexpected sorted output:\n{sorted}"
    );

    // 2. Blank-line separated import groups stay independent.
    let grouped = "import z;\nimport a;\n\nimport y;\nimport b;\n\nfn f() -> U8 {\n    1\n}\n";
    let (sorted_g, _) = sort_imports(grouped, FormatOptions::default()).expect("sort grouped");
    assert!(
        sorted_g.starts_with("import a;\nimport z;\n\nimport b;\nimport y;\n"),
        "blank-line groups must not merge:\n{sorted_g}"
    );

    // 3. Multi-line ImportList stays multi-line when sorted.
    let ml = "import mod_a::{\n    z_item,\n    a_item,\n};\n\nfn f() -> U8 {\n    1\n}\n";
    let (sorted_ml, _) = sort_imports(ml, FormatOptions::default()).expect("sort multiline");
    assert!(
        sorted_ml.contains("import mod_a::{\n    a_item,\n    z_item,\n};"),
        "multiline ImportList must stay multiline:\n{sorted_ml}"
    );
}

#[test]
fn fmt_off_word_boundaries_and_nested_delims_work() {
    // `offset` / `once` must NOT trigger `// kayo-fmt: off` / `on`.
    let not_off = "// kayo-fmt: offset table\nfn a(x:U8)->U8{x+1}\n";
    let out = format_source(not_off).expect("offset must not disable fmt");
    assert!(
        out.contains("fn a(x: U8) -> U8 {\n    x + 1\n}\n"),
        "offset comment must not suppress formatting:\n{out}"
    );

    // `// kayo-fmt: off` inside a multi-line delimited list preserves alignment.
    let nested = concat!(
        "fn table() -> List<U8> {\n",
        "    [\n",
        "        // kayo-fmt: off\n",
        "        0x01,  0x02,\n",
        "        // kayo-fmt: on\n",
        "        0x03,\n",
        "    ]\n",
        "}\n",
    );
    let out_nested = format_source(nested).expect("nested fmt_off");
    assert!(out_nested.contains("0x01,  0x02,"), "nested fmt_off must preserve spacing:\n{out_nested}");
}

#[test]
fn block_trailing_commas_and_fmt_off_and_resilient_and_cleanups_work() {
    let blk = "struct S {\n    a: U8,\n    b: U8\n}\n\nfn g(x: U8) -> U8 {\n    match x {\n        0 => 1,\n        _ => 2\n    }\n}\n";
    let blk_out = format_source(blk).expect("format block trailing commas");
    assert!(blk_out.contains("b: U8,\n}"), "{blk_out}");
    assert!(blk_out.contains("_ => 2,\n    }"), "{blk_out}");

    let off = concat!(
        "fn a() -> U8 { 1 }\n\n",
        "// kayo-fmt: off\n",
        "fn  table( x : U8 ) -> U8 {   x+1   }\n",
        "// kayo-fmt: on\n\n",
        "fn c() -> U8 { 2 }\n",
    );
    let off_out = format_source(off).expect("format with kayo-fmt: off");
    assert!(off_out.contains("fn  table( x : U8 ) -> U8 {   x+1   }\n"), "{off_out}");
    assert!(off_out.contains("fn c() -> U8 {\n    2\n}\n"), "{off_out}");

    // Resilient formatting preserves BOTH error-node decls AND 0-Error-node syntax-error decls!
    let broken = "fn ok(x:U8)->U8{x+1}\n\nfn broken( x : U8 ) -> U8 {  let  =  1;  }\n\nfn ok2(y:U8)->U8{y+2}\n";
    let res = format_source_resilient(broken, FormatOptions::default());
    assert!(res.had_errors);
    assert!(
        res.formatted.contains("fn ok(x: U8) -> U8 {\n    x + 1\n}"),
        "{}",
        res.formatted
    );
    assert!(
        res.formatted.contains("fn broken( x : U8 ) -> U8 {  let  =  1;  }"),
        "0-Error-node broken decl must be preserved verbatim:\n{}",
        res.formatted
    );
    assert!(
        res.formatted.contains("fn ok2(y: U8) -> U8 {\n    y + 2\n}"),
        "{}",
        res.formatted
    );

    // Range formatting only touches selected decl and respects `// kayo-fmt: off`.
    let two = "fn a(x:U8)->U8{x+1}\n\nfn b(y:U8)->U8{y+2}\n";
    let b_pos = two.find("fn b").expect("find fn b");
    let edit = format_range(two, b_pos, two.len(), FormatOptions::default())
        .expect("range fmt")
        .expect("should edit fn b");
    assert!(edit.0 >= b_pos - 2);
    assert!(edit.2.contains("fn b(y: U8) -> U8"));

    let off_range = "// kayo-fmt: off\nfn a(x:U8)->U8{x+1}\n// kayo-fmt: on\n";
    let a_pos = off_range.find("fn a").expect("find fn a");
    assert!(
        format_range(off_range, a_pos, a_pos + 10, FormatOptions::default())
            .expect("range inside fmt_off")
            .is_none(),
        "format_range must respect enclosing kayo-fmt: off"
    );

    // FMT-8: expand_smashed_lines + sort_imports
    let crammed = "struct S {\n    alpha_field_one: U64,\n    beta_field_two: U64,\n    gamma_field_three: U64,\n    delta_field_four: U64,\n    epsilon_field_five: U64,\n}\n\nfn f() -> S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
    let (expanded, cnt) = expand_smashed_lines(crammed, FormatOptions::default()).expect("expand");
    assert_eq!(cnt, 1);
    assert!(expanded.contains("alpha_field_one: 1000000000,\n"), "{expanded}");

    let unsorted = "import zeta::{b, a};\nimport alpha::{d, c};\n\nfn f() -> U8 {\n    1\n}\n";
    let (sorted, changed) = sort_imports(unsorted, FormatOptions::default()).expect("sort");
    assert!(changed);
    assert!(sorted.starts_with("import alpha::{c, d};\nimport zeta::{a, b};\n"), "{sorted}");
}

#[test]
fn smashed_line_lint_flags_crammed_struct_but_ignores_u256_constants() {
    let crammed = concat!(
        "fn f() -> S {\n",
        "    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n",
        "}\n",
    );
    let det = format_source_detailed(crammed, FormatOptions::default()).expect("format");
    assert_eq!(det.lints.len(), 1, "expected 1 smashed-line lint: {:?}", det.lints);

    let u256_ok = "fn max_u256() -> U256 {\n    U256::from_int(115792089237316195423570985008687907853269984665640564039457584007913129639935)\n}\n";
    let det2 = format_source_detailed(u256_ok, FormatOptions::default()).expect("format");
    assert!(det2.lints.is_empty(), "U256 literal must not trigger lint");
}

#[test]
fn source_driver_corpus_exclusion_protects_corpus_but_allows_spec() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let corpus_file = repo_root.join("semantics/kayo-lang/corpus/01-wrapping-arith.kayo");
    let spec_file = repo_root.join("semantics/kayo-lang/spec/main.kayo");
    let mut cache = SourceCorpusExclusionCache::new();
    for member in ["private-1/lib.kayo", "diamond-import/main.kayo"] {
        let p = repo_root.join("semantics/kayo-lang/corpus/projects").join(member);
        assert!(cache.is_excluded(&p));
    }
    assert!(is_source_corpus_excluded(&corpus_file));
    assert!(!cache.is_excluded(&spec_file));
}

#[test]
fn full_corpus_and_spec_differential_parity_against_syntax_kayo() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let spec_path = repo_root.join("semantics/kayo-lang/spec/kayo.toml");
    let core = crate::lang::elaborate_project_or_path(&spec_path)
        .expect("elaborate self-hosted kayo-lang spec");
    let kayo_lang = core
        .grammars
        .iter()
        .find(|g| g.name == "KayoLang")
        .expect("KayoLang grammar");

    let mut files = Vec::new();
    for dir in [
        repo_root.join("semantics/kayo-lang/spec"),
        repo_root.join("semantics/kayo-lang/corpus"),
    ] {
        collect_kayo_files(&dir, &mut files);
    }
    files.sort();

    let mut checked = 0usize;
    let mut matched = 0usize;
    let mut skipped_tier_bc = 0usize;
    let mut failures = Vec::new();
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let rust_cst = crate::lang::parser::parse_cst(&src);
        if !rust_cst.is_ok() {
            continue;
        }
        let rust_fmt = match format_source(&src) {
            Ok(f) => f,
            Err(err) => {
                failures.push(format!("[RUST-FMT-ERR] {}: {err}", path.display()));
                continue;
            }
        };
        let gen_cst = crate::lang::cst::parse_grammar_cst_resilient(kayo_lang, &src);
        if !gen_cst.is_ok() {
            let fname = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
            if matches!(fname, "tier-b.kayo" | "tier-b-modes.kayo" | "tier-c.kayo") {
                skipped_tier_bc += 1;
                continue;
            }
            let diag = gen_cst
                .diagnostics
                .first()
                .map_or_else(|| "parse err".to_owned(), |d| format!("{}: {}", d.span.line, d.message));
            failures.push(format!("[PARSE] {}: {diag}", path.display()));
            continue;
        }
        checked += 1;
        match crate::lang::cst::format_grammar_source(kayo_lang, &src) {
            Ok(gen_fmt) if gen_fmt == rust_fmt => {
                matched += 1;
            }
            Ok(gen_fmt) => {
                let diff = super::oracle::first_diff_line(&rust_fmt, &gen_fmt);
                failures.push(format!("[DIFF] {}: {diff}", path.display()));
            }
            Err(err) => {
                failures.push(format!("[ERR] {}: {err}", path.display()));
            }
        }
    }

    eprintln!(
        "Full corpus+spec differential parity: {matched}/{checked} matched (skipped {skipped_tier_bc} Tier-B/C grammar files, {} failures)",
        failures.len()
    );
    for f in failures.iter().take(40) {
        eprintln!("  {f}");
    }
    assert!(
        checked >= 340,
        "expected >= 340 parseable corpus/spec files, got {checked}"
    );
    assert!(
        failures.is_empty(),
        "{}/{} valid corpus/spec files diverged (showing first 40 above)",
        failures.len(),
        checked
    );
}

fn collect_kayo_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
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
