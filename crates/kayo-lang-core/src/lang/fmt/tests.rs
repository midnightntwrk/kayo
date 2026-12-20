#![forbid(unsafe_code)]
//! Unit tests for `kayo-lang` CST formatting, dynamic CRLF, cleanups, resilient & range formatting.

use std::path::Path;

use super::{
    SourceCorpusExclusionCache, expand_smashed_lines, format_range, format_source,
    format_source_detailed, format_source_resilient, is_source_corpus_excluded, parse_kayo_cst,
    sort_imports, synthesize_crlf,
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
    let (sorted, changed) = sort_imports(src).expect("sort imports");
    assert!(changed);
    assert!(
        sorted.starts_with("// File header\n\nimport alpha::{c}; // eof comment\nimport zeta::{a, b};\n"),
        "unexpected sorted output:\n{sorted}"
    );

    // 2. Blank-line separated import groups stay independent.
    let grouped = "import z;\nimport a;\n\nimport y;\nimport b;\n\nfn f() -> U8 {\n    1\n}\n";
    let (sorted_g, _) = sort_imports(grouped).expect("sort grouped");
    assert!(
        sorted_g.starts_with("import a;\nimport z;\n\nimport b;\nimport y;\n"),
        "blank-line groups must not merge:\n{sorted_g}"
    );

    // 3. Multi-line ImportList stays multi-line when sorted.
    let ml = "import mod_a::{\n    z_item,\n    a_item,\n};\n\nfn f() -> U8 {\n    1\n}\n";
    let (sorted_ml, _) = sort_imports(ml).expect("sort multiline");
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

    // Resilient formatting preserves broken declarations while formatting healthy siblings!
    let broken = "fn ok(x:U8)->U8{x+1}\n\nfn broken( x : U8 ) -> U8 {  let  =  1;  }\n\nfn ok2(y:U8)->U8{y+2}\n";
    let res = format_source_resilient(broken);
    assert!(res.had_errors);
    assert!(
        res.formatted.contains("fn ok(x: U8) -> U8 {\n    x + 1\n}"),
        "{}",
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
    let edit = format_range(two, b_pos, two.len())
        .expect("range fmt")
        .expect("should edit fn b");
    assert!(edit.0 >= b_pos - 2);
    assert!(edit.2.contains("fn b(y: U8) -> U8"));

    let off_range = "// kayo-fmt: off\nfn a(x:U8)->U8{x+1}\n// kayo-fmt: on\n";
    let a_pos = off_range.find("fn a").expect("find fn a");
    assert!(
        format_range(off_range, a_pos, a_pos + 10)
            .expect("range inside fmt_off")
            .is_none(),
        "format_range must respect enclosing kayo-fmt: off"
    );

    // FMT-8: expand_smashed_lines + sort_imports
    let crammed = "struct S {\n    alpha_field_one: U64,\n    beta_field_two: U64,\n    gamma_field_three: U64,\n    delta_field_four: U64,\n    epsilon_field_five: U64,\n}\n\nfn f() -> S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
    let (expanded, cnt) = expand_smashed_lines(crammed).expect("expand");
    assert_eq!(cnt, 1);
    assert!(expanded.contains("alpha_field_one: 1000000000,\n"), "{expanded}");

    let unsorted = "import zeta::{b, a};\nimport alpha::{d, c};\n\nfn f() -> U8 {\n    1\n}\n";
    let (sorted, changed) = sort_imports(unsorted).expect("sort");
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
    let det = format_source_detailed(crammed).expect("format");
    assert_eq!(det.lints.len(), 1, "expected 1 smashed-line lint: {:?}", det.lints);

    let u256_ok = "fn max_u256() -> U256 {\n    U256::from_int(115792089237316195423570985008687907853269984665640564039457584007913129639935)\n}\n";
    let det2 = format_source_detailed(u256_ok).expect("format");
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
    let mut failures = Vec::new();
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let aot_cst = parse_kayo_cst(&src);
        if !aot_cst.is_ok() {
            continue;
        }
        assert_eq!(
            aot_cst.arena.full_text(),
            src,
            "lossless roundtrip failed on {}",
            path.display()
        );
        let aot_fmt = match format_source(&src) {
            Ok(f) => f,
            Err(err) => {
                failures.push(format!("[AOT-FMT-ERR] {}: {err}", path.display()));
                continue;
            }
        };
        let gen_cst = crate::lang::cst::parse_grammar_cst_with_options(kayo_lang, &src, false);
        if !gen_cst.is_ok() {
            let diag = gen_cst
                .diagnostics
                .first()
                .map_or_else(|| "parse err".to_owned(), |d| format!("{}: {}", d.span.line, d.message));
            failures.push(format!("[PARSE] {}: {diag}", path.display()));
            continue;
        }
        checked += 1;
        match crate::lang::cst::format_grammar_source(kayo_lang, &src) {
            Ok(gen_fmt) if gen_fmt == aot_fmt => {
                matched += 1;
            }
            Ok(gen_fmt) => {
                let diff = super::oracle::first_diff_line(&aot_fmt, &gen_fmt);
                failures.push(format!("[DIFF] {}: {diff}", path.display()));
            }
            Err(err) => {
                failures.push(format!("[ERR] {}: {err}", path.display()));
            }
        }
    }

    eprintln!(
        "Full corpus+spec differential parity: {matched}/{checked} matched ({} failures)",
        failures.len()
    );
    for f in failures.iter().take(40) {
        eprintln!("  {f}");
    }
    assert!(
        checked >= 350,
        "expected >= 350 parseable corpus/spec files, got {checked}"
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

#[test]
fn metamorphic_prefix_truncation_and_token_deletion_are_lossless_and_idempotent() {
    let sample = concat!(
        "// header comment\n",
        "struct Pair {\n",
        "    a: Int,\n",
        "    b: Int,\n",
        "}\n\n",
        "pub fn compute(x: Int, y: Int) -> Int {\n",
        "    let p = new Pair { a: x, b: y }; // inline\n",
        "    match p.a {\n",
        "        0 => p.b,\n",
        "        _ => p.a + p.b,\n",
        "    }\n",
        "}\n",
    );

    // 1. Prefix-truncation sweep: every char-aligned prefix parses losslessly & formats idempotently.
    let mut cut = 0usize;
    while cut <= sample.len() {
        if sample.is_char_boundary(cut) {
            let prefix = &sample[..cut];
            let cst = parse_kayo_cst(prefix);
            assert_eq!(
                cst.arena.full_text(),
                prefix,
                "lossless CST failed on prefix len={cut}"
            );
            let r1 = format_source_resilient(prefix);
            let r2 = format_source_resilient(&r1.formatted);
            assert_eq!(
                r1.formatted, r2.formatted,
                "resilient fmt not idempotent on prefix len={cut}"
            );
        }
        cut += 7;
    }

    // 2. Single-token deletion sweep over every non-trivia token.
    let full_cst = parse_kayo_cst(sample);
    for idx in 0..full_cst.arena.tokens.len() {
        let tid = crate::lang::syntax_tree::TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
        let (ts, te) = full_cst.arena.token_trimmed_range(tid);
        if ts >= te {
            continue;
        }
        let mut deleted = String::with_capacity(sample.len());
        deleted.push_str(&sample[..ts]);
        deleted.push_str(&sample[te..]);
        let cst = parse_kayo_cst(&deleted);
        assert_eq!(cst.arena.full_text(), deleted, "lossless failed deleting tok #{idx}");
        let r1 = format_source_resilient(&deleted);
        let r2 = format_source_resilient(&r1.formatted);
        assert_eq!(
            r1.formatted, r2.formatted,
            "resilient fmt not idempotent after deleting tok #{idx}"
        );
    }
}

#[test]
fn metamorphic_product_space_trivia_fmt_off_cleanups_and_crlf_regressions() {
    // Bug #5: inline `/* */` before punctuation must not create double or trailing spaces.
    let inline_blk = "fn f(a: Int, b: Int) -> Int {\n    let x = a /* note */;\n    x + b\n}\n";
    let out_blk = format_source(inline_blk).expect("format inline block comment");
    assert!(
        out_blk.contains("let x = a /* note */;\n"),
        "inline block comment before `;` drifted:\n{out_blk}"
    );
    assert!(!out_blk.contains("  /*"), "double space before block comment:\n{out_blk}");

    // Bug #8: trailing `// kayo-fmt: off` disables formatting until `// kayo-fmt: on`.
    let trailing_off = concat!(
        "fn a() -> Int { 1 } // kayo-fmt: off\n",
        "fn  raw( x : Int ) -> Int {   x+1   }\n",
        "// kayo-fmt: on\n\n",
        "fn b() -> Int { 2 }\n",
    );
    let out_toff = format_source(trailing_off).expect("format trailing fmt_off");
    assert!(
        out_toff.contains("fn  raw( x : Int ) -> Int {   x+1   }"),
        "trailing fmt_off must protect next decl:\n{out_toff}"
    );
    assert!(
        out_toff.contains("fn b() -> Int {\n    2\n}\n"),
        "decl after fmt_on must format:\n{out_toff}"
    );

    // Bug #12: CRLF inside a `// kayo-fmt: off` region normalizes cleanly to LF.
    let crlf_off = "// kayo-fmt: off\r\nfn  keep( x : Int ) -> Int {  x  }\r\n// kayo-fmt: on\r\n";
    let out_crlf = format_source(crlf_off).expect("format CRLF inside fmt_off");
    assert!(!out_crlf.contains('\r'), "CRLF must normalize to LF even inside fmt_off");
    assert!(out_crlf.contains("fn  keep( x : Int ) -> Int {  x  }"));

    // Bug #15: sort_imports preserves post-fmt_off runs and trailing-comma steering.
    let post_off_imports = concat!(
        "// kayo-fmt: off\n",
        "import pinned_z;\n",
        "import pinned_a;\n",
        "// kayo-fmt: on\n",
        "import zeta;\n",
        "import alpha;\n\n",
        "fn f() -> Int {\n",
        "    1\n",
        "}\n",
    );
    let (sorted_post, changed) = sort_imports(post_off_imports).expect("sort post-fmt_off");
    assert!(changed);
    assert!(
        sorted_post.contains("import pinned_z;\nimport pinned_a;")
            && sorted_post.contains("// kayo-fmt: on\nimport alpha;\nimport zeta;\n"),
        "post-fmt_off import run must still be sorted:\n{sorted_post}"
    );
}

#[test]
fn metamorphic_declaration_isolation_and_range_boundary_sweep() {
    let decl_a = "fn alpha(x: Int) -> Int {\n    x + 1\n}\n";
    let decl_b = "fn beta(y: Int) -> Int {\n    y * 2\n}\n";
    let combined = format!("{decl_a}\n{decl_b}");
    let fa = format_source(decl_a).expect("fmt A");
    let fb = format_source(decl_b).expect("fmt B");
    let fab = format_source(&combined).expect("fmt A+B");
    assert_eq!(fab, format!("{fa}\n{fb}"), "declaration isolation violated");

    // Range-boundary sweep across messy two-decl file: never panics or corrupts sibling.
    let messy = "fn a(x:Int)->Int{x+1}\n\nfn b(y:Int)->Int{y+2}\n";
    let b_start = messy.find("fn b").expect("fn b");
    for &(s, e) in &[
        (0, 0),
        (0, 1),
        (b_start.saturating_sub(1), b_start),
        (b_start, messy.len()),
        (b_start + 3, messy.len().saturating_sub(1)),
    ] {
        if let Ok(Some((es, ee, repl))) = format_range(messy, s, e) {
            let mut patched = String::new();
            patched.push_str(&messy[..es]);
            patched.push_str(&repl);
            patched.push_str(&messy[ee..]);
            assert!(
                parse_kayo_cst(&patched).is_ok(),
                "range edit ({s}..{e}) -> ({es}..{ee}) produced invalid syntax:\n{patched}"
            );
        }
    }
}

#[test]
fn adversarial_non_c_dsls_preserve_comments_custom_seps_group_families_and_merge_hazards() {
    // 1. Haskell/SQL `--` comments + `|` separator + non-`*List` names (`Seq`/`More`/`End`)
    //    + per-statement `group` equivalence families (`group Stmt::Use, Stmt::Alias; group Stmt::Let;`).
    let spec = r#"
enum Prog { Prog(Seq) }
enum Seq { End, One(Stmt), More(Stmt, Seq) }
enum Stmt { Use(Str), Alias(Str), Let(Str, Expr) }
enum Expr { Var(Str), PipePair(Expr, Expr), Or(Expr, Expr), Items(Items) }
enum Items { Empty, Single(Str), Pair(Str, Items) }

tokens NonCLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] DashComment = "--[^\n]*",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}

grammar NonC: NonCLex <-> Prog {
    Prog {
        ss:Seq <-> Prog::Prog(ss);
    }
    Seq -> Seq {
        <-> Seq::End;
        s:Stmt <-> Seq::One(s);
        s:Stmt rest:Seq <-> Seq::More(s, rest);
    }
    Stmt -> Stmt {
        "use" Ident(m) ";" <-> Stmt::Use(m);
        "alias" Ident(a) ";" <-> Stmt::Alias(a);
        "let" Ident(v) "=" e:Expr ";" <-> Stmt::Let(v, e);
    }
    Expr -> Expr {
        Ident(x) <-> Expr::Var(x);
        a:Expr "||" b:Expr <-> Expr::Or(a, b);
        "(" its:Items ")" <-> Expr::Items(its);
        precedence {
            left Expr::Or;
        }
    }
    Items -> Items {
        <-> Items::Empty;
        Ident(x) <-> Items::Single(x);
        Ident(x) ":" rest:Items <-> Items::Pair(x, rest);
    }
    format {
        blank_line Prog::Prog.ss;
        group Stmt::Use, Stmt::Alias;
        group Stmt::Let;
        steerable Items;
        tight_before ";", ":";
        tight_inside "(" ")";
    }
}
"#;
    let core = crate::lang::elaborate_spec(spec).expect("elaborate NonC DSL");
    let g = &core.grammars[0];
    let src = concat!(
        "-- leading dash comment\n",
        "use  foo ;\n",
        "alias  bar ; -- trailing dash\n",
        "let  x = ( a : b : );\n",
        "let  y = a  ||  b ;\n",
    );
    let out = crate::lang::cst::format_grammar_source(g, src).expect("format NonC DSL");
    assert!(out.contains("-- leading dash comment\n"), "dash comment dropped:\n{out}");
    assert!(out.contains("alias bar; -- trailing dash\n"), "trailing dash dropped:\n{out}");
    // `Use` + `Alias` share one `group` family -> packed with single newline; blank line before `Let`!
    assert!(
        out.contains("use foo;\nalias bar; -- trailing dash\n\nlet x = (\n    a:\n    b:\n);\nlet y = a || b;\n"),
        "expected per-statement group families & custom `:` steerable sep, got:\n{out}"
    );

    // 2. Maximal-munch guard: tight `|` next to `|` MUST NOT merge into `||`!
    let merge_spec = r#"
enum M { Two(Str, Str), Or(Str, Str) }
tokens MLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar MergeG: MLex <-> M {
    "|" "|" Ident(a) Ident(b) <-> M::Two(a, b);
    Ident(a) "||" Ident(b) <-> M::Or(a, b);
    format {
        tight M::Two;
    }
}
"#;
    let core_m = crate::lang::elaborate_spec(merge_spec).expect("elaborate MergeG");
    let gm = &core_m.grammars[0];
    let out_m = crate::lang::cst::format_grammar_source(gm, "| | foo bar\n").expect("format MergeG");
    assert!(
        out_m.starts_with("| |"),
        "maximal-munch guard must prevent `|` + `|` merging into `||`, got: {out_m:?}"
    );
}

#[test]
fn formatter_2d_and_metamorphic_suite_on_kayo_lang() {
    use std::collections::BTreeSet;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../semantics/kayo-lang");
    let mut sources = Vec::new();
    for dir in [root.join("corpus"), root.join("corpus/fmt"), root.join("spec")] {
        if let Ok(rd) = std::fs::read_dir(&dir) {
            for ent in rd.flatten() {
                let p = ent.path();
                if p.extension().is_some_and(|e| e == "kayo")
                    && let Ok(src) = std::fs::read_to_string(&p)
                {
                    sources.push(src);
                }
            }
        }
    }
    let mut term_pairs_hit = BTreeSet::new();
    let mut dirs_hit = BTreeSet::new();
    let mut trivia_hit = BTreeSet::new();
    let mut dir_trivia_hit = BTreeSet::new();
    let mut lr_hits = BTreeSet::new();
    let mut hazards_hit = BTreeSet::new();
    let mut valid_sources = Vec::new();
    let mut fmt_mutant_corpus = Vec::new();
    for src in &sources {
        let mut c_lr = BTreeSet::new();
        let parsed = super::parse_kayo_cst_with_lr_hits(src, &mut c_lr);
        if parsed.is_ok()
            && let Ok(det) = super::format_parsed_detailed(src, &parsed, true)
        {
            valid_sources.push(src.clone());
            if !det.unchanged {
                fmt_mutant_corpus.push((src.clone(), det.formatted.clone()));
            }
            lr_hits.extend(c_lr);
            dirs_hit.extend(det.coverage.directives_hit.iter().cloned());
            term_pairs_hit.extend(det.coverage.token_term_pairs_hit.iter().copied());
            trivia_hit.extend(det.coverage.trivia_shapes_hit.iter().copied());
            dir_trivia_hit.extend(det.coverage.directive_trivia_hits.iter().copied());
            hazards_hit.extend(det.coverage.merge_hazards_hit.iter().cloned());
        }
    }
    let all_dirs = super::kayo_lang_directive_keys();
    let miss_dirs: Vec<_> = all_dirs.iter().filter(|d| !dirs_hit.contains(*d)).collect();
    let survived_mutants: Vec<_> = super::GenericFmtMutantKind::ALL
        .iter()
        .copied()
        .filter(|&m| {
            !fmt_mutant_corpus.iter().any(|(src, canon)| {
                match super::format_source_with_mutant(src, m) {
                    Err(_) => true,
                    Ok(out) => out != *canon,
                }
            })
        })
        .map(super::GenericFmtMutantKind::id)
        .collect();
    let lr_bounds = super::kayo_lang_lr_spacing_boundaries();
    let obs_bounds = super::kayo_lang_observed_spacing_boundaries(&term_pairs_hit);
    let miss_bounds: Vec<_> = lr_bounds.iter().filter(|b| !obs_bounds.contains(*b)).collect();
    let all_trivia = super::FmtTriviaShape::ALL;
    let miss_trivia: Vec<_> = all_trivia.iter().filter(|s| !trivia_hit.contains(s)).collect();
    let all_dt = super::kayo_lang_directive_trivia_pairs();
    let miss_dt: Vec<_> = all_dt.iter().filter(|p| !dir_trivia_hit.contains(p)).collect();
    let all_lr = super::kayo_lang_positive_resolved_conflicts();
    let miss_lr: Vec<_> = all_lr.iter().filter(|k| !lr_hits.contains(*k)).collect();
    let all_mh = super::kayo_lang_formable_merge_hazards();
    let miss_mh: Vec<_> = all_mh.iter().filter(|h| !hazards_hit.contains(*h)).collect();
    let meta = super::run_kayo_metamorphic_suite(&valid_sources);
    eprintln!(
        "2D summary: slots={}/{} (miss={:?})\nmutants={}/{} (survived={:?})\nbounds={}/{} (miss={:?})\ntrivia={}/{} (miss={:?})\ndir_trivia={}/{} (miss={:?})\nlr_conflicts={}/{} (miss_first10={:?})\nhazards={}/{} (miss={:?})\nmetamorphic={}/{} (fails={:?})",
        all_dirs.len() - miss_dirs.len(), all_dirs.len(), miss_dirs,
        super::GenericFmtMutantKind::ALL.len() - survived_mutants.len(), super::GenericFmtMutantKind::ALL.len(), survived_mutants,
        lr_bounds.len() - miss_bounds.len(), lr_bounds.len(), &miss_bounds[..miss_bounds.len().min(10)],
        all_trivia.len() - miss_trivia.len(), all_trivia.len(), miss_trivia,
        all_dt.len() - miss_dt.len(), all_dt.len(), miss_dt,
        all_lr.len() - miss_lr.len(), all_lr.len(), &miss_lr[..miss_lr.len().min(10)],
        all_mh.len() - miss_mh.len(), all_mh.len(), miss_mh,
        meta.passed(), meta.total(), meta.failures(),
    );
    assert!(survived_mutants.is_empty(), "surviving fmt mutants: {survived_mutants:?}");
    assert!(miss_dt.is_empty(), "missing 2D dir x trivia cells: {miss_dt:?}");
    assert_eq!(meta.passed(), meta.total(), "metamorphic failures: {:?}", meta.failures());
}

#[test]
fn fmt_preserves_canon_surface_on_elaboratable_and_unelaboratable_corpus() {
    use crate::lang::hash::canon_surface_source;
    // Unelaboratable type-error / unknown-symbol file MUST still format and preserve canon_surface.
    let unelaboratable = "pub fn broken(x: MissingType) -> Int { unknown_fn(x) + 1 }\ntest t { broken(0) }\n";
    assert!(
        crate::lang::elaborate_spec(unelaboratable).is_err(),
        "fixture must be unelaboratable"
    );
    let formatted = format_source(unelaboratable).expect("format unelaboratable file");
    assert_eq!(
        canon_surface_source(unelaboratable).expect("digest before"),
        canon_surface_source(&formatted).expect("digest after"),
        "canon_surface must stay invariant on unelaboratable files"
    );

    // Also sweep `semantics/kayo-lang/corpus/compiler/*.kayo` if present.
    let compiler_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../semantics/kayo-lang/corpus/compiler");
    if let Ok(rd) = std::fs::read_dir(&compiler_dir) {
        let mut checked = 0_usize;
        for ent in rd.flatten() {
            let p = ent.path();
            if p.extension().is_some_and(|e| e == "kayo")
                && let Ok(src) = std::fs::read_to_string(&p)
                && let Ok(before) = canon_surface_source(&src)
                && let Ok(out) = format_source(&src)
            {
                let after = canon_surface_source(&out).expect("re-parse formatted compiler fixture");
                assert_eq!(before, after, "canon_surface drifted on {}", p.display());
                checked += 1;
            }
        }
        assert!(checked > 0, "expected compiler corpus fixtures in {}", compiler_dir.display());
    }
}
