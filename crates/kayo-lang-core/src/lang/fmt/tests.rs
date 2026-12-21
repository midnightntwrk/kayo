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
            // FMT-29b: Zero-shadow-logic `lint_kayo_smashed_lines` MUST match `det.lints` on
            // every single corpus and spec file!
            let fast_lints = if det.unchanged {
                super::lint_kayo_smashed_lines(src, &parsed)
            } else {
                let after = super::parse_kayo_cst(&det.formatted);
                super::lint_kayo_smashed_lines(&det.formatted, &after)
            };
            assert_eq!(
                fast_lints, det.lints,
                "lint_kayo_smashed_lines drifted from format_parsed_detailed"
            );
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

#[test]
#[expect(clippy::too_many_lines, reason = "pins all 16 verified post-FMT-23 audit regressions in one test")]
fn fmt25_all_16_audit_regressions_pinned() {
    // Bug #1: Resilient formatter MUST NEVER glue CPCT+ deleted error tokens onto preceding tokens.
    let res = format_source_resilient("fn foo bar() -> Int { 1 }\n");
    assert!(res.had_errors);
    assert!(
        !res.formatted.contains("foobar"),
        "resilient formatter glued error token `bar` onto `foo`: {:?}",
        res.formatted
    );
    assert!(
        res.formatted.contains("foo bar"),
        "expected separated `foo bar`, got: {:?}",
        res.formatted
    );

    // Bug #2: Multiline steerable lists closed by non-brace tokens (`>`, `.`) pass full 5-oracle.
    let ml_generic = "fn f(m: Map<\n    Int,\n    Str\n>) -> Int { 0 }\n";
    let ml_generic_out = format_source(ml_generic).expect("multiline Map<...> must pass 5-oracle");
    assert!(ml_generic_out.contains("Int,"), "got:\n{ml_generic_out}");

    let ml_forall = "law l: forall a: Int,\n    b: Int. a == a;\n";
    let ml_forall_out = format_source(ml_forall).expect("multiline forall must pass 5-oracle");
    assert!(ml_forall_out.contains("forall"), "got:\n{ml_forall_out}");

    // Bug #17 (caught live by our new steerable-multiline-perturbation generator!):
    let ml_slice = "law l: forall [\n    s1,\n    s2\n] in M::steps. true;\n";
    let ml_slice_out = format_source(ml_slice).expect("multiline forall [s1, s2] must pass 5-oracle");
    assert!(!ml_slice_out.contains("s2,"), "forall slice must not emit trailing comma:\n{ml_slice_out}");

    // Bug #3: Exact lexer-backed merge oracle prevents `1 . 0` -> `1.0`, `( * x)` -> `(*`, UTF-8 gluing.
    let ocaml_float_spec = r#"
enum OExpr { Num(Str), Flt(Str), Star(OExpr), Wrap(OExpr), Dot(OExpr, OExpr) }
tokens OLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] BlockComment = "\(\*([^*]|\*[^)])*\*\)",
    FloatLit: Str = "[0-9]+\.[0-9]+",
    IntLit: Str = "[0-9]+",
}
grammar OLang: OLex <-> OExpr {
    IntLit(n) <-> OExpr::Num(n);
    FloatLit(f) <-> OExpr::Flt(f);
    "*" e:OExpr <-> OExpr::Star(e);
    "(" e:OExpr ")" <-> OExpr::Wrap(e);
    a:OExpr "." b:OExpr <-> OExpr::Dot(a, b);
    format {
        tight_around ".";
        tight_after "*";
        tight_inside "(" ")";
    }
}
"#;
    let core_o = crate::lang::elaborate_spec(ocaml_float_spec).expect("elaborate OLang");
    let go = &core_o.grammars[0];
    let o_out = super::format_grammar_source(go, "( * 1 . 0 )\n").expect("OLang format");
    assert!(
        !o_out.contains("(*"),
        "must not glue `(` and `*` into OCaml block comment `(*`: {o_out:?}"
    );
    assert!(
        !o_out.contains("1.0"),
        "must not glue `1`, `.`, `0` into FloatLit `1.0`: {o_out:?}"
    );

    // Bug #4: KLT3 decoded `prod.rhs` yields real LR conflict skeletons (zero dummy `"$"`).
    let all_lr = super::kayo_lang_positive_resolved_conflicts();
    let sample_keys: std::collections::BTreeSet<String> =
        all_lr.iter().take(10).cloned().collect();
    let skeletons = super::kayo_lang_lr_conflict_skeletons(&sample_keys);
    for (k, sk) in &skeletons {
        assert!(
            !sk.contains('$'),
            "KLT3 LR conflict skeleton `{k}` still contains dummy `$`: {sk:?}"
        );
    }

    // Bug #5: `:` and `::` directives are not dropped by `rsplit_once(':')`, and `in:Enum::Variant:...`
    // is parsed cleanly by `applicable_directive_trivia_pairs`.
    let lr_bounds = super::kayo_lang_lr_spacing_boundaries();
    assert!(
        lr_bounds.iter().any(|(_, b)| b == "lit::"),
        "expected `tight_before::` boundary `lit::` in lr_spacing_boundaries"
    );
    assert!(
        lr_bounds.iter().any(|(_, b)| b == "lit:::") || lr_bounds.iter().any(|(a, _)| a == "lit:::"),
        "expected `tight_around:::` boundary `lit:::` in lr_spacing_boundaries"
    );
    let scoped_dt = super::generic::applicable_directive_trivia_pairs(&[
        "in:Enum::Variant:block:Foo".to_owned(),
    ]);
    assert!(
        scoped_dt.iter().any(|(d, _)| *d == super::FmtDirectiveKind::Block),
        "expected `Block` from `in:Enum::Variant:block:Foo`, got {scoped_dt:?}"
    );

    // Bug #6: Nested `|(a | b)|` lambda does NOT leak `|` onto subsequent `fn h`!
    let nested_pipe = concat!(
        "fn f() -> Int {\n",
        "    let g = |(a | b)| a;\n",
        "    1\n",
        "}\n\n",
        "fn h(x: Int, y: Int) -> Int {\n",
        "    x | y\n",
        "}\n",
    );
    let pipe_out = format_source(nested_pipe).expect("nested lambda pipe");
    assert!(
        pipe_out.contains("x | y"),
        "lambda `|` leaked into next fn: {pipe_out}"
    );

    // Bug #7: Non-`//` comment syntaxes (`#`, `--`, `/* ... */`) honor `kayo-fmt: off`!
    assert_eq!(super::lint::comment_toggles_fmt("# kayo-fmt: off"), Some(true));
    assert_eq!(super::lint::comment_toggles_fmt("-- kayo-fmt: on"), Some(false));
    assert_eq!(super::lint::comment_toggles_fmt("/* kayo-fmt: off */"), Some(true));
    assert_eq!(super::lint::comment_toggles_fmt("(* kayo-fmt: off *)"), Some(true));
    assert_eq!(super::lint::comment_toggles_fmt("{- kayo-fmt: on -}"), Some(false));

    // Bug #8: `kayo-fmt: off` preserves same-line decls, handles `seps[idx]` leading `on`,
    // mid-decl `on`, and unclosed EOF `off` indentation!
    let same_line_off = "// kayo-fmt: off\nfn a() -> Int { 1 } fn b() -> Int { 2 }\n// kayo-fmt: on\n";
    let same_line_out = format_source(same_line_off).expect("same-line fmt-off");
    assert!(
        same_line_out.contains("fn a() -> Int { 1 } fn b() -> Int { 2 }"),
        "same-line decls inside fmt-off must not split:\n{same_line_out}"
    );

    let mid_decl_on = concat!(
        "// kayo-fmt: off\n",
        "fn f(\n",
        "    x:Int,\n",
        "    // kayo-fmt: on\n",
        "    y:Int,\n",
        ") -> Int {\n",
        "    x+y\n",
        "}\n",
    );
    let mid_on_out = format_source(mid_decl_on).expect("mid-decl fmt-on");
    assert!(mid_on_out.contains("x:Int,"), "before `on` must stay verbatim:\n{mid_on_out}");
    assert!(mid_on_out.contains("y: Int,"), "after `on` must format:\n{mid_on_out}");
    assert!(mid_on_out.contains("x + y"), "body after `on` must format:\n{mid_on_out}");

    let eof_off = "fn a() -> Int { 1 }\n// kayo-fmt: off\n    // indented eof comment\n";
    let eof_off_out = format_source(eof_off).expect("unclosed EOF fmt-off");
    assert!(
        eof_off_out.contains("    // indented eof comment\n"),
        "unclosed EOF fmt-off must preserve EOF comment indentation:\n{eof_off_out:?}"
    );

    // Bug #9: `format_range` preserves leading blank line between decls AND does not glue same-line decls.
    let range_src = "fn a() -> Int { 1 }\n\nfn b(x:Int) -> Int { x+1 }\n";
    let b_start = range_src.find("fn b").expect("find fn b");
    let (rs, re, repl) = format_range(range_src, b_start, range_src.len())
        .expect("format_range")
        .expect("should produce edit");
    let spliced = format!("{}{}{}", &range_src[..rs], repl, &range_src[re..]);
    assert_eq!(
        spliced, "fn a() -> Int { 1 }\n\nfn b(x: Int) -> Int {\n    x + 1\n}\n",
        "format_range must preserve inter-decl blank line"
    );

    let same_line_range = "fn a(x:Int) -> Int { x+1 } fn b() -> Int { 2 }\n";
    let (rs2, re2, repl2) = format_range(same_line_range, 0, 10)
        .expect("format_range same-line")
        .expect("should produce edit");
    let spliced2 = format!("{}{}{}", &same_line_range[..rs2], repl2, &same_line_range[re2..]);
    assert!(
        spliced2.contains("} fn b()"),
        "format_range must not glue same-line decls: {spliced2:?}"
    );

    // Bug #12: `sort_imports` orders `import a::{x};` BEFORE `import a0;`.
    let imp_src = "import a0;\nimport a::{x};\nimport a;\n";
    let (sorted_imp, _) = sort_imports(imp_src).expect("sort_imports");
    let pos_plain = sorted_imp.find("import a;").expect("find import a");
    let pos_braced = sorted_imp.find("import a::{x};").expect("find import a::{x}");
    let pos_other = sorted_imp.find("import a0;").expect("find import a0");
    assert!(
        pos_plain < pos_braced && pos_braced < pos_other,
        "import a::{{x}} must sort right after `import a;` and before `import a0;`, got:\n{sorted_imp}"
    );

    // Bug #13: Bare `\r` in comment gap must NOT be misclassified as a LineComment.
    let bare_cr = "fn a() -> Int {\r    // c\n\r    1\r}\n";
    let cr_cst = super::parse_kayo_cst(bare_cr);
    assert!(cr_cst.is_ok(), "bare CR input should parse");
    assert_eq!(cr_cst.arena.full_text(), bare_cr, "bare CR CST must be lossless");
    for tr in &cr_cst.arena.trivia {
        if tr.text(bare_cr) == "\r" {
            assert!(
                !tr.is_comment(),
                "bare CR must not be classified as a comment, got {:?}",
                tr.kind
            );
        }
    }
    let cr_fmt = format_source(bare_cr).expect("bare CR should format cleanly");
    assert!(cr_fmt.contains("// c\n"), "bare CR comment preserved:\n{cr_fmt:?}");
}

#[test]
fn full_corpus_steerable_multiline_perturbation_passes_5_oracle() {
    use super::generic::{PF_EBNF_SEP, PF_STEERABLE};
    use crate::lang::syntax_tree::{NodeId, TokenId};
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../semantics/kayo-lang/corpus");
    let policy = super::kayo_lang_policy();
    let mut checked = 0usize;
    for ent in std::fs::read_dir(&dir).expect("read corpus dir").flatten() {
        let p = ent.path();
        if p.extension().is_none_or(|e| e != "kayo") {
            continue;
        }
        let Ok(src) = std::fs::read_to_string(&p) else {
            continue;
        };
        if src.contains("kayo-fmt: off") || src.contains("kayo-fmt:off") {
            continue;
        }
        let parsed = super::parse_kayo_cst(&src);
        if !parsed.is_ok() {
            continue;
        }
        for (nid_idx, nd) in parsed.arena.nodes.iter().enumerate() {
            let Some((_, pf)) = policy.prod_info_for(nd.kind) else {
                continue;
            };
            if (pf.flags & (PF_STEERABLE | PF_EBNF_SEP)) == 0 || nd.has_any_newline() || nd.full_len == 0 {
                continue;
            }
            let nid = NodeId(u32::try_from(nid_idx).unwrap_or(0));
            let (Some(ft), Some(lt)) = (parsed.arena.first_token(nid), parsed.arena.last_token(nid)) else {
                continue;
            };
            if let Some(pos) = (ft.0..=lt.0).find_map(|tid_u32| {
                let tid = TokenId(tid_u32);
                (parsed.arena.token_text(tid) == ",").then(|| {
                    let t = parsed.arena.token(tid);
                    (t.text_start + t.text_len) as usize
                })
            }) && pos < src.len()
                && src.is_char_boundary(pos)
            {
                let mut ml = String::with_capacity(src.len() + 2);
                ml.push_str(&src[..pos]);
                ml.push('\n');
                ml.push_str(&src[pos..]);
                format_source(&ml).unwrap_or_else(|e| {
                    panic!(
                        "steerable-multiline perturbation failed on {}: {e}",
                        p.display()
                    )
                });
                checked += 1;
                break;
            }
        }
    }
    assert!(checked > 50, "expected >50 corpus files perturbed, got {checked}");
}

#[test]
fn fmt29_lint_parity_3tok_merge_trailing_comma_and_sort_imports() {
    // 1. Zero-shadow-logic `lint_kayo_smashed_lines` parity on all 4 previously divergent shapes:
    //    (a) single-line PF_BLOCK struct (>140 chars) -> 0 lints (PF_BLOCK forces multiline)
    //    (b) multi-line open/close delim around long list -> 0 lints
    //    (c) single-line list containing a multi-line block `{ \n 1 \n }` -> 0 lints
    //    (d) compact <140-byte list that expands >140 chars after spacing -> 1 lint!
    let lint_cases = [
        (
            "single-line PF_BLOCK struct",
            "struct WideRecord { alpha_field_one: U64, beta_field_two: U64, gamma_field_three: U64, delta_field_four: U64, epsilon_field_five: U64 }\n",
            0usize,
        ),
        (
            "multiline open/close delim",
            "fn f() -> List<Int> {\n    [\n        1000000000000000000, 2000000000000000000, 3000000000000000000, 4000000000000000000, 5000000000000000000, 6000000000000000000, 7000000000000000000\n    ]\n}\n",
            0usize,
        ),
        (
            "internal multiline block in list",
            "fn f() -> List<Int> {\n    [{\n        1000000000000000000\n    }, 2000000000000000000, 3000000000000000000, 4000000000000000000, 5000000000000000000, 6000000000000000000, 7000000000000000000]\n}\n",
            0usize,
        ),
        (
            "compact <140B list expanding >140 chars after spacing",
            "fn f(a:Int)->List<Int>{[a+1,a+2,a+3,a+4,a+5,a+6,a+7,a+8,a+9,a+10,a+11,a+12,a+13,a+14,a+15,a+16,a+17,a+18,a+19,a+20,a+21,a+22,a+23,a+24,a+25]}\n",
            1usize,
        ),
    ];
    let eng = super::kayo_lang_engine();
    for (label, src, expected_count) in lint_cases {
        let parsed = super::parse_kayo_cst(src);
        assert!(parsed.is_ok(), "case `{label}` must parse");
        let fast = super::lint_kayo_smashed_lines(src, &parsed);
        let (_, _, full) = super::generic::format_grammar_cst_once(
            &eng.runtime,
            &parsed,
            &eng.policy,
            src,
            None,
            false,
        );
        assert_eq!(fast, full, "lint parity failed on `{label}`");
        assert_eq!(fast.len(), expected_count, "unexpected lint count on `{label}`");
    }

    // 2. 3-token FloatLit merge guard (`x.0. 1` -> `x.0 .1`, NEVER `x.0.1`)!
    let tuple_src = "fn f(t: ((Int, Int), Int)) -> Int {\n    t.0. 1\n}\n";
    let tuple_fmt = format_source(tuple_src).expect("chained tuple index must format cleanly");
    assert!(
        tuple_fmt.contains("t.0 .1"),
        "expected `t.0 .1` space preservation, got:\n{tuple_fmt}"
    );
    assert_eq!(
        format_source(&tuple_fmt).expect("idempotent"),
        tuple_fmt,
        "chained tuple index must be a fixed point"
    );

    // 3. Mid-import `// kayo-fmt: off` ... `// kayo-fmt: on` must not be reordered or duplicated!
    let mid_off = "import z_mod::{\n    // kayo-fmt: off\n    b,   a,\n    // kayo-fmt: on\n};\nimport a_mod;\n";
    let (sorted, _) = super::sort_imports(mid_off).expect("sort_imports must succeed");
    assert!(
        sorted.contains("b,   a,"),
        "mid-import fmt-off region must survive verbatim:\n{sorted}"
    );
    assert_eq!(
        sorted.matches("z_mod").count(),
        1,
        "mid-import fmt-off import must not be duplicated:\n{sorted}"
    );
}

#[test]
fn fmt30a_p0_machine_init_newline_dfa_block_comment_and_sep_oracle() {
    // 1. P0-1 regression: newline after `(` in `M::init(\n { a: 1, b: 2 }\n)` and `M::run(...)`
    //    must NEVER splice `,` after `{` or `}`, while `M::init({\n a: 1,\n b: 2,\n})` still
    //    formats as a multiline steerable field-init list!
    let p0_cases = [
        (
            "M::init newline after open paren",
            "fn f() -> Int {\n    M::init(\n        { a: 1, b: 2 }\n    )\n}\n",
            "fn f() -> Int {\n    M::init({ a: 1, b: 2 })\n}\n",
        ),
        (
            "M::run newline after open paren",
            "fn f() -> Int {\n    M::run(\n        { a: 1, b: 2 }\n    )\n}\n",
            "fn f() -> Int {\n    M::run({ a: 1, b: 2 })\n}\n",
        ),
        (
            "M::init multiline brace list",
            "fn f() -> Int {\n    M::init({\n        a: 1,\n        b: 2,\n    })\n}\n",
            "fn f() -> Int {\n    M::init({\n        a: 1,\n        b: 2,\n    })\n}\n",
        ),
    ];
    for (label, input, expected) in p0_cases {
        let got = format_source(input)
            .unwrap_or_else(|e| panic!("P0-1 case `{label}` failed: {e}"));
        assert_eq!(got, expected, "unexpected output for `{label}`");
        assert_eq!(
            format_source(&got).expect("idempotent"),
            got,
            "not idempotent for `{label}`"
        );
    }

    // 2. FastDfa::accepts_interior_newline(): `//[^\n]*\n?` is a line comment (NOT block!),
    //    while `/* ... */`, `(* ... *)`, and `{- ... -}` ARE block comments.
    let dfa_cases = [
        ("newline-consuming line comment", "//[^\\n]*\\n?", false),
        ("standard line comment", "//[^\\n]*", false),
        ("C block comment", "/\\*(?:[^*]|\\*+[^*/])*\\*+/", true),
        ("ML block comment", "\\(\\*(?:[^*]|\\*+[^*)])*\\*+\\)", true),
        ("Haskell block comment", "\\{-(?:[^-]|-+[^-}])*-+\\}", true),
    ];
    for (label, pat, expect_block) in dfa_cases {
        let dfa = crate::lang::grammar_lr::compile_token_dfa(pat)
            .unwrap_or_else(|e| panic!("compile_token_dfa `{label}`: {e}"));
        let fast = crate::lang::cst_runtime::FastDfa::from_token_dfa(&dfa);
        assert_eq!(
            fast.accepts_interior_newline(),
            expect_block,
            "wrong interior-newline classification for `{label}`"
        );
    }

    // 3. Non-`,` steerable separator oracle: a semicolon-separated DSL must reject stray `,`
    //    even if a bug injected `,` (no hardcoded `tok == ","` bypass in `oracle.rs`!).
    let semi_spec = r#"
enum Prog { List(ItemList) }
enum ItemList { Nil, Single(Int), Cons(Int, ItemList) }
tokens SemiLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar SemiLang: SemiLex <-> Prog {
    Prog {
        "[" xs:ItemList "]" <-> Prog::List(xs);
    }
    ItemList {
        <-> ItemList::Nil;
        Num(n) <-> ItemList::Single(n);
        Num(n) ";" rest:ItemList <-> ItemList::Cons(n, rest);
    }
    format {
        steerable ItemList;
    }
}
"#;
    let core = crate::lang::elaborate_spec(semi_spec).expect("elaborate SemiLang");
    let g = &core.grammars[0];
    let rt = crate::lang::cst_runtime::CompiledGrammarRuntime::build(g);
    let pol = super::generic::CompiledFormatPolicy::from_grammar(g, &rt);
    assert!(
        pol.separators().contains(";") && !pol.separators().contains(","),
        "SemiLang policy.separators() should contain `;` only, got {:?}",
        pol.separators()
    );
    let formatted = super::format_grammar_source(g, "[\n1;\n2\n]\n").expect("format SemiLang");
    assert_eq!(formatted, "[\n    1;\n    2;\n]\n");
}

#[test]
fn fmt30b_purdom_synthesis_coverage_and_universal_delim_sweep() {
    let eng = super::kayo_lang_engine();
    let rep = super::purdom::synthesize_purdom_report(&eng.runtime);
    assert!(
        rep.reachable_prods >= 200,
        "expected >=200 reachable productions in syntax.kayo KLT3, got {}",
        rep.reachable_prods
    );
    assert!(
        rep.fired_prods.len() * 100 >= rep.reachable_prods * 80,
        "Purdom fired {}/{} reachable productions (<80%)",
        rep.fired_prods.len(),
        rep.reachable_prods
    );
    assert!(
        !rep.sentences.is_empty(),
        "Purdom must synthesize concrete sentences"
    );

    let sample = [
        "fn f(x: Int) -> Int {\n    M::init({ a: x, b: 1 })\n}\n",
        "struct Pair { a: Int, b: Int }\n",
    ];
    let op_p = super::purdom::op_purdom_and_delim_break_sweep(
        &eng.runtime,
        &eng.policy,
        &sample,
        true,
    );
    assert!(
        op_p.failure.is_none(),
        "Purdom + delim-break sweep failed: {:?}",
        op_p.failure
    );
    assert!(
        op_p.probes >= 200,
        "expected >=200 Purdom + delim-break probes, got {}",
        op_p.probes
    );

    let op_h = super::purdom::op_dfa_lr_merge_hazard_sweep(&eng.runtime, &eng.policy, &sample, true);
    assert!(
        op_h.failure.is_none(),
        "DFA+LR merge-hazard sweep failed: {:?}",
        op_h.failure
    );

    let op_n = super::purdom::op_negative_and_adversarial_trivia_sweep(
        &eng.runtime,
        &eng.policy,
        &sample,
    );
    assert!(
        op_n.failure.is_none(),
        "Negative & adversarial trivia sweep failed: {:?}",
        op_n.failure
    );
    assert!(op_n.probes >= 8, "expected >=8 negative/adversarial probes");
}

#[test]
fn fmt30c_stage0_prod_layout_plan_invariants() {
    use super::generic::policy::BracePlanKind;

    let eng = super::kayo_lang_engine();
    let find_plan = |ctor: &str| {
        let idx = eng
            .runtime
            .prod_meta
            .iter()
            .position(|m| m.ctor.as_deref() == Some(ctor))
            .unwrap_or_else(|| panic!("missing prod `{ctor}`"));
        eng.policy
            .layout_plan(idx)
            .unwrap_or_else(|| panic!("missing layout_plan for `{ctor}`"))
    };

    // 1. KExpr::MachineInit / MachineRun: ONLY inner `{ fs }` (4..6) is steerable; outer `( { ... } )`
    //    (3..7) is statically rejected at grammar-compile time!
    for ctor in ["KExpr::MachineInit", "KExpr::MachineRun"] {
        let p = find_plan(ctor);
        assert_eq!(p.delim_steerables.len(), 1, "{ctor} delim_steerables: {:?}", p.delim_steerables);
        assert!(p.delim_steerables[0].is_brace);
        assert_eq!((p.delim_steerables[0].open_idx, p.delim_steerables[0].close_idx), (4, 6));
        assert_eq!(p.brace_plans.len(), 1);
        assert_eq!(p.brace_plans[0].kind, BracePlanKind::InlineOnly);
    }

    // 2. KFnDecl::Fn: coexists with BOTH AlwaysBlock `{ body }` AND inline `DelimSteerable` `( ps )`!
    let fn_plan = find_plan("KFnDecl::Fn");
    assert_eq!(fn_plan.brace_plans.len(), 1);
    assert_eq!(fn_plan.brace_plans[0].kind, BracePlanKind::AlwaysBlock);
    assert_eq!(fn_plan.delim_steerables.len(), 1);
    assert!(!fn_plan.delim_steerables[0].is_brace);

    // 3. KExpr::Tuple: `[Head, ",", KExprList]` is statically compiled as `is_head_tail = true`!
    let tup_plan = find_plan("KExpr::Tuple");
    assert_eq!(tup_plan.delim_steerables.len(), 1);
    assert!(tup_plan.delim_steerables[0].is_head_tail);
    assert_eq!(tup_plan.delim_steerables[0].sep_str, ",");

    // 4. KRuleBody::TransBrace: single `{ ... }` followed by `KRuleSecondBrace` -> `BlockUnlessFollowedByBrace`!
    let trans_brace_plan = find_plan("KRuleBody::TransBrace");
    assert_eq!(trans_brace_plan.brace_plans.len(), 1);
    assert_eq!(
        trans_brace_plan.brace_plans[0].kind,
        BracePlanKind::BlockUnlessFollowedByBrace
    );

    // 5. KRuleBody::TransIf: 3 `{ ... }` pairs -> `[SteeredBrace, SteeredBrace, AlwaysBlock]`!
    let trans_if_plan = find_plan("KRuleBody::TransIf");
    assert_eq!(trans_if_plan.brace_plans.len(), 3);
    assert_eq!(trans_if_plan.brace_plans[0].kind, BracePlanKind::SteeredBrace);
    assert_eq!(trans_if_plan.brace_plans[1].kind, BracePlanKind::SteeredBrace);
    assert_eq!(trans_if_plan.brace_plans[2].kind, BracePlanKind::AlwaysBlock);

    // 6. KStateExpr::Match & KPat::Struct: `no_trailing_sep` preserved (static safety floor + explicit)!
    let sm_plan = find_plan("KStateExpr::Match");
    assert!(sm_plan.delim_steerables[0].no_trailing_sep);
    assert!(
        !eng.policy.nt_can_derive_empty[usize::from(sm_plan.delim_steerables[0].list_nt)],
        "KStateMatchArmList cannot derive empty"
    );
    let ps_plan = find_plan("KPat::Struct");
    assert!(ps_plan.delim_steerables[0].no_trailing_sep);
    assert!(
        eng.policy.nt_can_derive_empty[usize::from(ps_plan.delim_steerables[0].list_nt)],
        "KFieldPatList can derive empty (so explicit steerable(no_trailing_sep) is load-bearing)"
    );
}

#[test]
fn fmt30c_ir_size_lint_only_parity_verify_sink_and_before_lints() {
    fn collect_kayo(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for e in entries.flatten() {
                let p = e.path();
                if p.is_dir() {
                    collect_kayo(&p, out);
                } else if p.extension().and_then(|s| s.to_str()) == Some("kayo") {
                    out.push(p);
                }
            }
        }
    }

    assert_eq!(
        std::mem::size_of::<super::generic::ir::FmtOp>(),
        8,
        "FmtOp MUST stay strictly 8 bytes"
    );

    // `FormatDetailed.before_lints` on a dirty crammed file points directly into original `src`!
    let dirty_crammed = "fn   f()  ->  S {\n    new S { alpha_field_one: 1000000000, beta_field_two: 2000000000, gamma_field_three: 3000000000, delta_field_four: 4000000000, epsilon_field_five: 5000000000 }\n}\n";
    let det = super::format_source_with_lints(dirty_crammed).expect("format dirty crammed");
    assert!(!det.unchanged);
    assert_eq!(det.before_lints.len(), 1);
    assert_eq!(det.lints.len(), 1);
    let fix = det.before_lints[0].fix.as_ref().expect("before_lints.fix");
    assert!(
        dirty_crammed[fix.start..].trim_start().starts_with("beta_field_two"),
        "before_lints.fix must point into original dirty `src`"
    );

    // LintOnlySink == EmitSink parity & VerifySink exact match across all 300+ corpus/spec files!
    let eng = super::kayo_lang_engine();
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../semantics/kayo-lang");
    let mut files = Vec::new();
    collect_kayo(&root, &mut files);
    files.sort();
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let parsed = super::parse_kayo_cst(&src);
        if !parsed.is_ok() {
            continue;
        }
        let (out, _, full_lints) = super::generic::format_grammar_cst_once(
            &eng.runtime,
            &parsed,
            &eng.policy,
            &src,
            None,
            false,
        );
        let fast_lints = super::generic::lint_arena_smashed_lines(
            &eng.runtime,
            &parsed,
            &eng.policy,
            &src,
        );
        assert_eq!(
            fast_lints,
            full_lints,
            "LintOnlySink drifted from EmitSink in {}",
            path.display()
        );
        let parsed_out = super::parse_kayo_cst(&out);
        assert!(parsed_out.is_ok());
        super::generic::verify_grammar_cst_idempotent(
            &eng.runtime,
            &parsed_out,
            &eng.policy,
            &out,
            None,
        )
        .unwrap_or_else(|e| panic!("VerifySink failed in {}: {e}", path.display()));
    }
}

#[test]
#[expect(clippy::too_many_lines, reason = "pins grammar, plan, layout, and mutant contracts for one DSL")]
fn fmt30_trailing_optional_ebnf_sep_lists_synthesize_trailing_sep_without_steerable() {
    use std::collections::BTreeSet;

    use super::GenericFmtMutantKind as M;
    use super::{FmtDirectiveKind, FmtTriviaShape};
    use crate::lang::cst::{EbnfListKind, format_grammar_source, parse_grammar_cst_resilient};

    let spec = r#"
enum Item { N(Str) }
enum Doc { Star(List<Item>), Plus(List<Item>), Plain(List<Item>) }
tokens TrailLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] LineComment = "//[^\n]*",
    Num: Str = "[0-9]+",
}
grammar TrailSep: TrailLex <-> Doc {
    Doc {
        "[" xs:{Item ","?}* "]" <-> Doc::Star(xs);
        "(" xs:{Item ","?}+ ")" <-> Doc::Plus(xs);
        "plain" "[" xs:{Item ","}* "]" <-> Doc::Plain(xs);
    }
    Item {
        Num(n) <-> Item::N(n);
    }
}
"#;
    let core = crate::lang::elaborate_spec(spec).expect("elaborate TrailSep DSL");
    let g = &core.grammars[0];

    let rt = g.runtime_cache.runtime(g);
    assert!(
        rt.prod_meta
            .iter()
            .any(|m| m.ebnf_list == EbnfListKind::SepTrailing(",".to_owned())),
        "`{{Item \",\"?}}*` / `{{Item \",\"?}}+` must be tagged `EbnfListKind::SepTrailing`"
    );
    assert!(
        rt.prod_meta
            .iter()
            .any(|m| m.ebnf_list == EbnfListKind::Sep(",".to_owned())),
        "`{{Item \",\"}}*` must stay `EbnfListKind::Sep`"
    );
    let policy = super::generic::cached_format_policy_for(g);
    let no_trailing_sep_of = |ctor: &str| {
        let idx = rt
            .prod_meta
            .iter()
            .position(|m| m.ctor.as_deref() == Some(ctor))
            .unwrap_or_else(|| panic!("missing prod `{ctor}`"));
        let plan = policy
            .layout_plan(idx)
            .unwrap_or_else(|| panic!("missing layout_plan for `{ctor}`"));
        assert_eq!(plan.delim_steerables.len(), 1, "{ctor}: {:?}", plan.delim_steerables);
        assert!(plan.delim_steerables[0].is_ebnf_sep, "{ctor} must resolve via `PF_EBNF_SEP`");
        plan.delim_steerables[0].no_trailing_sep
    };
    assert!(!no_trailing_sep_of("Doc::Star"));
    assert!(!no_trailing_sep_of("Doc::Plus"));
    assert!(no_trailing_sep_of("Doc::Plain"));

    let ast_of = |s: &str| {
        let r = parse_grammar_cst_resilient(g, s);
        assert!(r.diagnostics.is_empty(), "parse diagnostics for {s:?}: {:?}", r.diagnostics);
        r.ast
    };
    let check = |src: &str, want: &str| {
        let out = format_grammar_source(g, src).unwrap_or_else(|e| panic!("format {src:?}: {e}"));
        assert_eq!(out, want, "format {src:?}");
        assert_eq!(format_grammar_source(g, &out).as_deref(), Ok(want), "idempotence {src:?}");
        assert_eq!(ast_of(src), ast_of(&out), "AST drift {src:?}");
    };

    // a. Trailing-optional lists: flat without trailing sep, multiline with trailing sep.
    check("[1, 2]\n", "[1, 2]\n");
    check("[ 1 ,2 ]\n", "[1, 2]\n");
    check("[]\n", "[]\n");
    check("[1, 2,]\n", "[\n    1,\n    2,\n]\n");
    check("[\n1,\n2\n]\n", "[\n    1,\n    2,\n]\n");
    check("(1, 2)\n", "(1, 2)\n");
    check("(1,)\n", "(\n    1,\n)\n");
    check("(\n1,\n2\n)\n", "(\n    1,\n    2,\n)\n");
    check("(\n1,\n2 // tail\n)\n", "(\n    1,\n    2, // tail\n)\n");

    // b. Plain separated lists reject a trailing sep and never synthesize one.
    assert!(
        !parse_grammar_cst_resilient(g, "plain [1, 2,]\n").diagnostics.is_empty(),
        "`{{Item \",\"}}*` must reject a trailing separator"
    );
    assert!(format_grammar_source(g, "plain [1, 2,]\n").is_err());
    check("plain [1, 2]\n", "plain [1, 2]\n");
    check("plain [\n1,\n2\n]\n", "plain [\n    1,\n    2\n]\n");

    // c. `FMT-2D` / mutant coverage: trailing-sep mutants are applicable and killed.
    let applicable = super::generic::grammar_applicable_fmt_mutants(g);
    let kill_corpus = ["[\n1,\n2\n]\n", "(\n1,\n2 // tail\n)\n", "plain [\n1,\n2\n]\n"];
    for m in [M::DropSteerableTrailingSep, M::DropTrailingSepBeforeComment] {
        assert!(applicable.contains(&m), "{} must be applicable: {applicable:?}", m.id());
        let killed = kill_corpus.iter().any(|src| {
            let canon = format_grammar_source(g, src).expect("canonical format");
            match super::format_grammar_source_with_mutant(g, src, m) {
                Err(_) => true,
                Ok(out) => out != canon,
            }
        });
        assert!(killed, "{} survived the trailing-sep corpus", m.id());
    }
    let mut dir_trivia_hit = BTreeSet::new();
    for src in kill_corpus {
        let det = super::format_grammar_source_detailed(g, src).expect("detailed format");
        dir_trivia_hit.extend(det.coverage.directive_trivia_hits.iter().copied());
    }
    assert!(
        dir_trivia_hit.contains(&(FmtDirectiveKind::Steerable, FmtTriviaShape::MultiLine)),
        "EBNF separated lists must credit (Steerable, MultiLine): {dir_trivia_hit:?}"
    );
    let miss_dt: Vec<_> = super::grammar_directive_trivia_pairs(g)
        .into_iter()
        .filter(|p| !dir_trivia_hit.contains(p))
        .collect();
    assert!(miss_dt.is_empty(), "missing 2D dir x trivia cells: {miss_dt:?}");
}
