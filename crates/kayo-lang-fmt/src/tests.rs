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
    let core = kayo_lang_core::lang::elaborate_project_or_path(&spec_path)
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
        let gen_cst = kayo_lang_core::lang::cst::parse_grammar_cst_with_options(kayo_lang, &src, false);
        if !gen_cst.is_ok() {
            let diag = gen_cst
                .diagnostics
                .first()
                .map_or_else(|| "parse err".to_owned(), |d| format!("{}: {}", d.span.line, d.message));
            failures.push(format!("[PARSE] {}: {diag}", path.display()));
            continue;
        }
        checked += 1;
        match crate::generic::format_grammar_source(kayo_lang, &src) {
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
        let tid = kayo_lang_core::lang::syntax_tree::TokenId(u32::try_from(idx).unwrap_or(u32::MAX));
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
    let core = kayo_lang_core::lang::elaborate_spec(spec).expect("elaborate NonC DSL");
    let g = &core.grammars[0];
    let src = concat!(
        "-- leading dash comment\n",
        "use  foo ;\n",
        "alias  bar ; -- trailing dash\n",
        "let  x = ( a : b : );\n",
        "let  y = a  ||  b ;\n",
    );
    let out = crate::generic::format_grammar_source(g, src).expect("format NonC DSL");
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
    "||" Ident(a) Ident(b) <-> M::Or(a, b);
    format {
        tight M::Two;
    }
}
"#;
    let core_m = kayo_lang_core::lang::elaborate_spec(merge_spec).expect("elaborate MergeG");
    let gm = &core_m.grammars[0];
    let out_m = crate::generic::format_grammar_source(gm, "| | foo bar\n").expect("format MergeG");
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
    use kayo_lang_core::lang::hash::canon_surface_source;
    // Unelaboratable type-error / unknown-symbol file MUST still format and preserve canon_surface.
    let unelaboratable = "pub fn broken(x: MissingType) -> Int { unknown_fn(x) + 1 }\ntest t { broken(0) }\n";
    assert!(
        kayo_lang_core::lang::elaborate_spec(unelaboratable).is_err(),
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
    let core_o = kayo_lang_core::lang::elaborate_spec(ocaml_float_spec).expect("elaborate OLang");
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
    use kayo_lang_core::lang::syntax_tree::{NodeId, TokenId};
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

    // 2. The 3-token merge guard keeps `0` `.` `1` separated (`t.0 .1`) so context-free lexers
    //    (including Rust's `lexer.rs`) do not re-lex `0.1` as a `FloatLit`.
    let tuple_src = "fn f(t: ((Int, Int), Int)) -> Int {\n    t.0. 1\n}\n";
    let tuple_fmt = format_source(tuple_src).expect("chained tuple index must format cleanly");
    assert!(
        tuple_fmt.contains("t.0 .1\n"),
        "expected canonical `t.0 .1`, got:\n{tuple_fmt}"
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
fn fmt31_lr_state_merge_guard_closes_nested_generics_and_keeps_tuple_chains() {
    let tight = "fn f(x: List<Option<Int>>) -> Int {\n    0\n}\n";
    let spaced = "fn f(x: List<Option<Int> >) -> Int {\n    0\n}\n";
    let from_tight = format_source(tight).expect("tight `>>` formats");
    let from_spaced = format_source(spaced).expect("spaced `> >` formats");
    assert_eq!(from_tight, from_spaced, "`> >` and `>>` must canonicalize identically");
    assert!(
        from_tight.contains("List<Option<Int>>)"),
        "nested generic closers must be tight:\n{from_tight}"
    );
    assert_eq!(format_source(&from_tight).expect("idempotent"), from_tight);

    let chain = "fn f(t: ((Int, Int), Int)) -> Int {\n    t.0 .1\n}\n";
    let chain_fmt = format_source(chain).expect("tuple chain formats");
    assert_eq!(
        chain_fmt, chain,
        "`t.0 .1` stays separated so `lexer.rs` does not lex `0.1` as a FloatLit"
    );
    assert!(
        kayo_lang_core::lang::parser::parse_program(&chain_fmt).is_ok(),
        "formatted tuple chain must parse in Rust parser"
    );
}

#[test]
fn fmt31_lr_driver_never_reports_ok_without_ast() {
    use kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime;

    let eng = super::kayo_lang_engine();
    for src in [
        "",
        "// only a comment\n",
        "fn f() -> Int {\n    0\n}\n",
        "fn f( -> {",
        "}}}",
        "fn f() -> Int { 0 } trailing junk",
    ] {
        let r = parse_grammar_cst_with_runtime(&eng.runtime, src, true);
        assert!(!r.is_ok() || r.ast.is_some(), "is_ok() without an AST for {src:?}");
        assert_eq!(r.arena.full_text(), src);
    }
}

#[test]
fn fmt31_trivia_only_rebuild_matches_full_reparse() {
    use kayo_lang_core::lang::cst::{parse_grammar_cst_with_runtime, rebuild_cst_for_trivia_rewrite};

    let eng = super::kayo_lang_engine();
    let cases = [
        // pure re-indentation and spacing
        ("fn  f( x :Int )->Int{\n  x+1\n}\n", true),
        // comments move between trailing and leading slots, blank lines collapse
        ("// head\nfn f() -> Int { // tail\n\n\n    0 /* b */\n}\n\n\n// eof\n", true),
        // EOF token kept (comment-only tail) and dropped (blank-line tail)
        ("fn f() -> Int {\n    0\n}\n// eof", true),
        ("fn f() -> Int {\n    0\n}\n\n\n", true),
        // structural edit: trailing comma synthesized, never a trivia-only rewrite
        ("fn f() -> S {\n    new S {\n        a: 1,\n        b: 2\n    }\n}\n", false),
    ];
    for (src, expect_trivia_only) in cases {
        let before = parse_kayo_cst(src);
        assert!(before.is_ok(), "case must parse:\n{src}");
        let formatted = format_source(src).expect("formats");
        let fast = rebuild_cst_for_trivia_rewrite(&eng.runtime, &before, &formatted);
        assert_eq!(fast.is_some(), expect_trivia_only, "fast-path eligibility for:\n{src}");
        if let Some(fast) = fast {
            let full = parse_grammar_cst_with_runtime(&eng.runtime, &formatted, false);
            assert!(full.is_ok());
            assert_eq!(fast.arena, full.arena, "rebuilt CST must equal reparse of:\n{formatted}");
            assert_eq!(fast.arena.full_text(), formatted);
        }
    }

    // A merge that the state-aware lexer would see must be rejected, not rebuilt.
    let src = "fn f(a: Int, b: Int) -> Int {\n    a + b\n}\n";
    let before = parse_kayo_cst(src);
    let glued = src.replace("a + b", "a +b").replace("Int, b", "Int,b");
    assert!(rebuild_cst_for_trivia_rewrite(&eng.runtime, &before, &glued).is_some());
    let merged = src.replace("fn f", "fnf");
    assert!(rebuild_cst_for_trivia_rewrite(&eng.runtime, &before, &merged).is_none());
    let dropped = src.replace("a + b", "a b");
    assert!(rebuild_cst_for_trivia_rewrite(&eng.runtime, &before, &dropped).is_none());
    let unterminated = src.replace("a + b", "a + /* b");
    assert!(rebuild_cst_for_trivia_rewrite(&eng.runtime, &before, &unterminated).is_none());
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
        let dfa = kayo_lang_core::lang::grammar_lr::compile_token_dfa(pat)
            .unwrap_or_else(|e| panic!("compile_token_dfa `{label}`: {e}"));
        let fast = kayo_lang_core::lang::cst_runtime::FastDfa::from_token_dfa(&dfa);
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
    let core = kayo_lang_core::lang::elaborate_spec(semi_spec).expect("elaborate SemiLang");
    let g = &core.grammars[0];
    let rt = kayo_lang_core::lang::cst_runtime::CompiledGrammarRuntime::build(g);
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
    let purdom_cov = super::generic::coverage::purdom_production_coverage(
        &eng.runtime,
        &rep.fired_prods,
    );
    assert!(
        purdom_cov.covered.is_subset(&purdom_cov.targets)
            && purdom_cov.covered.is_subset(&rep.fired_prods),
        "Purdom covered set must be targets ∩ fired"
    );
    assert!(
        purdom_cov.meets_percent(80),
        "Purdom covered {}/{} reachable productive productions (<80%); first missing: {:?}",
        purdom_cov.covered.len(),
        purdom_cov.targets.len(),
        purdom_cov.missing.iter().take(10).collect::<Vec<_>>()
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
        &rep,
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

    let op_h =
        super::purdom::op_dfa_lr_merge_hazard_sweep(&eng.runtime, &eng.policy, &rep, &sample, true);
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

    // 5. KRuleBody::TransIf: 2 direct `{ ... }` pairs -> `[SteeredBrace, AlwaysBlock]` (`else` brace lives in `KStateElse`).
    let trans_if_plan = find_plan("KRuleBody::TransIf");
    assert_eq!(trans_if_plan.brace_plans.len(), 2);
    assert_eq!(trans_if_plan.brace_plans[0].kind, BracePlanKind::SteeredBrace);
    assert_eq!(trans_if_plan.brace_plans[1].kind, BracePlanKind::AlwaysBlock);

    // 6. KStateExpr::Match & KPat::Struct: `KStateExpr::Match` allows trailing comma while `KPat::Struct` preserves `no_trailing_sep`.
    let sm_plan = find_plan("KStateExpr::Match");
    assert!(!sm_plan.delim_steerables[0].no_trailing_sep);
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
    use kayo_lang_core::lang::cst::{EbnfListKind, parse_grammar_cst_resilient};
    use crate::generic::format_grammar_source;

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
    let core = kayo_lang_core::lang::elaborate_spec(spec).expect("elaborate TrailSep DSL");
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

#[test]
#[expect(clippy::too_many_lines, reason = "pins streaming formatter regression fixtures in one test")]
fn streaming_formatter_correctness_regressions() {
    // 1. VerbatimNode respects `// kayo-fmt: off` and `// kayo-fmt: on` toggles!
    let verb_spec = r#"
enum VProg { VProg(VStmtList) }
enum VStmtList { Nil, Cons(VStmt, VStmtList) }
enum VStmt { Raw(Str), Keep(Str) }
tokens VLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] Cmt = "//[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar VLang: VLex <-> VProg {
    VProg {
        s:VStmtList <-> VProg::VProg(s);
    }
    VStmtList {
        <-> VStmtList::Nil;
        h:VStmt t:VStmtList <-> VStmtList::Cons(h, t);
    }
    VStmt {
        "raw" Ident(x) ";" <-> VStmt::Raw(x);
        "keep" Ident(x) ";" <-> VStmt::Keep(x);
    }
    format {
        line VStmtList;
        verbatim VStmt::Raw;
    }
}
"#;
    let vcore = kayo_lang_core::lang::elaborate_spec(verb_spec).expect("elaborate VLang");
    let vg = &vcore.grammars[0];
    let v_src = "// kayo-fmt: off\nkeep   a;\n// kayo-fmt: on\nraw   b;\nkeep   c;\n";
    let v_out = super::format_grammar_source(vg, v_src).expect("VLang format");
    assert!(
        v_out.contains("keep   a;"),
        "stmt under fmt: off must stay verbatim:\n{v_out}"
    );
    assert!(
        v_out.contains("keep c;"),
        "stmt after `// kayo-fmt: on` on VerbatimNode must resume formatting:\n{v_out}"
    );
    let v_src2 = "// kayo-fmt: off\nraw   a;\nkeep   b;\n";
    let v_out2 = super::format_grammar_source(vg, v_src2).expect("VLang off on verbatim");
    assert!(
        v_out2.contains("keep   b;"),
        "fmt: off attached to VerbatimNode must persist into following stmt:\n{v_out2}"
    );

    // 2. ErrorNode `// kayo-fmt: off`/`on` does NOT leak across healthy siblings in resilient fmt!
    let err_src = "fn   a() -> Int {\n    1\n}\n\nfn   b() -> Int {\n    let x = ???;\n    // kayo-fmt: off\n    let y = ???;\n    // kayo-fmt: on\n    let   z = 1 + 2;\n    z\n}\n";
    let res = super::format_source_resilient(err_src);
    assert!(res.had_errors);
    assert!(
        res.formatted.contains("fn a() -> Int {"),
        "healthy decl before error must format:\n{}",
        res.formatted
    );
    assert!(
        res.formatted.contains("let z = 1 + 2;"),
        "healthy sibling after ErrorNode with `// kayo-fmt: on` must resume formatting:\n{}",
        res.formatted
    );
    // Also check ErrorNode containing `// kayo-fmt: off` with NO `on`: subsequent sibling MUST stay verbatim!
    let err_off_src = "fn   a() -> Int {\n    1\n}\n\nfn   b() -> Int {\n    // kayo-fmt: off\n    let y = ???;\n    let   z = 1 + 2;\n    z\n}\n";
    let res_off = super::format_source_resilient(err_off_src);
    assert!(res_off.had_errors);
    assert!(
        res_off.formatted.contains("fn a() -> Int {"),
        "decl before fmt: off error must format:\n{}",
        res_off.formatted
    );
    assert!(
        res_off.formatted.contains("let   z = 1 + 2;"),
        "sibling after ErrorNode with `// kayo-fmt: off` must stay verbatim:\n{}",
        res_off.formatted
    );

    // 3. CRLF inside multi-line string literal & multi-line block comment under `kayo-fmt: off`
    //    is preserved verbatim while trivia `\r\n` normalizes to `\n`!
    let crlf_off = "// kayo-fmt: off\r\nfn   f() -> Str {\r\n    /* line1\r\nline2 */\r\n    \"hello\r\nworld\"\r\n}\r\n// kayo-fmt: on\r\nfn   g() -> Int {\r\n    1\r\n}\r\n";
    let crlf_out = format_source(crlf_off).expect("CRLF under fmt: off");
    assert!(
        crlf_out.contains("\"hello\r\nworld\""),
        "CRLF inside string literal under fmt: off must NOT be corrupted:\n{crlf_out:?}"
    );
    assert!(
        crlf_out.contains("/* line1\r\nline2 */"),
        "CRLF inside block comment under fmt: off must NOT be corrupted:\n{crlf_out:?}"
    );
    assert!(
        crlf_out.contains("fn g() -> Int {\n    1\n}\n"),
        "CRLF trivia after fmt: on must normalize cleanly:\n{crlf_out:?}"
    );

    // 4. `FmtOp::SynthSep` with non-comma separator (`"|"`, `"and"`) runs `decide_space`!
    let word_sep_spec = r#"
enum WProg { WProg(WList) }
enum WList { Nil, One(Str), Cons(Str, WList) }
tokens WLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar WordSepLang: WLex <-> WProg {
    WProg {
        xs:WList <-> WProg::WProg(xs);
    }
    WList {
        <-> WList::Nil;
        Ident(x) <-> WList::One(x);
        Ident(x) "and" rest:WList <-> WList::Cons(x, rest);
    }
    format {
        steerable WList;
    }
}
"#;
    let wcore = kayo_lang_core::lang::elaborate_spec(word_sep_spec).expect("elaborate WordSepLang");
    let wg = &wcore.grammars[0];
    let w_out = super::format_grammar_source(wg, "alpha and\nbeta\n").expect("WordSepLang format");
    assert!(
        w_out.contains("beta and\n"),
        "SynthSep word separator must insert space before `and` instead of gluing `betaand`:\n{w_out:?}"
    );

    // 5. 2-brace production (one block brace + one steerable brace) is idempotent!
    let two_brace_spec = r#"
enum TB { TB(AList, BList) }
enum AList { Nil, One(Str), Cons(Str, AList) }
enum BList { Nil, Cons(Str, BList) }
tokens TBLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar TwoBraceLang: TBLex <-> TB {
    TB {
        "{" a:AList "}" "{" b:BList "}" <-> TB::TB(a, b);
    }
    AList {
        <-> AList::Nil;
        Ident(x) <-> AList::One(x);
        Ident(x) "," r:AList <-> AList::Cons(x, r);
    }
    BList {
        <-> BList::Nil;
        Ident(x) ";" r:BList <-> BList::Cons(x, r);
    }
    format {
        steerable AList;
        line BList;
    }
}
"#;
    let tbcore = kayo_lang_core::lang::elaborate_spec(two_brace_spec).expect("elaborate TwoBraceLang");
    let tbg = &tbcore.grammars[0];
    let tb_out = super::format_grammar_source(tbg, "{ alpha,\nbeta } { x; y; }\n")
        .expect("TwoBraceLang format");
    assert!(
        tb_out.contains("alpha,\n    beta,\n}"),
        "first steerable brace pair in 2-brace prod must format cleanly & idempotently:\n{tb_out}"
    );

    // 6. Exact CFG `can_accept_trailing_sep`: `Args -> ε | ArgsNE`, `ArgsNE -> x | x "," ArgsNE`
    //    MUST NOT synthesize an illegal trailing comma!
    let no_trail_spec = r#"
enum Call { Call(Args) }
enum Args { Empty, NonEmpty(ArgsNE) }
enum ArgsNE { One(Str), Cons(Str, ArgsNE) }
tokens SALex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar StrictArgsLang: SALex <-> Call {
    Call {
        "(" a:Args ")" <-> Call::Call(a);
    }
    Args {
        <-> Args::Empty;
        ne:ArgsNE <-> Args::NonEmpty(ne);
    }
    ArgsNE {
        Ident(x) <-> ArgsNE::One(x);
        Ident(x) "," r:ArgsNE <-> ArgsNE::Cons(x, r);
    }
    format {
        steerable Args;
        steerable ArgsNE;
    }
}
"#;
    let ntcore = kayo_lang_core::lang::elaborate_spec(no_trail_spec).expect("elaborate StrictArgsLang");
    let ntg = &ntcore.grammars[0];
    let nt_out = super::format_grammar_source(ntg, "(alpha,\nbeta)\n")
        .expect("StrictArgsLang must not synthesize illegal trailing comma");
    assert!(
        !nt_out.contains("beta,"),
        "must not synthesize trailing comma for Args -> ε | ArgsNE:\n{nt_out}"
    );

    // 7. `collect_top_level_items` on separator-delimited top-level list: LintOnly == EmitSink
    //    AND `format_grammar_range` preserves `|`!
    let pipe_spec = r#"
enum PProg { PProg(RowSeq) }
enum RowSeq { One(Str), Cons(Str, RowSeq) }
tokens PLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar TopPipeLang: PLex <-> PProg {
    PProg {
        xs:RowSeq <-> PProg::PProg(xs);
    }
    RowSeq {
        Ident(x) <-> RowSeq::One(x);
        Ident(x) "|" rest:RowSeq <-> RowSeq::Cons(x, rest);
    }
    format {
        steerable RowSeq;
    }
}
"#;
    let pcore = kayo_lang_core::lang::elaborate_spec(pipe_spec).expect("elaborate TopPipeLang");
    let pg = &pcore.grammars[0];
    let crammed_pipe = "aaaaaaaaaaaaaaaaaaaaaaaaaaaa | bbbbbbbbbbbbbbbbbbbbbbbbbbbb | cccccccccccccccccccccccccccc | dddddddddddddddddddddddddddd | eeeeeeeeeeeeeeeeeeeeeeeeeeee";
    let p_rt = pg.runtime_cache.runtime(pg);
    let p_pol = super::generic::cached_format_policy_for(pg);
    let p_cst = kayo_lang_core::lang::cst::parse_grammar_cst_with_runtime(&p_rt, crammed_pipe, false);
    let (_, _, p_full) =
        super::generic::format_grammar_cst_once(&p_rt, &p_cst, &p_pol, crammed_pipe, None, false);
    let p_fast = super::generic::lint_arena_smashed_lines(&p_rt, &p_cst, &p_pol, crammed_pipe);
    assert_eq!(p_fast.len(), 1, "LintOnlySink must detect top-level sep list");
    assert_eq!(p_fast, p_full, "LintOnlySink == EmitSink on top-level sep list");
    let p_dirty = "a   |   b   |   c";
    if let Some((_, _, rep)) = super::format_grammar_range(pg, p_dirty, 0, p_dirty.len()).expect("range") {
        assert!(rep.contains('|'), "format_range must preserve `|`: {rep:?}");
    }

    // 8. Scoped `in ChainCtor { tight_around "."; }` works on multiline chains + left-recursive `line`!
    let chain_left_spec = r#"
enum CLProg { CLProg(Stmts) }
enum Stmts { Nil, Snoc(Stmts, CLExpr) }
enum CLExpr { Id(Str), Dot(CLExpr, Str) }
tokens CLLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar ChainLeftLang: CLLex <-> CLProg {
    CLProg {
        xs:Stmts <-> CLProg::CLProg(xs);
    }
    Stmts {
        <-> Stmts::Nil;
        r:Stmts e:CLExpr <-> Stmts::Snoc(r, e);
    }
    CLExpr {
        Ident(x) <-> CLExpr::Id(x);
        a:CLExpr "." Ident(b) <-> CLExpr::Dot(a, b);
    }
    format {
        line Stmts;
        chain CLExpr::Dot;
        in CLExpr::Dot {
            tight_around ".";
        }
    }
}
"#;
    let clcore = kayo_lang_core::lang::elaborate_spec(chain_left_spec).expect("elaborate ChainLeftLang");
    let clg = &clcore.grammars[0];
    let cl_out = super::format_grammar_source(clg, "foo\n. bar\nbaz\n").expect("ChainLeftLang");
    assert!(
        cl_out.contains(".bar"),
        "scoped `in CLExpr::Dot {{ tight_around \".\"; }}` must apply on multiline chain:\n{cl_out}"
    );
    assert!(
        cl_out.contains(".bar\nbaz\n"),
        "left-recursive `line Stmts` must emit newline between Stmts and CLExpr:\n{cl_out}"
    );
}

#[test]
fn formatter_verbatim_interior_fmt_off_and_recursive_list_trailing_sep() {
    let src = include_str!(
        "../../../semantics/kayo-lang/corpus/grammar-tiers/tier-a-unparse-and-fmt-edges.kayo"
    );
    let core = kayo_lang_core::lang::elaborate_spec(src).expect("elaborate tier-a-unparse-and-fmt-edges");
    let dsl = core
        .grammars
        .iter()
        .find(|g| g.name == "FmtEdgeDsl")
        .expect("FmtEdgeDsl");

    // 1. VerbatimNode containing interior `// kayo-fmt: off` followed by `tail` must NOT glue
    //    `b` and `tail` into `btail`, AND must clear `pending_trailing` to `ARENA_NO_TOKEN` (not
    //    `0`, which would re-emit TokenId(0)'s trailing comment in the middle of the file!).
    let verb_in = "raw // hdr\na\n// kayo-fmt: off\nb\ntail\n";
    let verb_out =
        super::format_grammar_source(dsl, verb_in).expect("verbatim interior fmt-off formats");
    assert!(
        !verb_out.contains("btail"),
        "interior kayo-fmt: off in VerbatimNode must preserve newline before following token:\n{verb_out:?}"
    );
    assert!(
        verb_out.contains("b\ntail"),
        "expected separated `b\\ntail`, got:\n{verb_out:?}"
    );
    assert_eq!(
        verb_out.matches("// hdr").count(),
        1,
        "TokenId(0) trailing comment must appear exactly once (pending_trailing = ARENA_NO_TOKEN):\n{verb_out:?}"
    );
    assert_eq!(
        super::format_grammar_source(dsl, &verb_out).expect("idempotent"),
        verb_out
    );

    // 2. Recursive `StmtList := Stmt | StmtList ";" Stmt` where `Stmt := "pass" ";"` must NOT
    //    mistakenly conclude `StmtList` accepts a trailing `;`!
    let list_in = "x;\ny\n";
    let list_out =
        super::format_grammar_source(dsl, list_in).expect("StmtList multiline must format cleanly");
    assert_eq!(
        list_out, "x;\ny\n",
        "recursive StmtList must NOT synthesize illegal trailing `;`: got {list_out:?}"
    );

    // 3. Trailing block comment `/* kayo-fmt: off */` preserves its trailing newline, blank line,
    //    and same-line trailing whitespace without swallowing newlines or crashing idempotence!
    let tb1 = "fn f() -> Int {\n    let x = 1; /* kayo-fmt: off */\n    x\n}\n";
    let tb1_out = super::format_source(tb1).expect("trailing block fmt-off formats cleanly");
    assert_eq!(tb1_out, tb1, "trailing block fmt-off must preserve newline");
    let tb2 = "fn f() -> Int {\n    let x = 1; /* kayo-fmt: off */\n\n    x\n}\n";
    let tb2_out = super::format_source(tb2).expect("trailing block fmt-off + blank line idempotent");
    assert_eq!(tb2_out, tb2);
    let tb3 = "fn f() -> Int {\n    1 /* kayo-fmt: off */ +   2 /* kayo-fmt: on */\n}\n";
    let tb3_out = super::format_source(tb3).expect("same-line block fmt-off formats cleanly");
    assert_eq!(tb3_out, tb3);

    // 4. Undelimited steerable list (`PipeDoc`) stays single-line when terminated by `\n`,
    //    AND `in RowDoc { tight_around "|"; }` applies identically at <= 140 AND > 140 chars!
    let pipe_spec = include_str!(
        "../../../semantics/kayo-lang/corpus/fmt/trailing-block-fmt-off-and-scopes.out.kayo"
    );
    let pipe_core = kayo_lang_core::lang::elaborate_spec(pipe_spec).expect("elaborate PipeDoc");
    let pipe_g = pipe_core
        .grammars
        .iter()
        .find(|g| g.name == "PipeDoc")
        .expect("PipeDoc");
    let short_pipe = super::format_grammar_source(pipe_g, "a: 1 | b: 2\n").expect("short PipeDoc");
    assert_eq!(
        short_pipe, "a: 1|b: 2\n",
        "undelimited steerable list must stay single-line and honor `in RowDoc {{ tight_around \"|\"; }}`"
    );
    let long_items: Vec<String> = (0..18)
        .map(|i| format!("row{}: {i}", char::from(b'a' + u8::try_from(i).unwrap_or(0))))
        .collect();
    let long_in = format!("{}\n", long_items.join(" | "));
    let long_out = super::format_grammar_source(pipe_g, &long_in).expect("long PipeDoc");
    assert!(
        long_out.contains("rowa: 0|rowb: 1"),
        "long >140-char steerable list must STILL honor `in RowDoc {{ tight_around \"|\"; }}`, got:\n{long_out:?}"
    );
}

#[test]
#[expect(clippy::too_many_lines, reason = "pins all Wave A trivia-cursor, LeftBoundary, range, and exclude regressions")]
fn trivia_cursor_left_boundary_range_and_exclude_regressions() {
    // 1. Misindented comment strictly inside `kayo-fmt: off .. on` before `// kayo-fmt: on`
    //    AND comment-only `off .. on` blocks must preserve exact interior bytes and pass 6th oracle.
    let comment_before_on = "fn f() -> Int {\n    // kayo-fmt: off\n    let   a = 1;\n      //   keep   6-space   indent\n    // kayo-fmt: on\n    a\n}\n";
    let out1 = super::format_source(comment_before_on).expect("comment before on must pass oracle");
    assert_eq!(out1, comment_before_on);

    let comment_only = "// kayo-fmt: off\n  // col1    col2\n\n  // col3    col4\n// kayo-fmt: on\nfn f() -> Int {\n    1\n}\n";
    let out2 = super::format_source(comment_only).expect("comment-only off..on must pass oracle");
    assert_eq!(out2, comment_only);

    // 2. 2+ blank lines (and whitespace-only blank lines) before `// kayo-fmt: off` inside `{`,
    //    inside steerable `[...]`, and at EOF must be strictly idempotent in one pass!
    let blanks_cases = [
        "fn f() -> List<Int> {\n    [\n        1,\n\n\n        // kayo-fmt: off\n        2   +   3,\n        // kayo-fmt: on\n    ]\n}\n",
        "fn f() -> Int {\n\n   \n    // kayo-fmt: off\n    1   +   2\n    // kayo-fmt: on\n}\n",
        "fn f() -> Int {\n    1\n}\n\n   \n\n// kayo-fmt: off\n  // note\n",
    ];
    for src in blanks_cases {
        let p1 = super::format_source(src).unwrap_or_else(|e| panic!("failed on {src:?}: {e}"));
        let p2 = super::format_source(&p1).unwrap_or_else(|e| panic!("not idempotent on {p1:?}: {e}"));
        assert_eq!(p1, p2);
    }

    // 3. Inline `/* kayo-fmt: on */+2` inserts canonical space after `on`, and trailing space
    //    after `/* kayo-fmt: on */ ` does NOT leak before `\n`.
    let inline_on = "fn f(d: Int) -> Int {\n    let e = d /* kayo-fmt: off */ +   1 /* kayo-fmt: on */+2;\n    e\n}\n";
    let out_inline = super::format_source(inline_on).expect("inline on+2 formats cleanly");
    assert!(
        out_inline.contains("/* kayo-fmt: on */ + 2;"),
        "expected space after inline `/* kayo-fmt: on */`: {out_inline:?}"
    );
    let trail_ws_after_on = "fn f() -> Int {\n    // kayo-fmt: off\n    let   b = 2; /* kayo-fmt: on */ \n    let   c = 3;\n    b + c\n}\n";
    let out_trail = super::format_source(trail_ws_after_on).expect("trailing ws after on");
    assert!(
        !out_trail.contains("/* kayo-fmt: on */ \n"),
        "must not leak trailing space before newline after `/* kayo-fmt: on */`: {out_trail:?}"
    );
    assert!(out_trail.contains("let c = 3;"));

    // 4. Empty CPCT+ `Insert` ghost nodes must NOT glue tokens or abort resilient formatting of
    //    healthy sibling declarations!
    let broken_with_healthy_sibling = "fn   healthy()  ->  Int  {  1  +  2  }\n\nfn broken() -> Int { let x 1; x }\n";
    let res1 = super::format_source_resilient(broken_with_healthy_sibling);
    assert!(
        res1.formatted.contains("fn healthy() -> Int {\n    1 + 2\n}"),
        "healthy sibling must still format cleanly alongside missing-`=` ghost node:\n{}",
        res1.formatted
    );
    assert!(
        !res1.formatted.contains("let x1;"),
        "ghost Insert node must never glue `x` and `1`: {}",
        res1.formatted
    );
    let missing_arrow = "fn   foo() Int { 1 }\n";
    let res2 = super::format_source_resilient(missing_arrow);
    assert!(
        !res2.formatted.contains(")Int"),
        "ghost Insert node must never glue `)` and `Int`: {}",
        res2.formatted
    );

    // 5. `format_grammar_range(0..len)` must preserve `line`-list separation on non-C DSLs!
    let line_dsl_spec = r#"
enum LineStmt { Val(Str, Int) }
enum LineList { One(LineStmt), More(LineStmt, LineList) }
enum LineMod { Prog(LineList) }
tokens LineLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
    Num: Int = "[0-9]+",
}
grammar LineDsl : LineLex <-> LineMod {
    LineMod { stmts:LineList <-> LineMod::Prog(stmts); }
    LineList {
        s:LineStmt <-> LineList::One(s);
        s:LineStmt rest:LineList <-> LineList::More(s, rest);
    }
    LineStmt { "val" Ident(n) "=" Num(v) ";" <-> LineStmt::Val(n, v); }
    format { line LineMod::Prog.stmts; }
}
"#;
    let line_core = kayo_lang_core::lang::elaborate_spec(line_dsl_spec).expect("elaborate LineDsl");
    let line_g = line_core
        .grammars
        .iter()
        .find(|g| g.name == "LineDsl")
        .expect("LineDsl");
    let line_canon = "val x = 1;\nval y = 2;\n";
    assert_eq!(
        super::format_grammar_source(line_g, line_canon).expect("format LineDsl"),
        line_canon
    );
    assert_eq!(
        super::format_grammar_range(line_g, line_canon, 0, line_canon.len())
            .expect("range LineDsl"),
        None,
        "format_grammar_range(0..len) must agree with full-file `line`-list formatting"
    );

    // 6. `SourceCorpusExclusionCache` resolves symlinks and ignores empty nested `FLOW.toml`.
    #[cfg(unix)]
    {
        let tmp = std::env::temp_dir().join(format!(
            "kayo-fmt-excl-symlink-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp);
        let corpus_dir = tmp.join("spec/corpus/nested");
        let outside_dir = tmp.join("outside");
        std::fs::create_dir_all(&corpus_dir).expect("mkdir corpus");
        std::fs::create_dir_all(&outside_dir).expect("mkdir outside");
        std::fs::write(
            tmp.join("spec/hillclimb.toml"),
            "[spec]\ndriver = \"source\"\n[[case]]\nid = \"c1\"\nfile = \"corpus/nested/case.kayo\"\n",
        )
        .expect("write hillclimb.toml");
        // Empty nested hillclimb.toml must NOT shadow ancestor hillclimb.toml!
        std::fs::write(corpus_dir.join("hillclimb.toml"), "[spec]\n")
            .expect("write nested hillclimb.toml");
        let target = corpus_dir.join("case.kayo");
        std::fs::write(&target, "test t { 1 }\n").expect("write target");
        let link = outside_dir.join("link.kayo");
        std::os::unix::fs::symlink(&target, &link).expect("symlink");

        let mut cache = super::SourceCorpusExclusionCache::new();
        assert!(
            cache.is_excluded(&target),
            "nested empty hillclimb.toml must not shadow ancestor source-driver hillclimb.toml"
        );
        assert!(
            cache.is_excluded(&link),
            "symlink outside corpus pointing into excluded source corpus must be excluded"
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }
}

#[test]
fn corpus_globs_exclude_exactly_the_files_they_own() {
    let tmp = std::env::temp_dir().join(format!("kayo-fmt-excl-glob-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(tmp.join("c")).expect("mkdir");
    for name in ["owned.kayo", "draft.kayo"] {
        std::fs::write(tmp.join("c").join(name), "test t { 1 }\n").expect("write");
    }
    let excluded = |corpus: &str| {
        let manifest = format!("[spec]\ndriver = \"source\"\n[[corpus]]\nname = \"c\"\n{corpus}\n");
        std::fs::write(tmp.join("hillclimb.toml"), manifest).expect("write manifest");
        let mut cache = super::SourceCorpusExclusionCache::new();
        ["owned.kayo", "draft.kayo"].map(|name| cache.is_excluded(&tmp.join("c").join(name)))
    };
    let glob = "glob = \"c/*.kayo\"";
    assert_eq!(excluded(glob), [true, true]);
    assert_eq!(excluded(&format!("{glob}\nexclude = [\"c/draft.kayo\"]")), [true, false]);
    // A corpus that cannot be expanded still protects its whole directory.
    assert_eq!(excluded(&format!("{glob}\nexclude = [\"../x\"]")), [true, true]);
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn verbatim_toggle_cartesian_and_inline_list_regressions() {
    // 1. All 3 `// kayo-fmt: on` transition sites MUST preserve the trailing newline after
    //    `// kayo-fmt: on` so the following token is never commented out!
    let toggle_cases = [
        // Trailing `// kayo-fmt: on` after a token inside parens (`emit_verbatim_trailing_trivia`).
        "fn f() -> Int {\n    // kayo-fmt: off\n    (1 // kayo-fmt: on\n)\n}\n",
        // Same-trailing `/* kayo-fmt: off */ // kayo-fmt: on` (`flush_pending_trailing`).
        "fn f() -> Int {\n    (1 /* kayo-fmt: off */ // kayo-fmt: on\n)\n}\n",
        // Leading `/* kayo-fmt: off */ // kayo-fmt: on` (`emit_leading_trivia` `!at_line_start`).
        "/* kayo-fmt: off */ // kayo-fmt: on\nfn f() -> Int {\n    1\n}\n",
        // Mid-node `off -> on` tail inside `emit_verbatim_node` (must update `LeftBoundary` and
        // preserve canonical spacing before following tokens).
        "fn f(a: Int, b: Int) -> Int {\n    // kayo-fmt: off\n    (a /* kayo-fmt: on */ + b) + 1\n}\n",
        "fn f(a: Int, b: Int) -> Int {\n    /* kayo-fmt: off */ a + /* kayo-fmt: on */ b + 1\n}\n",
        // Leading `/* kayo-fmt: off */ /* kayo-fmt: on */` followed immediately by `// comment`
        // (must not inflate a blank line on pass 2).
        "/* kayo-fmt: off */ /* kayo-fmt: on */// header\nfn f() -> Int {\n    1\n}\n",
        // Synthesized trailing `,` immediately after `// kayo-fmt: on\n` (`FmtOp::SynthSep` at line start).
        "enum Cmd {\n    Add( // kayo-fmt: off\n U64 // kayo-fmt: on\n),\n    Mul(U64),\n}\n",
    ];
    for src in toggle_cases {
        let p1 = super::format_source(src)
            .unwrap_or_else(|e| panic!("verbatim toggle case failed oracle on {src:?}: {e}"));
        assert!(
            !p1.contains("// kayo-fmt: on)") && !p1.contains("// kayo-fmt: onfn"),
            "newline dropped after `// kayo-fmt: on` in {p1:?}"
        );
        let p2 = super::format_source(&p1)
            .unwrap_or_else(|e| panic!("not idempotent on {p1:?}: {e}"));
        assert_eq!(p1, p2, "verbatim toggle case not idempotent");
    }

    // 2. Unadorned inline recursive list (declaring neither `line` nor `blank_line`) must join
    //    items with `' '` in BOTH `format_grammar_source` and `format_grammar_range(0..len)`.
    let inline_dsl_spec = r#"
enum WordList { One(Str), More(Str, WordList) }
enum InlineMod { Prog(WordList) }
tokens InlineLex {
    #[skip] Ws = "[ \t\r\n]+",
    Ident: Str = "[a-z]+",
}
grammar InlineDsl : InlineLex <-> InlineMod {
    InlineMod { words:WordList <-> InlineMod::Prog(words); }
    WordList {
        w:Ident <-> WordList::One(w);
        w:Ident rest:WordList <-> WordList::More(w, rest);
    }
}
"#;
    let inline_core = kayo_lang_core::lang::elaborate_spec(inline_dsl_spec).expect("elaborate InlineDsl");
    let inline_g = inline_core
        .grammars
        .iter()
        .find(|g| g.name == "InlineDsl")
        .expect("InlineDsl");
    let inline_canon = "alpha beta gamma\n";
    assert_eq!(
        super::format_grammar_source(inline_g, inline_canon).expect("format InlineDsl"),
        inline_canon
    );
    assert_eq!(
        super::format_grammar_range(inline_g, inline_canon, 0, inline_canon.len())
            .expect("range InlineDsl"),
        None,
        "format_grammar_range(0..len) must NOT inject blank lines into an unadorned inline list"
    );
}

#[test]
fn fmt32_hardening_and_cow_perf_regressions() {
    // F1: Multi-line leading block comments MUST stay on separate lines (never smashed onto one line).
    let f1_src = "fn f() -> Int {\n    /* a */\n    /* b */\n    1\n}\n";
    let f1_out = super::format_source(f1_src).expect("F1 multi-line block comments");
    assert_eq!(f1_out, f1_src, "F1: multi-line block comments must not smash");

    // F2: Inline `/* kayo-fmt: off */ /* kayo-fmt: on */` preserves spacing and newline before
    //     subsequent active comment.
    let f2_src = "fn f(a: Int, b: Int) -> Int {\n    /* kayo-fmt: off */ /* kayo-fmt: on */\n    // active comment\n    a + b\n}\n";
    let f2_out = super::format_source(f2_src).expect("F2 inline on + newline + comment");
    assert_eq!(f2_out, f2_src, "F2: inline off..on followed by newline + comment drifted");

    // F4: Whitespace-prefixed comment DFA (`" #[^\n]*"`) must NOT be swallowed by `has_ws_skip`.
    let ws_comment_spec = r#"
enum Doc { Pair(Str, Str) }
tokens WsCommentLex {
    #[skip] Ws = "[ \t\r\n]+",
    #[skip] SpHashComment = " #[^\n]*",
    Ident: Str = "[a-z]+",
}
grammar WsCommentG : WsCommentLex <-> Doc {
    Doc {
        a:Ident b:Ident <-> Doc::Pair(a, b);
    }
}
"#;
    let ws_core = kayo_lang_core::lang::elaborate_spec(ws_comment_spec).expect("elaborate WsCommentG");
    let ws_g = ws_core
        .grammars
        .iter()
        .find(|g| g.name == "WsCommentG")
        .expect("WsCommentG");
    let ws_src = "foo # keep this comment\nbar\n";
    let ws_out = super::format_grammar_source(ws_g, ws_src).expect("F4 format WsCommentG");
    assert!(
        ws_out.contains("# keep this comment"),
        "F4: whitespace-prefixed comment was dropped: {ws_out:?}"
    );

    // F5: Bare `\r` line endings inside pure-whitespace gaps normalize cleanly to `\n`.
    let f5_src = "fn f() -> Int {\r    1\r}\r";
    let f5_out = super::format_source(f5_src).expect("F5 bare CR");
    assert!(!f5_out.contains('\r'), "F5: bare CR remained in {f5_out:?}");
    assert_eq!(f5_out, "fn f() -> Int {\n    1\n}\n");

    // F7: No spurious blank line injected inside `// kayo-fmt: off .. // kayo-fmt: on`, AND
    //     tightened verbatim oracle rejects interior blank-line drift!
    let f7_src = "struct S {\n    a: U8,\n}\n\n// kayo-fmt: off\nfn  raw( x : U8 ) -> U8 {  x  }\n// kayo-fmt: on\n\nfn ok(x: U8) -> U8 {\n    x\n}\n";
    let f7_out = super::format_source(f7_src).expect("F7 verbatim off..on");
    assert_eq!(
        f7_out, f7_src,
        "F7: formatter must not inject blank line before `// kayo-fmt: on`"
    );

    // Copy-on-write `VerifyThenEmitSink`: clean file returns `Cow::Borrowed` (zero output alloc!).
    let eng = super::kayo_tables::kayo_lang_engine();
    let parsed = super::parse_kayo_cst(f7_src);
    let (cow, _, _) =
        super::generic::format_grammar_cst_cow(&eng.runtime, &parsed, &eng.policy, f7_src, None, false);
    assert!(
        matches!(cow, std::borrow::Cow::Borrowed(_)),
        "clean canonical input must return Cow::Borrowed without allocating output String"
    );
}

#[test]
fn tv2_generic_effect_multi_iface_and_pure_rule_fmt_roundtrip() {
    let messy = r#"
pub effect   Formatter < Ast >  {
    fn parse(s:Str)->Option<Ast>;
    fn fmt(s:Str)->Str;
}
effect Bounded < T , const N : Nat >= 1 > {
    fn check(x:T)->Bool;
}
machine   ToyIde :  IdeCore ,  IdeHoverProvider  {
    rule   diag =  toy_diag ;
    rule  fmt ( s : Str ) -> Str =  toy_fmt ( s , 1 ) ;
    rule  ping ( x : Int ) = ( ) ;
}
machine   ToyGeneric < T > : IdeCore , Formatter < T > [ HookX ] emits Ev {
    rule diag = toy_diag;
}
"#;
    let formatted = super::format_source(messy).expect("format TV2 syntax");
    let formatted_again = super::format_source(&formatted).expect("reformat TV2 syntax");
    assert_eq!(
        formatted, formatted_again,
        "TV2 formatting must be idempotent:\n--- first ---\n{formatted}\n--- second ---\n{formatted_again}"
    );
    let expected = "\
pub effect Formatter<Ast> {
    fn parse(s: Str) -> Option<Ast>;
    fn fmt(s: Str) -> Str;
}

effect Bounded<T, const N: Nat >= 1> {
    fn check(x: T) -> Bool;
}

machine ToyIde : IdeCore, IdeHoverProvider {
    rule diag = toy_diag;

    rule fmt(s: Str) -> Str = toy_fmt(s, 1);

    rule ping(x: Int) = ();
}

machine ToyGeneric<T> : IdeCore, Formatter<T> [HookX] emits Ev {
    rule diag = toy_diag;
}
";
    assert_eq!(
        formatted, expected,
        "unexpected canonical TV2 formatting:\n{formatted}"
    );
    let parsed_orig = kayo_lang_core::lang::parser::parse_program(messy).expect("Rust parser accepts messy TV2");
    let parsed_fmt = kayo_lang_core::lang::parser::parse_program(&formatted).expect("Rust parser accepts formatted TV2");
    assert_eq!(parsed_orig.items.len(), parsed_fmt.items.len());

    // Trailing comma on multi-interface machine header also round-trips idempotently.
    let trailing = "machine Trailing : EffA, EffB, {\n    rule op = target_fn;\n}\n";
    let trailing_fmt = super::format_source(trailing).expect("format trailing comma ifaces");
    let trailing_fmt2 =
        super::format_source(&trailing_fmt).expect("reformat trailing comma ifaces");
    assert_eq!(trailing_fmt, trailing_fmt2, "trailing comma ifaces must be idempotent");
    let _ = kayo_lang_core::lang::parser::parse_program(&trailing_fmt).expect("Rust parser accepts formatted trailing ifaces");
}

#[test]
fn arena_roslyn_trivia_ownership_keeps_trailing_comments_pinned_and_lossless() {
    use kayo_lang_core::lang::syntax_tree::TokenId;
    let src = "// header\nfn f() -> Int {\n    let x = 1; // keep on x\n\n    // before y\n    let y = 2;\n    x + y\n}\n// eof\n";
    let cst = parse_kayo_cst(src);
    assert!(cst.is_ok());
    assert_eq!(cst.arena.full_text(), src);

    let semi_id = cst
        .arena
        .tokens
        .iter()
        .enumerate()
        .find_map(|(i, t)| {
            let tid = TokenId(u32::try_from(i).expect("token index fits u32"));
            (t.text_len > 0
                && cst.arena.token_text(tid) == ";"
                && cst
                    .arena
                    .token_trailing(tid)
                    .iter()
                    .any(|tr| tr.text(src) == "// keep on x"))
            .then_some(tid)
        })
        .expect("`;` owns trailing `// keep on x`");
    let next_let = TokenId(semi_id.0 + 1);
    assert_eq!(cst.arena.token_text(next_let), "let");
    assert!(
        cst.arena
            .token_leading(next_let)
            .iter()
            .any(|tr| tr.text(src) == "// before y"),
        "`let` owns leading `// before y`"
    );
    let eof = TokenId(u32::try_from(cst.arena.tokens.len() - 1).expect("eof index fits u32"));
    assert!(
        cst.arena
            .token_leading(eof)
            .iter()
            .any(|tr| tr.text(src) == "// eof"),
        "EOF owns `// eof`"
    );
}

#[test]
fn arena_preserves_forty_thousand_comments_in_one_gap() {
    use kayo_lang_core::lang::syntax_tree::TokenId;
    const N: usize = 40_000;
    let mut src = String::from("fn f() -> Int {\n    0\n");
    for i in 0..N {
        src.push_str("    // c");
        src.push_str(&i.to_string());
        src.push('\n');
    }
    src.push_str("}\n");
    let cst = parse_kayo_cst(&src);
    assert!(cst.is_ok(), "{:?}", cst.diagnostics.first());
    assert_eq!(cst.arena.full_text(), src);

    let close = cst
        .arena
        .tokens
        .iter()
        .enumerate()
        .rev()
        .find_map(|(i, t)| {
            let tid = TokenId(u32::try_from(i).expect("token index fits u32"));
            (t.text_len > 0 && cst.arena.token_text(tid) == "}").then_some(tid)
        })
        .expect("closing `}`");
    let leading = cst.arena.token_leading(close);
    assert!(leading.len() > usize::from(u16::MAX), "gap must exceed the old u16 item cap");
    let comments: Vec<&str> = leading
        .iter()
        .filter(|tr| tr.is_comment())
        .map(|tr| tr.text(&src))
        .collect();
    assert_eq!(comments.len(), N);
    assert_eq!(comments.first().copied(), Some("// c0"));
    assert_eq!(comments.last().copied(), Some("// c39999"));
    assert_eq!(cst.arena.comment_texts().len(), N);
    assert!(cst.arena.token(close).has_leading_comment());
}

#[test]
fn v2_headers_and_generics_format_canonically() {
    let v2 = "pub   refinement Lift<S1:StepAbi,S2:StepAbi,R:S1=>S2>:System<S1>=>System<S2>{map=R;allow_undef={div_zero};}using g@\"1.0.0\" except {a,b};\n\
              machine M<const N:Nat>:Abi<N + 1>[Bus]{}\n";
    let want = "pub refinement Lift<S1: StepAbi, S2: StepAbi, R: S1 => S2> : System<S1> => System<S2> {\n    map = R;\n    allow_undef = { div_zero };\n} using g@\"1.0.0\" except { a, b };\n\nmachine M<const N: Nat> : Abi<N + 1> [Bus] {}\n";
    assert_eq!(format_source(v2).expect("formats"), want);

    let generics = "struct Boxed<T,> {}\n\n\
                    abi A<T, const N: Nat >= 1,> {}\n\n\
                    machine M<T,> {}\n\n\
                    fn g() -> Int {\n    f::<U8, 3,>()\n}\n";
    let messy = generics.replace(", ", ",").replace(" {}", "{}");
    assert_eq!(format_source(&messy).expect("formats"), generics);
    assert_eq!(format_source(generics).expect("reformats"), generics);

    let crash = "refinement R:A=>B{map=m;crash={persist=disk.power_loss;faults=disk . crash_faults;barrier=disk.sync_all;reboot=Scan;};}";
    let crash_want = "refinement R : A => B {\n    map = m;\n    crash = {\n        persist = disk.power_loss;\n        faults = disk.crash_faults;\n        barrier = disk.sync_all;\n        reboot = Scan;\n    };\n}\n";
    assert_eq!(format_source(crash).expect("formats"), crash_want);
}

#[test]
fn generic_grammar_formatting_preserves_comments_angles_and_brace_free_layouts() {
    use kayo_lang_core::lang::elaborate_spec;
    let ml_spec = r#"
enum MlMod { Mod(List<MlDecl>) }
enum MlDecl { Val(Str, MlExpr) }
enum MlExpr {
    Var(Str),
    Int(Int),
    Add(MlExpr, MlExpr),
    Let(Str, MlExpr, MlExpr),
    If(MlExpr, MlExpr, MlExpr),
}
tokens MlLex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
    Ident: Str = "[a-zA-Z_][a-zA-Z0-9_]*",
}
grammar MiniML: MlLex <-> MlMod {
    MlMod { decls:MlDecl* <-> MlMod::Mod(decls); }
    MlDecl { "val" Ident(n) "=" body:MlExpr ";" <-> MlDecl::Val(n, body); }
    MlExpr {
        Num(n) <-> MlExpr::Int(n);
        Ident(x) <-> MlExpr::Var(x);
        a "+" b <-> MlExpr::Add(a, b);
        "let" Ident(x) "=" val:MlExpr "in" body:MlExpr <-> MlExpr::Let(x, val, body);
        "if" c:MlExpr "then" then_br:MlExpr "else" else_br:MlExpr <-> MlExpr::If(c, then_br, else_br);
        precedence { left MlExpr::Add; right MlExpr::Let, MlExpr::If; }
    }
    format {
        blank_line MlMod::Mod.decls;
        indent MlExpr::Let.body, MlExpr::If.then_br, MlExpr::If.else_br;
        tight_before ";";
    }
}
"#;
    let core = elaborate_spec(ml_spec).expect("elaborate MiniML");
    let g = &core.grammars[0];
    let messy = "val  f  =  let  x  =  1  in  if  x  then  x  +  1  else  2 ;  val  g  =  3 ;\n";
    let out = crate::generic::format_grammar_source(g, messy).expect("format MiniML");
    assert!(out.contains("let x = 1 in\n    if x then\n        x + 1\n    else\n        2"), "{out}");
    assert!(out.contains(";\n\nval g = 3;\n"), "{out}");
    assert!(!crate::generic::reachable_terminal_pairs(g).is_empty());

    let fmt32_spec = r#"
enum Ty { Name(Str), App(Str, Ty), Shr(Str, Str) }
tokens Lex { #[skip] Ws = "[ \t\r\n]+", Ident: Str = "[A-Za-z]+", }
grammar G: Lex <-> Ty {
    Ident(n) <-> Ty::Name(n);
    Ident(n) "<" t ">" <-> Ty::App(n, t);
    Ident(a) ">>" Ident(b) <-> Ty::Shr(a, b);
}
"#;
    let g32 = &elaborate_spec(fmt32_spec).expect("fmt32").grammars[0];
    let out32 = crate::generic::format_grammar_source(g32, "A<B<C> >\n").expect("format");
    assert!(out32.contains("> >"), "closing angles must stay split: {out32:?}");
}
