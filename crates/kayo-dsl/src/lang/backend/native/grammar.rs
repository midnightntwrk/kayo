#![forbid(unsafe_code)]
//! Self-contained `#![no_std]` Pratt parser and token highlighter codegen for `CoreGrammar`
//! in `NativeLayer` (`A3`).

use crate::lang::backend::native::types::{TypeCtx, rust_ident};
use crate::lang::core_ir::{Assoc, GrammarItem, GrammarRepeat, GrammarRhs, TypeExpr};
use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule};
use crate::lang::grammar_lr::{CfgAction, CfgSym, LrAction, build_lalr1_table};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Emit `<Grammar>_parse`, `<Grammar>_parse_str`, `<Grammar>_lex`, and `<Grammar>_highlight`
/// (plus internal `__kayo_fn_` wrappers) for `g`.
pub fn emit_grammar_native(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    let ast = &g.ast_ty;
    emit_token_matcher_helpers(out, g);
    emit_lex_fn(out, g);
    emit_highlight_fn(out, g);
    if g.is_multi_nonterm() {
        emit_multi_nonterm_lr_parser(out, g, ctx);
    } else {
        emit_parse_fn(out, g, ctx);
    }
    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_parse_str(src: String) -> Result<Option<{ast}>, &'static str> {{\n    let toks = __kayo_fn_{gname}_lex(src)?;\n    __kayo_fn_{gname}_parse(toks)\n}}\n"
    );
    emit_cst_and_unparse_fns(out, g, ctx);

    // Public ergonomic wrappers matching `kayo-lang` naming
    let _ = writeln!(
        out,
        "pub fn {}_lex(src: String) -> Vec<String> {{ __kayo_fn_{gname}_lex(src).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_parse(toks: Vec<String>) -> Option<{ast}> {{ __kayo_fn_{gname}_parse(toks).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_parse_str(src: String) -> Option<{ast}> {{ __kayo_fn_{gname}_parse_str(src).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_parse_cst(src: String) -> Option<Cst<{ast}>> {{ __kayo_fn_{gname}_parse_cst(src).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_unparse_cst(cst: Cst<{ast}>) -> String {{ __kayo_fn_{gname}_unparse_cst(cst).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_unparse(ast: {ast}) -> String {{ __kayo_fn_{gname}_unparse(ast).expect(\"kayo refusal\") }}",
        rust_ident(gname)
    );
    let _ = writeln!(
        out,
        "pub fn {}_highlight(toks: Vec<String>) -> Vec<(String, String)> {{ __kayo_fn_{gname}_highlight(toks).expect(\"kayo refusal\") }}\n",
        rust_ident(gname)
    );
}

#[expect(
    clippy::too_many_lines,
    reason = "self-contained generated maximal-munch lexer source"
)]
fn emit_lex_fn(out: &mut String, g: &CoreGrammar) {
    let gname = &g.name;
    let mut sym_lits: Vec<String> = Vec::new();
    let mut seen = BTreeSet::new();
    for nt in &g.nonterms {
        for r in &nt.rules {
            for it in &r.items {
                match it {
                    GrammarItem::Lit(lit) => {
                        if !lit.is_empty()
                            && !lit.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            && seen.insert(lit.clone())
                        {
                            sym_lits.push(lit.clone());
                        }
                    }
                    GrammarItem::TypedNonTerm {
                        repeat: GrammarRepeat::Sep0(sep) | GrammarRepeat::Sep1(sep),
                        ..
                    } if !sep.is_empty() && seen.insert(sep.clone()) => {
                        sym_lits.push(sep.clone());
                    }
                    _ => {}
                }
            }
        }
    }
    sym_lits.sort_by(|a, b| b.len().cmp(&a.len()).then_with(|| a.cmp(b)));
    let lits_arr: Vec<String> = sym_lits.iter().map(|s| format!("{s:?}")).collect();
    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_lex(src: String) -> Result<Vec<String>, &'static str> {{"
    );
    let _ = writeln!(
        out,
        "    const SYM_LITS: &[&str] = &[{}];",
        lits_arr.join(", ")
    );
    out.push_str(
        r#"    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut out = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() { i += 1; continue; }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' { i += 1; }
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            i += 2;
            while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') { i += 1; }
            i = (i + 2).min(bytes.len());
            continue;
        }
        if b == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() { i += 2; continue; }
                if bytes[i] == b'"' { i += 1; break; }
                i += 1;
            }
            out.push(String::from(&src[start..i]));
            continue;
        }
        if b == b'0' && i + 1 < bytes.len() && (bytes[i + 1] == b'x' || bytes[i + 1] == b'X') {
            let start = i;
            i += 2;
            while i < bytes.len() && (bytes[i].is_ascii_hexdigit() || bytes[i] == b'_') { i += 1; }
            out.push(String::from(&src[start..i]));
            continue;
        }
        if b.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'_') { i += 1; }
            out.push(String::from(&src[start..i]));
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') { i += 1; }
            if let Some(&lit) = SYM_LITS.iter().find(|&&lit| src[start..].starts_with(lit)) {
                i = i.max(start + lit.len());
            }
            out.push(String::from(&src[start..i]));
            continue;
        }
        let rest = &src[i..];
        if let Some(&m) = SYM_LITS.iter().find(|&&lit| rest.starts_with(lit)) {
            out.push(String::from(m));
            i += m.len();
            continue;
        }
        if let Some(ch) = rest.chars().next() {
            let mut s = String::new();
            s.push(ch);
            out.push(s);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    Ok(out)
}
"#,
    );
}

fn emit_token_matcher_helpers(out: &mut String, g: &CoreGrammar) {
    let gname = &g.name;
    let _ = writeln!(
        out,
        "fn __kayo_tok_match_{gname}(pat: &str, s: &str) -> bool {{"
    );
    out.push_str(
        r#"    if s.is_empty() { return false; }
    if pat.starts_with("//") { return s.starts_with("//"); }
    if pat.starts_with('"') { return s.len() >= 2 && s.starts_with('"') && s.ends_with('"'); }
    if pat.starts_with("0x") {
        return s.starts_with("0x") && s.len() > 2 && s[2..].bytes().all(|b| b.is_ascii_hexdigit() || b == b'_');
    }
    if pat.starts_with("[0-9]") {
        return s.bytes().next().is_some_and(|b| b.is_ascii_digit())
            && s.bytes().all(|b| b.is_ascii_digit() || b == b'_');
    }
    if pat.contains("a-zA-Z") {
        let mut bs = s.bytes();
        let Some(first) = bs.next() else { return false; };
        return (first.is_ascii_alphabetic() || first == b'_')
            && bs.all(|b| b.is_ascii_alphanumeric() || b == b'_');
    }
    s == pat
}
"#,
    );
}

fn emit_highlight_fn(out: &mut String, g: &CoreGrammar) {
    let gname = &g.name;
    let mut kw_lits = BTreeSet::new();
    let mut op_lits = BTreeSet::new();
    let mut punct_lits = BTreeSet::new();
    for r in &g.rules {
        for it in &r.items {
            if let GrammarItem::Lit(lit) = it {
                if matches!(lit.as_str(), "(" | ")" | "{" | "}" | "[" | "]" | "," | ";") {
                    punct_lits.insert(lit.clone());
                } else if lit.bytes().next().is_some_and(|b| b.is_ascii_alphabetic()) {
                    kw_lits.insert(lit.clone());
                } else {
                    op_lits.insert(lit.clone());
                }
            }
        }
    }

    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_highlight(toks: Vec<String>) -> Result<Vec<(String, String)>, &'static str> {{"
    );
    out.push_str("    let mut out = Vec::with_capacity(toks.len());\n");
    out.push_str("    for t in toks {\n");
    out.push_str("        let cls = ");
    if !punct_lits.is_empty() {
        let ps: Vec<String> = punct_lits.iter().map(|s| format!("{s:?}")).collect();
        let _ = write!(
            out,
            "if matches!(t.as_str(), {}) {{ \"punctuation\" }} else ",
            ps.join(" | ")
        );
    }
    if !kw_lits.is_empty() {
        let ks: Vec<String> = kw_lits.iter().map(|s| format!("{s:?}")).collect();
        let _ = write!(
            out,
            "if matches!(t.as_str(), {}) {{ \"keyword\" }} else ",
            ks.join(" | ")
        );
    }
    if !op_lits.is_empty() {
        let os: Vec<String> = op_lits.iter().map(|s| format!("{s:?}")).collect();
        let _ = write!(
            out,
            "if matches!(t.as_str(), {}) {{ \"operator\" }} else ",
            os.join(" | ")
        );
    }
    for tok in &g.tokens {
        if tok.is_skip {
            continue;
        }
        let scope = if tok.scope.is_empty() {
            "token"
        } else {
            tok.scope.as_str()
        };
        let _ = write!(
            out,
            "if __kayo_tok_match_{gname}({:?}, &t) {{ {:?} }} else ",
            tok.pattern, scope
        );
    }
    out.push_str("{ \"unknown\" };\n");
    out.push_str("        out.push((t, String::from(cls)));\n");
    out.push_str("    }\n    Ok(out)\n}\n\n");
}

fn emit_parse_fn(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    let ast = &g.ast_ty;
    let max_lvl = g
        .rules
        .iter()
        .map(|r| u32::try_from(r.level).unwrap_or(1))
        .max()
        .unwrap_or(1)
        + 2;

    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_parse(toks: Vec<String>) -> Result<Option<{ast}>, &'static str> {{"
    );
    let _ = writeln!(
        out,
        "    let mut pos = 0usize;\n    let Some(v) = __kayo_parse_bp_{gname}(&toks, &mut pos, 0) else {{ return Ok(None); }};"
    );
    out.push_str("    if pos == toks.len() { Ok(Some(v)) } else { Ok(None) }\n}\n\n");

    emit_parse_bp(out, g, ctx, max_lvl);
    emit_parse_prefix(out, g, ctx, max_lvl);
}

fn emit_parse_bp(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx, max_lvl: u32) {
    let gname = &g.name;
    let ast = &g.ast_ty;
    let _ = writeln!(
        out,
        "fn __kayo_parse_bp_{gname}(toks: &[String], pos: &mut usize, min_bp: u32) -> Option<{ast}> {{"
    );
    let _ = writeln!(
        out,
        "    let mut lhs = __kayo_parse_prefix_{gname}(toks, pos)?;"
    );
    out.push_str("    loop {\n        let Some(tok) = toks.get(*pos) else { break; };\n");
    let infix_rules: Vec<&CoreGrammarRule> = g
        .rules
        .iter()
        .filter(|r| {
            matches!(
                r.items.as_slice(),
                [
                    GrammarItem::NonTerm(_),
                    GrammarItem::Lit(_),
                    GrammarItem::NonTerm(_)
                ]
            )
        })
        .collect();
    if infix_rules.is_empty() {
        out.push_str("        let _ = (tok, min_bp);\n        break;\n");
    } else {
        out.push_str("        match tok.as_str() {\n");
        let mut seen_ops = BTreeSet::new();
        for r in &infix_rules {
            if let [
                GrammarItem::NonTerm(_),
                GrammarItem::Lit(op),
                GrammarItem::NonTerm(_),
            ] = r.items.as_slice()
            {
                if !seen_ops.insert(op.clone()) {
                    continue;
                }
                let lvl = u32::try_from(r.level).unwrap_or(1);
                let l_bp = max_lvl.saturating_sub(lvl).saturating_mul(2);
                let r_bp = match r.assoc {
                    Assoc::Left | Assoc::NonAssoc => l_bp + 1,
                    Assoc::Right => l_bp,
                };
                let _ = writeln!(out, "            {op:?} => {{");
                let _ = writeln!(out, "                if {l_bp} < min_bp {{ break; }}");
                out.push_str("                *pos += 1;\n");
                let _ = writeln!(
                    out,
                    "                let rhs = __kayo_parse_bp_{gname}(toks, pos, {r_bp})?;"
                );
                let ctor = emit_grammar_ctor(&r.rhs, &["lhs", "rhs"], ctx);
                let _ = writeln!(out, "                lhs = {ctor};");
                out.push_str("            }\n");
            }
        }
        out.push_str("            _ => break,\n        }\n");
    }
    out.push_str("    }\n    Some(lhs)\n}\n\n");
}

fn emit_parse_prefix(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx, max_lvl: u32) {
    let gname = &g.name;
    let ast = &g.ast_ty;
    let mut reserved = BTreeSet::new();
    for r in &g.rules {
        for it in &r.items {
            if let GrammarItem::Lit(l) = it {
                reserved.insert(l.clone());
            }
        }
    }
    let res_pats: Vec<String> = reserved.iter().map(|s| format!("{s:?}")).collect();

    let _ = writeln!(
        out,
        "fn __kayo_parse_prefix_{gname}(toks: &[String], pos: &mut usize) -> Option<{ast}> {{"
    );
    out.push_str("    let tok = toks.get(*pos)?;\n");

    emit_prefix_brackets_and_unary(out, g, ctx, max_lvl);
    emit_prefix_statements(out, g, ctx);
    emit_prefix_atoms(out, g, ctx, &res_pats);

    out.push_str("    None\n}\n\n");
}

fn emit_prefix_brackets_and_unary(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx, max_lvl: u32) {
    let gname = &g.name;
    for r in &g.rules {
        if let [
            GrammarItem::Lit(open),
            GrammarItem::NonTerm(_),
            GrammarItem::Lit(close),
        ] = r.items.as_slice()
            && matches!(r.rhs, GrammarRhs::BracketVar(_))
        {
            let _ = writeln!(out, "    if tok == {open:?} {{");
            out.push_str("        let saved = *pos;\n        *pos += 1;\n");
            let _ = writeln!(
                out,
                "        if let Some(inner) = __kayo_parse_bp_{gname}(toks, pos, 0) {{"
            );
            let _ = writeln!(
                out,
                "            if toks.get(*pos).is_some_and(|t| t == {close:?}) {{ *pos += 1; return Some(inner); }}"
            );
            out.push_str("        }\n        *pos = saved;\n    }\n");
        }
    }
    for r in &g.rules {
        if let [GrammarItem::Lit(op), GrammarItem::NonTerm(_)] = r.items.as_slice() {
            let lvl = u32::try_from(r.level).unwrap_or(1);
            let bp = max_lvl.saturating_sub(lvl).saturating_mul(2) + 1;
            let _ = writeln!(out, "    if tok == {op:?} {{");
            out.push_str("        let saved = *pos;\n        *pos += 1;\n");
            let _ = writeln!(
                out,
                "        if let Some(inner) = __kayo_parse_bp_{gname}(toks, pos, {bp}) {{"
            );
            let ctor = emit_grammar_ctor(&r.rhs, &["inner"], ctx);
            let _ = writeln!(out, "            return Some({ctor});");
            out.push_str("        }\n        *pos = saved;\n    }\n");
        }
    }
}

fn emit_prefix_statements(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    for r in &g.rules {
        if r.items.len() >= 3
            && let Some(GrammarItem::Lit(lead)) = r.items.first()
            && !matches!(r.rhs, GrammarRhs::BracketVar(_))
        {
            let _ = writeln!(out, "    if tok == {lead:?} {{");
            out.push_str("        let saved = *pos;\n        *pos += 1;\n");
            let mut arg_vars = Vec::new();
            let mut ok_cond = String::from("true");
            for (idx, item) in r.items[1..].iter().enumerate() {
                match item {
                    GrammarItem::Lit(lit) => {
                        let _ = writeln!(
                            out,
                            "        let __m{idx} = toks.get(*pos).is_some_and(|t| t == {lit:?}); if __m{idx} {{ *pos += 1; }}"
                        );
                        let _ = write!(ok_cond, " && __m{idx}");
                    }
                    GrammarItem::NonTerm(_) => {
                        let v = format!("__nt{idx}");
                        let _ = writeln!(
                            out,
                            "        let {v} = if {ok_cond} {{ __kayo_parse_bp_{gname}(toks, pos, 0) }} else {{ None }};"
                        );
                        let _ = write!(ok_cond, " && {v}.is_some()");
                        arg_vars.push(v);
                    }
                    GrammarItem::TokCap { .. }
                    | GrammarItem::TypedNonTerm { .. }
                    | GrammarItem::TokVariant { .. }
                    | GrammarItem::ByteRead { .. } => {}
                }
            }
            let _ = writeln!(out, "        if {ok_cond} {{");
            let mut unwrapped = Vec::new();
            for v in &arg_vars {
                let u = format!("{v}_u");
                let _ = writeln!(
                    out,
                    "            let Some({u}) = {v} else {{ unreachable!() }};"
                );
                unwrapped.push(u);
            }
            let arg_refs: Vec<&str> = unwrapped.iter().map(String::as_str).collect();
            let ctor = emit_grammar_ctor(&r.rhs, &arg_refs, ctx);
            let _ = writeln!(out, "            return Some({ctor});");
            out.push_str("        }\n        *pos = saved;\n    }\n");
        }
    }
}

fn emit_prefix_atoms(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx, res_pats: &[String]) {
    let gname = &g.name;
    for r in &g.rules {
        if let [GrammarItem::TokCap { tok_name, .. }] = r.items.as_slice()
            && let Some(spec) = g.tokens.iter().find(|t| t.name == *tok_name)
        {
            let res_guard = if res_pats.is_empty() {
                String::new()
            } else {
                format!(" && !matches!(tok.as_str(), {})", res_pats.join(" | "))
            };
            let _ = writeln!(
                out,
                "    if __kayo_tok_match_{gname}({:?}, tok){res_guard} {{",
                spec.pattern
            );
            out.push_str("        *pos += 1;\n");
            let is_int = matches!(
                spec.ty,
                TypeExpr::Int
                    | TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::I64
                    | TypeExpr::U256
            );
            if is_int {
                out.push_str("        let val = __kayo_parse_int_tok(tok)?;\n");
            } else {
                out.push_str("        let val = tok.clone();\n");
            }
            let ctor = emit_grammar_ctor(&r.rhs, &["val"], ctx);
            let _ = writeln!(out, "        return Some({ctor});");
            out.push_str("    }\n");
        }
    }
    for r in &g.rules {
        if let [GrammarItem::Lit(lit)] = r.items.as_slice() {
            let ctor = emit_grammar_ctor(&r.rhs, &[], ctx);
            let _ = writeln!(
                out,
                "    if tok == {lit:?} {{ *pos += 1; return Some({ctor}); }}"
            );
        }
    }
}

fn emit_grammar_ctor(rhs: &GrammarRhs, arg_names: &[&str], ctx: &TypeCtx) -> String {
    match rhs {
        GrammarRhs::BracketVar(_) => arg_names
            .first()
            .copied()
            .unwrap_or("Default::default()")
            .to_owned(),
        GrammarRhs::UnitCtor { enum_name, variant } => format!("{enum_name}::{variant}"),
        GrammarRhs::Ctor {
            enum_name, variant, ..
        } => {
            let expected_tys = ctx.enum_tuples.get(&(enum_name.clone(), variant.clone()));
            let formatted: Vec<String> = arg_names
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    if let Some(ts) = expected_tys
                        && let Some(t) = ts.get(i)
                        && ctx.is_boxed_field(enum_name, t)
                    {
                        return format!("Box::new({a})");
                    }
                    (*a).to_owned()
                })
                .collect();
            format!("{enum_name}::{variant}({})", formatted.join(", "))
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "self-contained table-driven LALR(1) Rust codegen for multi-nonterminal grammars"
)]
fn emit_multi_nonterm_lr_parser(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    let ast = &g.ast_ty;
    let table = build_lalr1_table(g);
    let val_enum = format!("__KayoLrVal_{gname}");

    // 1. Emit tagged stack value enum (keyed by unique AST type name so nonterminals sharing an
    //    AST type pass values through seamlessly!)
    let unique_ast_tys: BTreeSet<&str> = g.nonterms.iter().map(|nt| nt.ast_ty.as_str()).collect();
    let _ = writeln!(out, "#[derive(Clone, Debug)]");
    let _ = writeln!(out, "enum {val_enum} {{");
    out.push_str("    Unit,\n");
    out.push_str("    Str(String),\n");
    out.push_str("    Int(KayoInt),\n    Wide(KayoU256),\n");
    out.push_str("    Opt(Option<Box<Self>>),\n");
    out.push_str("    List(Vec<Self>),\n");
    for ty in &unique_ast_tys {
        if matches!(*ty, "Str" | "Int") {
            continue;
        }
        let _ = writeln!(out, "    Ast_{ty}({}),", grammar_ast_rust_type(ty));
    }
    out.push_str("}\n\n");

    // 2. Emit action lookup: (state, tid) -> i32 (0=err, >0 = Shift(n-1), <0 = Reduce(-n-1), i32::MAX = Accept)
    let _ = writeln!(
        out,
        "fn __kayo_lr_act_{gname}(state: usize, tid: usize) -> i32 {{"
    );
    out.push_str("    match (state, tid) {\n");
    for (sid, row) in table.actions.iter().enumerate() {
        for (&tid, &act) in row {
            let code = match act {
                LrAction::Shift(t) => format!("{}", t + 1),
                LrAction::Reduce(p) => format!("-{}", p + 1),
                LrAction::Accept => "i32::MAX".to_owned(),
                LrAction::NonAssocError => "0".to_owned(),
            };
            let _ = writeln!(out, "        ({sid}, {tid}) => {code},");
        }
    }
    out.push_str("        _ => 0,\n    }\n}\n\n");

    // 3. Emit goto lookup: (state, nt_idx) -> usize
    let _ = writeln!(
        out,
        "fn __kayo_lr_goto_{gname}(state: usize, nt: usize) -> Option<usize> {{"
    );
    out.push_str("    match (state, nt) {\n");
    for (sid, row) in table.gotos.iter().enumerate() {
        for (&nt, &target) in row {
            let _ = writeln!(out, "        ({sid}, {nt}) => Some({target}),");
        }
    }
    out.push_str("        _ => None,\n    }\n}\n\n");

    // 4. Emit contextual token classifier
    let _ = writeln!(
        out,
        "fn __kayo_lr_classify_{gname}(state: usize, tok: &str) -> Option<(usize, {val_enum})> {{"
    );
    out.push_str("    let lit_tid: Option<usize> = match tok {\n");
    for (lit, &tid) in &table.cfg.lit_to_term {
        let _ = writeln!(out, "        {lit:?} => Some({tid}),");
    }
    out.push_str("        _ => None,\n    };\n");
    let _ = writeln!(
        out,
        "    if let Some(tid) = lit_tid {{ if __kayo_lr_act_{gname}(state, tid) != 0 {{ return Some((tid, {val_enum}::Str(String::from(tok)))); }} }}"
    );
    for spec in &g.tokens {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        let is_int = matches!(
            spec.ty,
            TypeExpr::Int
                | TypeExpr::U8
                | TypeExpr::U16
                | TypeExpr::U32
                | TypeExpr::U64
                | TypeExpr::I64
        );
        let _ = writeln!(
            out,
            "    if __kayo_lr_act_{gname}(state, {tid}) != 0 && __kayo_tok_match_{gname}({:?}, tok) {{",
            spec.pattern
        );
        if spec.ty == TypeExpr::U256 {
            let _ = writeln!(
                out,
                r#"        if let Some(n) = KayoU256::from_dec_str(&tok.replace('_', "")) {{ return Some(({tid}, {val_enum}::Wide(n))); }}"#
            );
        } else if is_int {
            let _ = writeln!(
                out,
                "        if let Some(n) = __kayo_parse_int_tok(tok) {{ return Some(({tid}, {val_enum}::Int(n))); }}"
            );
        } else {
            let _ = writeln!(
                out,
                "        return Some(({tid}, {val_enum}::Str(String::from(tok))));"
            );
        }
        out.push_str("    }\n");
    }
    out.push_str("    None\n}\n\n");

    // 5. Emit main shift-reduce parse loop with context-aware compound token splitting
    let _ = writeln!(
        out,
        "fn __kayo_fn_{gname}_parse(mut toks: Vec<String>) -> Result<Option<{ast}>, &'static str> {{"
    );
    out.push_str("    let mut states: Vec<usize> = vec![0];\n");
    let _ = writeln!(out, "    let mut vals: Vec<{val_enum}> = Vec::new();");
    out.push_str("    let mut pos = 0usize;\n");
    out.push_str("    loop {\n");
    out.push_str("        let Some(&st) = states.last() else { return Ok(None); };\n");
    let _ = writeln!(
        out,
        "        let (tid, tok_val) = if pos < toks.len() {{\n            if let Some(pair) = __kayo_lr_classify_{gname}(st, &toks[pos]) {{\n                pair\n            }} else {{\n                let cur = toks[pos].clone();\n                let mut hit = None;\n                for split_at in (1..cur.len()).rev() {{\n                    if !cur.is_char_boundary(split_at) {{ continue; }}\n                    let prefix = &cur[..split_at];\n                    if let Some(pair) = __kayo_lr_classify_{gname}(st, prefix) {{\n                        let rest = String::from(&cur[split_at..]);\n                        toks[pos] = String::from(prefix);\n                        toks.insert(pos + 1, rest);\n                        hit = Some(pair);\n                        break;\n                    }}\n                }}\n                let Some(pair) = hit else {{ return Ok(None); }};\n                pair\n            }}\n        }} else {{ (0usize, {val_enum}::Unit) }};"
    );
    let _ = writeln!(out, "        let act = __kayo_lr_act_{gname}(st, tid);");
    out.push_str("        if act == 0 { return Ok(None); }\n");
    out.push_str("        if act == i32::MAX {\n");
    let _ = writeln!(
        out,
        "            return Ok(match vals.pop() {{ Some({val_enum}::{}(v)) => Some(v), _ => None }});",
        lr_ast_variant(ast)
    );
    out.push_str("        }\n");
    out.push_str("        if act > 0 {\n");
    out.push_str("            states.push((act - 1) as usize);\n");
    out.push_str("            vals.push(tok_val);\n");
    out.push_str("            pos += 1;\n");
    out.push_str("            continue;\n");
    out.push_str("        }\n");
    out.push_str("        let prod_idx = (-act - 1) as usize;\n");
    out.push_str("        let (lhs_nt, pop_n, reduced) = match prod_idx {\n");

    for (pidx, prod) in table.cfg.prods.iter().enumerate().skip(1) {
        let lhs = prod.lhs;
        let lhs_ast_ty = table.cfg.nonterms[lhs].ast_ty.as_str();
        let pop_n = prod.rhs.len();
        let _ = writeln!(out, "            {pidx} => {{");
        if pop_n > 0 {
            let _ = writeln!(
                out,
                "                if states.len() <= {pop_n} || vals.len() < {pop_n} {{ return Ok(None); }}"
            );
            let _ = writeln!(out, "                let __start = vals.len() - {pop_n};");
            let _ = writeln!(
                out,
                "                let mut __ch: Vec<{val_enum}> = vals.drain(__start..).collect();"
            );
            let _ = writeln!(
                out,
                "                states.truncate(states.len() - {pop_n});"
            );
        } else {
            let _ = writeln!(
                out,
                "                let mut __ch: Vec<{val_enum}> = Vec::new();"
            );
        }
        match &prod.action {
            CfgAction::Accept => {
                let _ = writeln!(out, "                ({lhs}, {pop_n}, {val_enum}::Unit)");
            }
            CfgAction::OptNone => {
                let _ = writeln!(
                    out,
                    "                ({lhs}, {pop_n}, {val_enum}::Opt(None))"
                );
            }
            CfgAction::OptSome => {
                let _ = writeln!(
                    out,
                    "                let __v = __ch.pop().unwrap_or({val_enum}::Unit); ({lhs}, {pop_n}, {val_enum}::Opt(Some(Box::new(__v))))"
                );
            }
            CfgAction::ListEmpty => {
                let _ = writeln!(
                    out,
                    "                ({lhs}, {pop_n}, {val_enum}::List(Vec::new()))"
                );
            }
            CfgAction::ListSingle => {
                let _ = writeln!(
                    out,
                    "                let __v = __ch.pop().unwrap_or({val_enum}::Unit); ({lhs}, {pop_n}, {val_enum}::List(vec![__v]))"
                );
            }
            CfgAction::ListPush => {
                let _ = writeln!(
                    out,
                    "                let __elem = __ch.pop().unwrap_or({val_enum}::Unit); let mut __xs = match __ch.pop() {{ Some({val_enum}::List(v)) => v, _ => return Ok(None) }}; __xs.push(__elem); ({lhs}, {pop_n}, {val_enum}::List(__xs))"
                );
            }
            CfgAction::ListSepPush => {
                let _ = writeln!(
                    out,
                    "                let __elem = __ch.pop().unwrap_or({val_enum}::Unit); let _ = __ch.pop(); let mut __xs = match __ch.pop() {{ Some({val_enum}::List(v)) => v, _ => return Ok(None) }}; __xs.push(__elem); ({lhs}, {pop_n}, {val_enum}::List(__xs))"
                );
            }
            CfgAction::PassThrough => {
                let _ = writeln!(
                    out,
                    "                let __v = __ch.pop().unwrap_or({val_enum}::Unit); ({lhs}, {pop_n}, __v)"
                );
            }
            CfgAction::UserRule { rhs, arg_slots } => match rhs {
                GrammarRhs::BracketVar(_) => {
                    let slot = arg_slots.first().copied().unwrap_or(0);
                    let _ = writeln!(
                        out,
                        "                ({lhs}, {pop_n}, __ch[{slot}].clone())"
                    );
                }
                GrammarRhs::UnitCtor { enum_name, variant } => {
                    let _ = writeln!(
                        out,
                        "                ({lhs}, {pop_n}, {val_enum}::{}({enum_name}::{variant}))",
                        lr_ast_variant(lhs_ast_ty)
                    );
                }
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                } => {
                    let expected_tys = ctx.enum_tuples.get(&(enum_name.clone(), variant.clone()));
                    let mut arg_exprs = Vec::new();
                    for (arg_i, &slot) in arg_slots.iter().enumerate() {
                        let raw_expr = format!("__ch[{slot}].clone()");
                        let sym = prod.rhs.get(slot).copied();
                        let unpacked = if let Some(ts) = expected_tys
                            && let Some(ty) = ts.get(arg_i)
                        {
                            let inner =
                                emit_lr_unpack(&val_enum, &raw_expr, ty, sym, &table.cfg.nonterms);
                            if ctx.is_boxed_field(enum_name, ty) {
                                format!("Box::new({inner})")
                            } else {
                                inner
                            }
                        } else {
                            emit_lr_unpack_fallback(&val_enum, &raw_expr, sym, &table.cfg.nonterms)
                        };
                        arg_exprs.push(unpacked);
                    }
                    let _ = writeln!(
                        out,
                        "                ({lhs}, {pop_n}, {val_enum}::{}({enum_name}::{variant}({})))",
                        lr_ast_variant(lhs_ast_ty),
                        arg_exprs.join(", ")
                    );
                }
            },
        }
        out.push_str("            }\n");
    }
    out.push_str("            _ => return Ok(None),\n        };\n");
    out.push_str("        let _ = pop_n;\n");
    out.push_str("        let Some(&top_st) = states.last() else { return Ok(None); };\n");
    let _ = writeln!(
        out,
        "        let Some(next_st) = __kayo_lr_goto_{gname}(top_st, lhs_nt) else {{ return Ok(None); }};"
    );
    out.push_str("        states.push(next_st);\n");
    out.push_str("        vals.push(reduced);\n");
    out.push_str("    }\n}\n\n");
}

fn emit_lr_unpack(
    val_enum: &str,
    expr: &str,
    ty: &TypeExpr,
    sym: Option<CfgSym>,
    nonterms: &[crate::lang::grammar_lr::CfgNonTerm],
) -> String {
    match ty {
        TypeExpr::Str => {
            format!("match {expr} {{ {val_enum}::Str(s) => s, _ => return Ok(None) }}")
        }
        TypeExpr::U256 => {
            format!("match {expr} {{ {val_enum}::Wide(n) => n, _ => return Ok(None) }}")
        }
        TypeExpr::Int => {
            format!("match {expr} {{ {val_enum}::Int(n) => n, _ => return Ok(None) }}")
        }
        TypeExpr::U8 => {
            format!("match {expr} {{ {val_enum}::Int(n) => n.low() as u8, _ => return Ok(None) }}")
        }
        TypeExpr::U16 => {
            format!("match {expr} {{ {val_enum}::Int(n) => n.low() as u16, _ => return Ok(None) }}")
        }
        TypeExpr::U32 => {
            format!("match {expr} {{ {val_enum}::Int(n) => n.low() as u32, _ => return Ok(None) }}")
        }
        TypeExpr::U64 => {
            format!("match {expr} {{ {val_enum}::Int(n) => n.low() as u64, _ => return Ok(None) }}")
        }
        TypeExpr::I64 => {
            format!("match {expr} {{ {val_enum}::Int(n) => n.low() as i64, _ => return Ok(None) }}")
        }
        TypeExpr::Option(inner) => {
            let sub = emit_lr_unpack(val_enum, "*__o", inner, None, nonterms);
            format!(
                "match {expr} {{ {val_enum}::Opt(None) => None, {val_enum}::Opt(Some(__o)) => Some({sub}), _ => return Ok(None) }}"
            )
        }
        TypeExpr::List(inner) => {
            let sub = emit_lr_unpack(val_enum, "__el", inner, None, nonterms);
            format!(
                "{{ let __items = match {expr} {{ {val_enum}::List(v) => v, _ => return Ok(None) }}; let mut __out = Vec::with_capacity(__items.len()); for __el in __items {{ __out.push({sub}); }} __out }}"
            )
        }
        TypeExpr::Named(name, _) => {
            format!(
                "match {expr} {{ {val_enum}::{}(v) => v, _ => return Ok(None) }}",
                lr_ast_variant(name)
            )
        }
        _ => emit_lr_unpack_fallback(val_enum, expr, sym, nonterms),
    }
}

fn emit_lr_unpack_fallback(
    val_enum: &str,
    expr: &str,
    sym: Option<CfgSym>,
    nonterms: &[crate::lang::grammar_lr::CfgNonTerm],
) -> String {
    match sym {
        Some(CfgSym::NonTerm(id)) if !nonterms[id].ast_ty.is_empty() => {
            let name = &nonterms[id].ast_ty;
            format!(
                "match {expr} {{ {val_enum}::{}(v) => v, _ => return Ok(None) }}",
                lr_ast_variant(name)
            )
        }
        _ => format!("match {expr} {{ {val_enum}::Str(s) => s, _ => return Ok(None) }}"),
    }
}

fn lr_ast_variant(ty: &str) -> String {
    match ty {
        "Str" => "Str".to_owned(),
        "Int" => "Int".to_owned(),
        other => format!("Ast_{other}"),
    }
}

fn grammar_ast_rust_type(ty: &str) -> String {
    match ty {
        "Str" => "String".to_owned(),
        "Int" => "KayoInt".to_owned(),
        "Bool" => "bool".to_owned(),
        "U8" => "u8".to_owned(),
        "U16" => "u16".to_owned(),
        "U32" => "u32".to_owned(),
        "U64" => "u64".to_owned(),
        "I64" => "i64".to_owned(),
        "U256" => "KayoU256".to_owned(),
        "Bytes" => "KayoBytes".to_owned(),
        "Unit" => "()".to_owned(),
        other => other.to_owned(),
    }
}

/// Emit `__kayo_fn_<G>_parse_cst`, `__kayo_fn_<G>_unparse_cst`, and precedence-aware
/// `__kayo_fn_<G>_unparse` for `NativeLayer` parity with `CoreEval`.
#[expect(
    clippy::too_many_lines,
    reason = "generates per-nonterminal precedence-aware unparser and CST wrappers"
)]
fn emit_cst_and_unparse_fns(out: &mut String, g: &CoreGrammar, ctx: &TypeCtx) {
    let gname = &g.name;
    let ast = &g.ast_ty;
    let _ = writeln!(
        out,
        "#[allow(dead_code)]\nfn __kayo_fn_{gname}_parse_cst(src: String) -> Result<Option<Cst<{ast}>>, &'static str> {{\n    let Some(ast) = __kayo_fn_{gname}_parse_str(src.clone())? else {{ return Ok(None); }};\n    let b = src.as_bytes();\n    let mut start = 0usize;\n    while start < b.len() {{\n        if b[start].is_ascii_whitespace() {{ start += 1; continue; }}\n        if b[start] == b'/' && start + 1 < b.len() && b[start + 1] == b'/' {{ start += 2; while start < b.len() && b[start] != b'\\n' {{ start += 1; }} continue; }}\n        if b[start] == b'/' && start + 1 < b.len() && b[start + 1] == b'*' {{ start += 2; while start + 1 < b.len() && !(b[start] == b'*' && b[start + 1] == b'/') {{ start += 1; }} start = (start + 2).min(b.len()); continue; }}\n        break;\n    }}\n    let end = src.rfind(|c: char| !c.is_ascii_whitespace()).map_or(start, |i| i + src[i..].chars().next().map_or(0, char::len_utf8));\n    let (line, col) = __kayo_line_col_at(&src, start);\n    Ok(Some(Cst {{ ast, span: Span {{ start: start as u64, end: end as u64, line, col }}, text: src }}))\n}}\n"
    );
    let _ = writeln!(
        out,
        "#[allow(dead_code)]\nfn __kayo_fn_{gname}_unparse_cst(cst: Cst<{ast}>) -> Result<String, &'static str> {{ Ok(cst.text) }}\n"
    );

    // Emit one precedence-aware unparser helper per nonterminal in `g.nonterms`.
    let nt_set: BTreeSet<&str> = g.nonterms.iter().map(|nt| nt.name.as_str()).collect();
    for nt in &g.nonterms {
        let fn_name = format!("__kayo_unparse_{gname}_{}", nt.name);
        let nt_rust_ty = grammar_ast_rust_type(&nt.ast_ty);
        let delims = nt.rules.iter().find_map(|r| {
            if let GrammarRhs::BracketVar(_) = &r.rhs
                && let [
                    GrammarItem::Lit(open),
                    GrammarItem::NonTerm(_)
                    | GrammarItem::TypedNonTerm {
                        repeat: GrammarRepeat::One,
                        ..
                    },
                    GrammarItem::Lit(close),
                ] = r.items.as_slice()
            {
                Some((open.as_str(), close.as_str()))
            } else {
                None
            }
        });
        let _ = writeln!(
            out,
            "#[allow(dead_code, unused_variables, unreachable_patterns)]\nfn {fn_name}(val: &{nt_rust_ty}, parent_lvl: usize, parent_assoc: u8, is_right: bool, out: &mut Vec<String>) -> bool {{"
        );
        let mut emitted_any = false;
        let mut seen_variants = BTreeSet::new();
        // Direct constructor rules
        for r in &nt.rules {
            let (en, vn, args) = match &r.rhs {
                GrammarRhs::UnitCtor { enum_name, variant } => {
                    (enum_name.as_str(), variant.as_str(), &[][..])
                }
                GrammarRhs::Ctor {
                    enum_name,
                    variant,
                    args,
                } => (enum_name.as_str(), variant.as_str(), args.as_slice()),
                GrammarRhs::BracketVar(_) => continue,
            };
            if en != nt.ast_ty || !seen_variants.insert((en, vn)) {
                continue;
            }
            let pat = if args.is_empty() {
                format!("{en}::{vn}")
            } else {
                let binds: Vec<String> = args.iter().map(|a| format!("__a_{a}")).collect();
                format!("{en}::{vn}({})", binds.join(", "))
            };
            let _ = writeln!(out, "    if let {pat} = val {{");
            let mut trial_code = String::new();
            let wrap_cond = if r.level > 0 && delims.is_some() {
                format!(
                    "parent_lvl > 0 && ({} > parent_lvl || ({} == parent_lvl && ((parent_assoc == 0 && is_right) || (parent_assoc == 1 && !is_right) || parent_assoc == 2)))",
                    r.level, r.level
                )
            } else {
                "false".to_owned()
            };
            let _ = writeln!(trial_code, "        let __wrap = {wrap_cond};");
            if let Some((open, _)) = delims {
                let _ = writeln!(
                    trial_code,
                    "        if __wrap {{ out.push(String::from({open:?})); }}"
                );
            }
            let first_nt_pos = r
                .items
                .iter()
                .position(|it| matches!(it, GrammarItem::NonTerm(_)));
            let field_tys = ctx.enum_tuples.get(&(en.to_owned(), vn.to_owned()));
            for (idx, item) in r.items.iter().enumerate() {
                match item {
                    GrammarItem::Lit(lit) => {
                        let _ = writeln!(trial_code, "        out.push(String::from({lit:?}));");
                    }
                    GrammarItem::TokCap { tok_name, var } => {
                        let is_hex = g
                            .tokens
                            .iter()
                            .find(|t| t.name == *tok_name)
                            .is_some_and(|t| t.pattern.starts_with("0x"));
                        let arg_idx = args.iter().position(|a| a == var);
                        let is_str = arg_idx
                            .and_then(|ai| field_tys.and_then(|ft| ft.get(ai)))
                            .is_some_and(|ty| matches!(ty, TypeExpr::Str));
                        if arg_idx.and_then(|ai| field_tys.and_then(|ft| ft.get(ai)))
                            == Some(&TypeExpr::U256)
                        {
                            let _ = writeln!(
                                trial_code,
                                "        out.push(__a_{var}.to_dec_string());"
                            );
                        } else if is_str {
                            let _ = writeln!(trial_code, "        out.push(__a_{var}.clone());");
                        } else if is_hex {
                            let _ = writeln!(
                                trial_code,
                                "        out.push(alloc::format!(\"0x{{:x}}\", __a_{var}));"
                            );
                        } else {
                            let _ = writeln!(
                                trial_code,
                                "        out.push(alloc::format!(\"{{}}\", __a_{var}));"
                            );
                        }
                    }
                    GrammarItem::NonTerm(var) => {
                        let is_r = first_nt_pos.is_some_and(|fp| idx > fp);
                        let assoc_code: u8 = match r.assoc {
                            Assoc::Left => 0,
                            Assoc::Right => 1,
                            Assoc::NonAssoc => 2,
                        };
                        let arg_idx = args.iter().position(|a| a == var);
                        let boxed = arg_idx
                            .and_then(|ai| field_tys.and_then(|ft| ft.get(ai)))
                            .is_some_and(|ty| ctx.is_boxed_field(en, ty));
                        let ref_expr = if boxed {
                            format!("&**__a_{var}")
                        } else {
                            format!("__a_{var}")
                        };
                        let _ = writeln!(
                            trial_code,
                            "        if !{fn_name}({ref_expr}, {}, {assoc_code}, {is_r}, out) {{ return false; }}",
                            r.level
                        );
                    }
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat,
                        ..
                    } => {
                        let arg_idx = args.iter().position(|a| a == var);
                        let boxed = arg_idx
                            .and_then(|ai| field_tys.and_then(|ft| ft.get(ai)))
                            .is_some_and(|ty| ctx.is_boxed_field(en, ty));
                        let call_single = |elem_expr: &str| -> String {
                            if nt_set.contains(nonterm.as_str()) {
                                format!(
                                    "__kayo_unparse_{gname}_{nonterm}({elem_expr}, 0, 0, false, out)"
                                )
                            } else {
                                format!(
                                    "{{ out.push(alloc::format!(\"{{}}\", {elem_expr})); true }}"
                                )
                            }
                        };
                        match repeat {
                            GrammarRepeat::One => {
                                let re = if boxed {
                                    format!("&**__a_{var}")
                                } else {
                                    format!("__a_{var}")
                                };
                                let _ = writeln!(
                                    trial_code,
                                    "        if !{} {{ return false; }}",
                                    call_single(&re)
                                );
                            }
                            GrammarRepeat::Opt => {
                                let _ = writeln!(
                                    trial_code,
                                    "        if let Some(__opt_v) = __a_{var}.as_ref() {{ if !{} {{ return false; }} }}",
                                    call_single("__opt_v")
                                );
                            }
                            GrammarRepeat::Many0 | GrammarRepeat::Many1 => {
                                let _ = writeln!(
                                    trial_code,
                                    "        for __el in __a_{var}.iter() {{ if !{} {{ return false; }} }}",
                                    call_single("__el")
                                );
                            }
                            GrammarRepeat::Sep0(sep) | GrammarRepeat::Sep1(sep) => {
                                let _ = writeln!(
                                    trial_code,
                                    "        for (__i, __el) in __a_{var}.iter().enumerate() {{ if __i > 0 {{ out.push(String::from({sep:?})); }} if !{} {{ return false; }} }}",
                                    call_single("__el")
                                );
                            }
                        }
                    }
                    GrammarItem::TokVariant { .. } | GrammarItem::ByteRead { .. } => {
                        trial_code.push_str("        return false;\n");
                    }
                }
            }
            if let Some((_, close)) = delims {
                let _ = writeln!(
                    trial_code,
                    "        if __wrap {{ out.push(String::from({close:?})); }}"
                );
            }
            out.push_str(&trial_code);
            out.push_str("        return true;\n    }\n");
            emitted_any = true;
        }
        // Pass-through wrapper rules `x:SubNt <-> x;`
        for r in &nt.rules {
            if let GrammarRhs::BracketVar(bvar) = &r.rhs
                && let [
                    GrammarItem::TypedNonTerm {
                        var,
                        nonterm,
                        repeat: GrammarRepeat::One,
                        ..
                    },
                ] = r.items.as_slice()
                && var == bvar
                && nt_set.contains(nonterm.as_str())
                && g.nonterms
                    .iter()
                    .find(|n| n.name == *nonterm)
                    .is_some_and(|sub| sub.ast_ty == nt.ast_ty)
            {
                let _ = writeln!(
                    out,
                    "    {{ let __mark = out.len(); if __kayo_unparse_{gname}_{nonterm}(val, parent_lvl, parent_assoc, is_right, out) {{ return true; }} out.truncate(__mark); }}"
                );
                emitted_any = true;
            }
        }
        if !emitted_any {
            out.push_str("    let _ = (val, parent_lvl, parent_assoc, is_right, out);\n");
        }
        out.push_str("    false\n}\n\n");
    }

    let start_nt = g
        .nonterms
        .first()
        .map_or(gname.as_str(), |n| n.name.as_str());
    let _ = writeln!(
        out,
        "#[allow(dead_code)]\nfn __kayo_fn_{gname}_unparse(ast: {ast}) -> Result<String, &'static str> {{\n    let mut toks: Vec<String> = Vec::new();\n    if !__kayo_unparse_{gname}_{start_nt}(&ast, 0, 0, false, &mut toks) {{ return Err(\"unparse-failed\"); }}\n    Ok(toks.join(\" \"))\n}}\n"
    );
}
