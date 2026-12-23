//! Automatic grammar codec-law verification (L1–L4) across Tiers A, B, and C (`GGEN-2`).
//!
//! Extracted from `core_eval/mod.rs` for clean modularity and shared across `properties/codec.rs`
//! and unit/integration suites.

use std::collections::BTreeMap;

use crate::lang::core_ir::{CoreGrammar, CoreProgram, GrammarSourceKind, IntWidth, TypeExpr, VariantKind};

use super::{Val, function_world, grammar, grammar_ddg, initialize_constants};

/// Summary report from automatic Tier A/B/C grammar codec-law verification (`GGEN-2`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct GrammarCodecReport {
    /// Grammar tier (`"Tier A"`, `"Tier B"`, `"Tier C (Bytes)"`, `"Tier C (Str)"`).
    pub tier: &'static str,
    /// Number of positive synthetic + corpus probes verified.
    pub positive_probes: usize,
    /// Number of negative synthetic probes verified rejected.
    pub negative_probes: usize,
    /// Number of user corpus files verified.
    pub corpus_checked: usize,
    /// Concrete minimal counterexamples for any violated codec law.
    pub failures: Vec<String>,
}

/// Verifies automatic grammar codec laws (L1 AST/CST roundtrip, L2 canonical unparse idempotence +
/// optional `Bijective` malleability check, L3 `lex`/`highlight` partition & totality, L4 negative
/// rejection) across Tiers A, B, and C using cached `GGEN-1` synthesis and bounded AST-first
/// enumeration (`GGEN-2`).
#[expect(
    clippy::too_many_lines,
    reason = "dispatches Tier A, Tier B, Tier C Bytes, and Tier C Str grammar codec laws"
)]
#[must_use]
pub fn grammar_codec_laws(
    program: &CoreProgram,
    g: &CoreGrammar,
    bijective: bool,
    corpus_sources: &[(String, String)],
) -> GrammarCodecReport {
    let world = function_world(program, &BTreeMap::new());
    if let Err(err) = initialize_constants(&world) {
        return GrammarCodecReport {
            tier: "unknown",
            failures: vec![format!("const init failed: {err}")],
            ..GrammarCodecReport::default()
        };
    }

    // Tier C (Bytes): AST-first bounded ADT synthesis -> unparse_ddg_bytes -> parse_ddg_bytes!
    if matches!(g.source_kind, GrammarSourceKind::Bytes) {
        let mut rep = GrammarCodecReport {
            tier: "Tier C (Bytes)",
            ..GrammarCodecReport::default()
        };
        let asts = synth_bounded_asts(program, &g.ast_ty, 3, 64);
        for ast in &asts {
            let Some(bytes) = grammar_ddg::unparse_ddg_bytes(g, ast, &world) else {
                continue;
            };
            rep.positive_probes += 1;
            let decoded = grammar_ddg::parse_ddg_bytes(g, &bytes, &world).ok().flatten();
            if decoded.as_ref() != Some(ast) {
                rep.failures.push(format!(
                    "L1 bytes roundtrip mismatch: {ast:?} -> {bytes:?} -> {decoded:?}"
                ));
                break;
            }
            if !bytes.is_empty() {
                rep.negative_probes += 1;
                let trunc = &bytes[..bytes.len() - 1];
                if grammar_ddg::parse_ddg_bytes(g, trunc, &world)
                    .ok()
                    .flatten()
                    .as_ref()
                    == Some(ast)
                {
                    rep.failures.push(format!(
                        "L4 bytes truncation accepted identical AST on {trunc:?}"
                    ));
                    break;
                }
            }
        }
        if bijective {
            rep.failures.push(
                "L2 Tier-C Bytes bijective policy unproved: raw-byte malleability cannot be checked from AST-only synthesis".to_owned(),
            );
        }
        return rep;
    }

    // Tier C (Str, data-dependent): corpus roundtrip + guard-checked AST-first verification.
    if g.is_data_dependent() {
        let mut rep = GrammarCodecReport {
            tier: "Tier C (Str)",
            ..GrammarCodecReport::default()
        };
        for (case, src) in corpus_sources {
            rep.corpus_checked += 1;
            rep.positive_probes += 1;
            let super::EvalFlow::Ok(Val::Some(ast)) = grammar::grammar_parse_str(g, src, &world)
            else {
                rep.failures.push(format!("{case}: L1 DDG parse refused"));
                continue;
            };
            let Some(text) = grammar_ddg::unparse_ddg_str(g, &ast, &world) else {
                rep.failures.push(format!("{case}: L1 DDG unparse refused"));
                continue;
            };
            if !matches!(
                grammar::grammar_parse_str(g, &text, &world),
                super::EvalFlow::Ok(v) if v == Val::Some(ast.clone())
            ) {
                rep.failures.push(format!(
                    "{case}: L1 DDG AST roundtrip mismatch on {text:?}"
                ));
                continue;
            }
            if bijective && text != *src {
                rep.failures.push(format!(
                    "{case}: L2 malleable witness {src:?} unparses to {text:?}"
                ));
            }
        }
        for ast in synth_bounded_asts(program, &g.ast_ty, 2, 32) {
            if let Some(text) = grammar_ddg::unparse_ddg_str(g, &ast, &world) {
                rep.positive_probes += 1;
                let decoded = grammar_ddg::parse_ddg_str(g, &text, &world).ok().flatten();
                if decoded.as_ref() != Some(&ast) {
                    rep.failures.push(format!(
                        "L1 DDG AST-first mismatch: {ast:?} -> {text:?} -> {decoded:?}"
                    ));
                    break;
                }
                // L4 negative probe: truncate non-trivial text and ensure it does not decode back
                // to the identical AST.
                if text.len() >= 2 {
                    let cut = (0..text.len())
                        .rev()
                        .find(|&i| text.is_char_boundary(i))
                        .unwrap_or(0);
                    if cut > 0 {
                        let trunc = &text[..cut];
                        rep.negative_probes += 1;
                        if grammar_ddg::parse_ddg_str(g, trunc, &world)
                            .ok()
                            .flatten()
                            .as_ref()
                            == Some(&ast)
                        {
                            rep.failures.push(format!(
                                "L4 DDG Str truncation accepted identical AST on {trunc:?}"
                            ));
                            break;
                        }
                    }
                }
            }
        }
        if bijective && corpus_sources.is_empty() {
            rep.failures.push(
                "L2 Tier-C Str bijective policy unproved: provide corpus source witnesses to verify raw-input canonicality".to_owned(),
            );
        }
        return rep;
    }

    // Tier B (scanner-machine backed typed-token grammar): corpus + scanner/token-stream checks.
    if let Some(mname) = g.scanner_machine() {
        let mut rep = GrammarCodecReport {
            tier: "Tier B",
            ..GrammarCodecReport::default()
        };
        let uses_tok_variant = g.all_rules().any(|r| {
                r.items
                    .iter()
                    .any(|it| matches!(it, crate::lang::core_ir::GrammarItem::TokVariant { .. }))
            });
        for (case, src) in corpus_sources {
            rep.corpus_checked += 1;
            rep.positive_probes += 1;
            let super::EvalFlow::Ok(Val::Some(ast)) = grammar::grammar_parse_str(g, src, &world)
            else {
                rep.failures
                    .push(format!("{case}: L1 Tier-B parse refused"));
                continue;
            };
            let Some(toks) = grammar_ddg::run_world1_scanner(mname, src, &world) else {
                rep.failures.push(format!(
                    "{case}: L1 Tier-B scanner `{mname}` refused accepted input"
                ));
                continue;
            };
            if grammar_ddg::parse_val_tokens_lr(g, &toks, &world).as_ref() != Some(ast.as_ref()) {
                rep.failures.push(format!(
                    "{case}: L1 Tier-B scanner token stream reparse mismatch"
                ));
                continue;
            }
            if let Some(unparsed) = crate::lang::cst::unparse_ast(g, &ast) {
                let reparsed = grammar::grammar_parse_str(g, &unparsed, &world);
                if !matches!(reparsed, super::EvalFlow::Ok(v) if v == Val::Some(ast.clone())) {
                    rep.failures.push(format!(
                        "{case}: L1 Tier-B unparse roundtrip mismatch on {unparsed:?}"
                    ));
                    continue;
                }
                if bijective && unparsed != *src {
                    rep.failures.push(format!(
                        "{case}: L2 Tier-B malleable witness {src:?} unparses to {unparsed:?}"
                    ));
                }
            } else if bijective {
                rep.failures.push(format!(
                    "{case}: L2 Tier-B bijective policy unproved (TokVariant grammar lacks canonical unparse)"
                ));
                continue;
            } else if !uses_tok_variant {
                rep.failures.push(format!(
                    "{case}: L1 Tier-B unparse refused for non-TokVariant grammar"
                ));
                continue;
            }
            if toks.len() >= 2 {
                rep.negative_probes += 1;
                let trunc = &toks[..toks.len() - 1];
                if grammar_ddg::parse_val_tokens_lr(g, trunc, &world).as_ref() == Some(ast.as_ref())
                {
                    rep.failures.push(format!(
                        "{case}: L4 Tier-B truncated token stream yielded identical AST"
                    ));
                }
            }
        }
        return rep;
    }

    // Tier A (standard LALR(1) string grammar): full L1-L4 over corpus + cached GGEN-1 synthesis!
    let mut rep = GrammarCodecReport {
        tier: "Tier A",
        ..GrammarCodecReport::default()
    };
    let synth = crate::lang::grammar_gen::cached_default_synthesis(g);

    let check_positive = |label: &str,
                          source: &str,
                          is_synthetic: bool,
                          failures: &mut Vec<String>| {
        // L1: parse_str -> unparse_ast -> parse_str + lossless CST roundtrip
        let super::EvalFlow::Ok(Val::Some(ast)) = grammar::grammar_parse_str(g, source, &world)
        else {
            failures.push(format!("{label} AST parse refused on {source:?}"));
            return;
        };
        let Some(text) = crate::lang::cst::unparse_ast(g, &ast) else {
            failures.push(format!("{label}: L1 AST unparse refused for {ast:?}"));
            return;
        };
        let reparsed = grammar::grammar_parse_str(g, &text, &world);
        if !matches!(reparsed, super::EvalFlow::Ok(v) if v == Val::Some(ast.clone())) {
            failures.push(format!(
                "{label}: L1 AST roundtrip mismatch: {source:?} -> unparse {text:?}"
            ));
            return;
        }
        let Some(tree) = crate::lang::cst::parse_cst_lr(g, source) else {
            failures.push(format!("{label}: L1 CST parse refused on {source:?}"));
            return;
        };
        if crate::lang::cst::unparse_cst(&tree) != source {
            failures.push(format!("{label}: L1 lossless CST roundtrip mismatch"));
            return;
        }

        let Some(out_tree) = crate::lang::cst::parse_cst_lr(g, &text) else {
            failures.push(format!(
                "{label}: L3 CST reparse of unparsed text failed on {text:?}"
            ));
            return;
        };

        // L2: optional Bijective malleability check.
        // On user corpus files, compare exact bytes (catching malleable whitespace/syntax).
        // On synthetic probes, compare Van Wyk scanned CST tokens (catching syntactic malleability
        // like redundant parentheses `"( 0 )"` -> `"0"` without legacy C-like lexer artifacts).
        if bijective {
            if is_synthetic {
                let src_toks: Vec<&str> = tree.tokens.iter().map(|t| t.text.as_str()).collect();
                let out_toks: Vec<&str> =
                    out_tree.tokens.iter().map(|t| t.text.as_str()).collect();
                if src_toks != out_toks {
                    failures.push(format!(
                        "{label}: L2 malleable witness {source:?} unparses to {text:?} (tokens {src_toks:?} != {out_toks:?})"
                    ));
                    return;
                }
            } else if text != source {
                failures.push(format!(
                    "{label}: L2 malleable witness {source:?} and {text:?} parse to same AST"
                ));
                return;
            }
        }

        // L3: Van Wyk scanned token highlight partition & totality (uses `parse_cst_lr` tokens
        // rather than legacy C-like `lex_grammar_source`, so floats, sigils, kebab-case, and
        // non-C comments highlight cleanly).
        let lexed_strs: Vec<String> = out_tree.tokens.iter().map(|t| t.text.clone()).collect();
        let tok_vals: Vec<Val> = lexed_strs.iter().cloned().map(Val::Str).collect();
        let hl = grammar::grammar_highlight(g, &tok_vals);
        if hl.len() != lexed_strs.len() {
            failures.push(format!(
                "{label}: L3 highlight length mismatch ({} vs {}) on {text:?}",
                hl.len(),
                lexed_strs.len()
            ));
            return;
        }
        for (i, pair) in hl.iter().enumerate() {
            if let Val::Tuple(a, b) = pair {
                match (a.as_ref(), b.as_ref()) {
                    (Val::Str(t), Val::Str(scope))
                        if t == &lexed_strs[i] && !scope.is_empty() && scope != "unknown" => {}
                    _ => {
                        failures.push(format!(
                            "{label}: L3 invalid highlight pair {pair:?} at token {i} on {text:?}"
                        ));
                        return;
                    }
                }
            } else {
                failures.push(format!(
                    "{label}: L3 non-tuple highlight entry {pair:?} on {text:?}"
                ));
                return;
            }
        }
    };

    for (case, source) in corpus_sources {
        rep.corpus_checked += 1;
        rep.positive_probes += 1;
        check_positive(case, source, false, &mut rep.failures);
        if rep.failures.len() >= 8 {
            return rep;
        }
    }

    for (idx, text) in synth.positive_texts().into_iter().enumerate() {
        rep.positive_probes += 1;
        check_positive(&format!("synth#{idx}"), text, true, &mut rep.failures);
        if rep.failures.len() >= 8 {
            return rep;
        }
    }

    // L4: negative rejection (every Pottier LR(1) / Lämmel / DFA negative probe MUST be rejected!)
    for neg in &synth.negatives {
        rep.negative_probes += 1;
        if !matches!(
            grammar::grammar_parse_str(g, &neg.text, &world),
            super::EvalFlow::Ok(Val::None)
        ) {
            rep.failures.push(format!(
                "L4 negative probe ({:?}) unexpectedly accepted by G_parse_str: {:?}",
                neg.kind, neg.text
            ));
            if rep.failures.len() >= 8 {
                break;
            }
        }
    }

    rep
}

/// Bounded AST-first value synthesizer over Core-IR enums/structs for Tier C codec laws (`GGEN-2`).
fn synth_bounded_asts(
    program: &CoreProgram,
    ast_ty_name: &str,
    max_depth: usize,
    cap: usize,
) -> Vec<Val> {
    let mut out = Vec::new();
    synth_vals_for_type(
        program,
        &TypeExpr::Named(ast_ty_name.to_owned(), Vec::new()),
        max_depth,
        cap,
        &mut out,
    );
    out
}

#[deny(clippy::wildcard_enum_match_arm)]
#[expect(
    clippy::too_many_lines,
    reason = "recursive bounded ADT value synthesizer over all Core-IR TypeExpr variants"
)]
fn synth_vals_for_type(
    program: &CoreProgram,
    ty: &TypeExpr,
    depth: usize,
    cap: usize,
    out: &mut Vec<Val>,
) {
    if out.len() >= cap {
        return;
    }
    match ty {
        TypeExpr::Unit => out.push(Val::Unit),
        TypeExpr::Bool => {
            out.push(Val::Bool(false));
            if out.len() < cap {
                out.push(Val::Bool(true));
            }
        }
        TypeExpr::Int => {
            out.push(Val::Z(0.into()));
            if out.len() < cap {
                out.push(Val::Z(1.into()));
            }
            if out.len() < cap {
                out.push(Val::Z(2.into()));
            }
        }
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            let w = IntWidth::from_type(ty);
            out.push(Val::Int(w, 0));
            if out.len() < cap {
                out.push(Val::Int(w, 1));
            }
            if out.len() < cap {
                out.push(Val::Int(w, 2));
            }
        }
        TypeExpr::U256 => {
            out.push(Val::U256(crate::lang::u256::KayoU256::ZERO));
            if out.len() < cap {
                out.push(Val::U256(crate::lang::u256::KayoU256::ONE));
            }
        }
        TypeExpr::F32 => {
            out.push(Val::F32(kayo_native_rt::KayoF32::from_bits(0)));
        }
        TypeExpr::F64 => {
            out.push(Val::F64(kayo_native_rt::KayoF64::from_bits(0)));
        }
        TypeExpr::Result(ok_ty, err_ty) => {
            if depth > 0 {
                let mut ok_vals = Vec::new();
                synth_vals_for_type(program, ok_ty, depth - 1, 1, &mut ok_vals);
                for v in ok_vals {
                    if out.len() < cap {
                        out.push(Val::Ok(Box::new(v)));
                    }
                }
                let mut err_vals = Vec::new();
                synth_vals_for_type(program, err_ty, depth - 1, 1, &mut err_vals);
                for v in err_vals {
                    if out.len() < cap {
                        out.push(Val::Err(Box::new(v)));
                    }
                }
            }
        }
        TypeExpr::Set(_) => {
            out.push(Val::Set(std::collections::BTreeSet::new()));
        }
        TypeExpr::Map(_, _) => {
            out.push(Val::Map(std::sync::Arc::new(BTreeMap::new())));
        }
        TypeExpr::Str => {
            out.push(Val::Str("a".to_owned()));
        }
        TypeExpr::Bytes => {
            out.push(Val::Bytes(std::sync::Arc::new(vec![])));
            if out.len() < cap {
                out.push(Val::Bytes(std::sync::Arc::new(vec![0x41])));
            }
            if out.len() < cap {
                out.push(Val::Bytes(std::sync::Arc::new(vec![0x41, 0x42])));
            }
        }
        TypeExpr::Option(inner) => {
            out.push(Val::None);
            if depth > 0 && out.len() < cap {
                let mut sub = Vec::new();
                synth_vals_for_type(program, inner, depth - 1, 2, &mut sub);
                for v in sub {
                    if out.len() >= cap {
                        break;
                    }
                    out.push(Val::Some(Box::new(v)));
                }
            }
        }
        TypeExpr::List(inner) => {
            out.push(Val::List(crate::lang::val::ListVal::default()));
            if depth > 0 && out.len() < cap {
                let mut sub = Vec::new();
                synth_vals_for_type(program, inner, depth - 1, 2, &mut sub);
                if let Some(first) = sub.first() {
                    out.push(Val::List(vec![first.clone()].into()));
                    if out.len() < cap && sub.len() >= 2 {
                        out.push(Val::List(vec![first.clone(), sub[1].clone()].into()));
                    }
                }
            }
        }
        TypeExpr::Tuple(a, b, _) if depth > 0 => {
            let mut sa = Vec::new();
            let mut sb = Vec::new();
            synth_vals_for_type(program, a, depth - 1, 2, &mut sa);
            synth_vals_for_type(program, b, depth - 1, 2, &mut sb);
            for va in &sa {
                for vb in &sb {
                    if out.len() >= cap {
                        return;
                    }
                    out.push(Val::Tuple(Box::new(va.clone()), Box::new(vb.clone())));
                }
            }
        }
        TypeExpr::Named(name, args) if args.is_empty() => {
            if let Some(st) = program.structs.iter().find(|s| s.name == *name) {
                if depth == 0 && !st.fields.is_empty() {
                    return;
                }
                let mut combos: Vec<Vec<(String, Val)>> = vec![vec![]];
                for f in &st.fields {
                    let mut fvals = Vec::new();
                    synth_vals_for_type(program, &f.ty, depth.saturating_sub(1), 2, &mut fvals);
                    if fvals.is_empty() {
                        return;
                    }
                    let mut next = Vec::new();
                    for c in &combos {
                        for fv in &fvals {
                            if next.len() >= cap {
                                break;
                            }
                            let mut nc = c.clone();
                            nc.push((f.name.clone(), fv.clone()));
                            next.push(nc);
                        }
                    }
                    combos = next;
                }
                for fields in combos {
                    if out.len() >= cap {
                        break;
                    }
                    out.push(Val::Struct(name.clone(), fields.into_iter().collect()));
                }
            } else if let Some(en) = program.enums.iter().find(|e| e.name == *name) {
                for v in &en.variants {
                    if out.len() >= cap {
                        return;
                    }
                    if matches!(v.kind, VariantKind::Unit) {
                        out.push(Val::Ctor(name.clone(), v.name.clone(), Vec::new()));
                    }
                }
                if depth == 0 {
                    return;
                }
                for v in &en.variants {
                    if out.len() >= cap {
                        return;
                    }
                    match &v.kind {
                        VariantKind::Unit => {}
                        VariantKind::Tuple(ts) => {
                            let mut combos: Vec<Vec<Val>> = vec![vec![]];
                            let mut ok = true;
                            for t in ts {
                                let mut tvals = Vec::new();
                                synth_vals_for_type(program, t, depth - 1, 2, &mut tvals);
                                if tvals.is_empty() {
                                    ok = false;
                                    break;
                                }
                                let mut next = Vec::new();
                                for c in &combos {
                                    for tv in &tvals {
                                        if next.len() >= 4 {
                                            break;
                                        }
                                        let mut nc = c.clone();
                                        nc.push(tv.clone());
                                        next.push(nc);
                                    }
                                }
                                combos = next;
                            }
                            if ok {
                                for c in combos {
                                    if out.len() >= cap {
                                        break;
                                    }
                                    out.push(Val::Ctor(name.clone(), v.name.clone(), c));
                                }
                            }
                        }
                        VariantKind::Struct(fields) => {
                            let mut combos: Vec<Vec<(String, Val)>> = vec![vec![]];
                            let mut ok = true;
                            for f in fields {
                                let mut fvals = Vec::new();
                                synth_vals_for_type(program, &f.ty, depth - 1, 2, &mut fvals);
                                if fvals.is_empty() {
                                    ok = false;
                                    break;
                                }
                                let mut next = Vec::new();
                                for c in &combos {
                                    for fv in &fvals {
                                        if next.len() >= 4 {
                                            break;
                                        }
                                        let mut nc = c.clone();
                                        nc.push((f.name.clone(), fv.clone()));
                                        next.push(nc);
                                    }
                                }
                                combos = next;
                            }
                            if ok {
                                for fields_vec in combos {
                                    if out.len() >= cap {
                                        break;
                                    }
                                    out.push(Val::CtorStruct(
                                        name.clone(),
                                        v.name.clone(),
                                        fields_vec.into_iter().collect(),
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }
        // Type-level naturals index types and have no runtime inhabitants.
        TypeExpr::Trace(_)
        | TypeExpr::Pool(_)
        | TypeExpr::Tuple(_, _, _)
        | TypeExpr::Named(_, _)
        | TypeExpr::ConstNat(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn grammar_codec_laws_cover_tier_a_bijective_and_tier_c_str_and_bytes() {
        // 1. Tier A with zero corpus files: Purdom + Tribble k=2 + Pottier negatives verify L1-L4!
        let tier_a_src = r#"
enum AExpr { Num(Int), Add(AExpr, AExpr), Mul(AExpr, AExpr) }
tokens ALex {
    #[skip] Ws = "[ \t\r\n]+",
    Num: Int = "[0-9]+",
}
grammar AG: ALex <-> AExpr {
    AExpr {
        Num(n) <-> AExpr::Num(n);
        a:AExpr "*" b:AExpr <-> AExpr::Mul(a, b);
        a:AExpr "+" b:AExpr <-> AExpr::Add(a, b);
        "(" e:AExpr ")" <-> e;
        precedence {
            left AExpr::Mul;
            left AExpr::Add;
        }
    }
}
"#;
        let core_a = crate::lang::elaborate_spec(tier_a_src).expect("elaborate AG");
        let rep_a = grammar_codec_laws(&core_a, &core_a.grammars[0], false, &[]);
        assert_eq!(rep_a.tier, "Tier A");
        assert!(
            rep_a.failures.is_empty(),
            "Tier A codec laws failed: {:?}",
            rep_a.failures
        );
        assert!(rep_a.positive_probes >= 8, "got {}", rep_a.positive_probes);
        assert!(rep_a.negative_probes >= 4, "got {}", rep_a.negative_probes);

        // Bijective mode MUST catch redundant parens `"( 0 )"` -> `"0"` even with EMPTY corpus!
        let rep_bij_empty = grammar_codec_laws(&core_a, &core_a.grammars[0], true, &[]);
        assert!(
            rep_bij_empty
                .failures
                .iter()
                .any(|f| f.contains("malleable witness")),
            "Bijective mode must flag syntactic malleability even on empty corpus: {:?}",
            rep_bij_empty.failures
        );

        // Bijective mode also catches malleable whitespace on user corpus files.
        let rep_bij = grammar_codec_laws(
            &core_a,
            &core_a.grammars[0],
            true,
            &[("padded".to_owned(), "1   +   2".to_owned())],
        );
        assert!(
            rep_bij
                .failures
                .iter()
                .any(|f| f.contains("malleable witness")),
            "Bijective codec law must flag malleable whitespace witness: {:?}",
            rep_bij.failures
        );

        // 2. Tier C (Bytes): AST-first bounded synthesis verifies bytes roundtrip + truncation!
        let bin_spec_src = r"
enum Packet {
    Frame(U8, Bytes),
}
grammar BinG: Bytes <-> Packet {
    Packet {
        len: Bytes::u8 payload: Bytes::take(len) <-> Packet::Frame(len, payload);
    }
}
";
        let core_c = crate::lang::elaborate_spec(bin_spec_src).expect("elaborate BinG");
        let rep_c = grammar_codec_laws(&core_c, &core_c.grammars[0], false, &[]);
        assert_eq!(rep_c.tier, "Tier C (Bytes)");
        assert!(
            rep_c.failures.is_empty(),
            "Tier C Bytes codec laws failed: {:?}",
            rep_c.failures
        );
        assert!(rep_c.positive_probes >= 1, "got {}", rep_c.positive_probes);

        // 3. Tier C (Str) with `where { requires n > 0; }`: out-of-image `Pos(0)` MUST NOT unparse!
        let tier_c_str_src = include_str!(
            "../../../../../semantics/kayo-lang/corpus/grammar-tiers/tier-c-str-guards-and-bijective.kayo"
        );
        let core_s = crate::lang::elaborate_spec(tier_c_str_src).expect("elaborate GuardedStr");
        let guarded = core_s
            .grammars
            .iter()
            .find(|g| g.name == "GuardedStr")
            .expect("GuardedStr");
        let rep_s = grammar_codec_laws(&core_s, guarded, false, &[]);
        assert_eq!(rep_s.tier, "Tier C (Str)");
        assert!(
            rep_s.failures.is_empty(),
            "GuardedStr Tier-C codec laws failed: {:?}",
            rep_s.failures
        );
        assert!(rep_s.positive_probes >= 1, "got {}", rep_s.positive_probes);
    }
}
