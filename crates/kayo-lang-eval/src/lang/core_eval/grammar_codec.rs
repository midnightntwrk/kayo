//! Automatic grammar codec-law verification (L1–L4) across Tiers A, B, and C (`GGEN-2`).
//!
//! Extracted from `core_eval/mod.rs` for clean modularity and shared across `properties/codec.rs`
//! and unit/integration suites.

use std::collections::BTreeMap;

use crate::lang::core_ir::{CoreGrammar, CoreProgram, GrammarSourceKind, TypeExpr};

use super::{
    EvalFlow, TypeGen, Val, World, function_world, grammar, grammar_ddg, initialize_constants,
};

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
#[must_use]
pub fn grammar_codec_laws(
    program: &CoreProgram,
    g: &CoreGrammar,
    bijective: bool,
    corpus_sources: &[(String, String)],
) -> GrammarCodecReport {
    let unavailable = |why: String| GrammarCodecReport {
        tier: "unknown",
        failures: vec![why],
        ..GrammarCodecReport::default()
    };
    let program = match program.executable() {
        Ok(closed) => closed,
        Err(err) => return unavailable(format!("no closed program: {err}")),
    };
    // The guards of the closed grammar call instances.
    let g = program.grammars.iter().find(|c| c.name == g.name).unwrap_or(g);
    let world = function_world(program, &BTreeMap::new());
    if let Err(err) = initialize_constants(&world) {
        return unavailable(format!("const init failed: {err}"));
    }
    let mut report = codec_laws(program, g, bijective, corpus_sources, &world);
    if let Some(EvalFlow::SoundnessFault(reason)) = &*world.grammar_fault.borrow() {
        report.failures.insert(0, format!("soundness fault: {reason}"));
    }
    report
}

#[expect(
    clippy::too_many_lines,
    reason = "dispatches Tier A, Tier B, Tier C Bytes, and Tier C Str grammar codec laws"
)]
fn codec_laws(
    program: &CoreProgram,
    g: &CoreGrammar,
    bijective: bool,
    corpus_sources: &[(String, String)],
    world: &World<'_>,
) -> GrammarCodecReport {
    // Tier C (Bytes): AST-first bounded ADT synthesis -> unparse_ddg_bytes -> parse_ddg_bytes!
    if matches!(g.source_kind, GrammarSourceKind::Bytes) {
        let mut rep = GrammarCodecReport {
            tier: "Tier C (Bytes)",
            ..GrammarCodecReport::default()
        };
        let ast_ty = TypeExpr::Named(g.ast_ty.clone(), Vec::new());
        let asts = TypeGen::new(program).samples(&ast_ty, 3, 64);
        for ast in &asts {
            let Some(bytes) = grammar_ddg::unparse_ddg_bytes(g, ast, world) else {
                continue;
            };
            rep.positive_probes += 1;
            let decoded = grammar_ddg::parse_ddg_bytes(g, &bytes, world).ok().flatten();
            if decoded.as_ref() != Some(ast) {
                rep.failures.push(format!(
                    "L1 bytes roundtrip mismatch: {ast:?} -> {bytes:?} -> {decoded:?}"
                ));
                break;
            }
            if !bytes.is_empty() {
                rep.negative_probes += 1;
                let trunc = &bytes[..bytes.len() - 1];
                if grammar_ddg::parse_ddg_bytes(g, trunc, world)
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
            let EvalFlow::Ok(Val::Some(ast)) = grammar::grammar_parse_str(g, src, world)
            else {
                rep.failures.push(format!("{case}: L1 DDG parse refused"));
                continue;
            };
            let Some(text) = grammar_ddg::unparse_ddg_str(g, &ast, world) else {
                rep.failures.push(format!("{case}: L1 DDG unparse refused"));
                continue;
            };
            if !matches!(
                grammar::grammar_parse_str(g, &text, world),
                EvalFlow::Ok(v) if v == Val::Some(ast.clone())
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
        let ast_ty = TypeExpr::Named(g.ast_ty.clone(), Vec::new());
        for ast in TypeGen::new(program).samples(&ast_ty, 2, 32) {
            if let Some(text) = grammar_ddg::unparse_ddg_str(g, &ast, world) {
                rep.positive_probes += 1;
                let decoded = grammar_ddg::parse_ddg_str(g, &text, world).ok().flatten();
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
                        if grammar_ddg::parse_ddg_str(g, trunc, world)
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
            let EvalFlow::Ok(Val::Some(ast)) = grammar::grammar_parse_str(g, src, world)
            else {
                rep.failures
                    .push(format!("{case}: L1 Tier-B parse refused"));
                continue;
            };
            let Some(toks) = grammar_ddg::run_world1_scanner(mname, src, world) else {
                rep.failures.push(format!(
                    "{case}: L1 Tier-B scanner `{mname}` refused accepted input"
                ));
                continue;
            };
            if grammar_ddg::parse_val_tokens_lr(g, &toks, world).as_ref() != Some(ast.as_ref()) {
                rep.failures.push(format!(
                    "{case}: L1 Tier-B scanner token stream reparse mismatch"
                ));
                continue;
            }
            if let Some(unparsed) = crate::lang::cst::unparse_ast(g, &ast) {
                let reparsed = grammar::grammar_parse_str(g, &unparsed, world);
                if !matches!(reparsed, EvalFlow::Ok(v) if v == Val::Some(ast.clone())) {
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
                if grammar_ddg::parse_val_tokens_lr(g, trunc, world).as_ref() == Some(ast.as_ref())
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
        let EvalFlow::Ok(Val::Some(ast)) = grammar::grammar_parse_str(g, source, world)
        else {
            failures.push(format!("{label} AST parse refused on {source:?}"));
            return;
        };
        let Some(text) = crate::lang::cst::unparse_ast(g, &ast) else {
            failures.push(format!("{label}: L1 AST unparse refused for {ast:?}"));
            return;
        };
        let reparsed = grammar::grammar_parse_str(g, &text, world);
        if !matches!(reparsed, EvalFlow::Ok(v) if v == Val::Some(ast.clone())) {
            failures.push(format!(
                "{label}: L1 AST roundtrip mismatch: {source:?} -> unparse {text:?}"
            ));
            return;
        }
        let tree = crate::lang::cst::parse_grammar_cst_resilient(g, source);
        if !tree.is_ok() {
            failures.push(format!("{label}: L1 CST parse refused on {source:?}"));
            return;
        }
        if tree.arena.full_text() != source {
            failures.push(format!("{label}: L1 lossless CST roundtrip mismatch"));
            return;
        }

        let out_tree = crate::lang::cst::parse_grammar_cst_resilient(g, &text);
        if !out_tree.is_ok() {
            failures.push(format!(
                "{label}: L3 CST reparse of unparsed text failed on {text:?}"
            ));
            return;
        }

        // L2: optional Bijective malleability check.
        // On user corpus files, compare exact bytes (catching malleable whitespace/syntax).
        // On synthetic probes, compare Van Wyk scanned CST tokens (catching syntactic malleability
        // like redundant parentheses `"( 0 )"` -> `"0"` without legacy C-like lexer artifacts).
        if bijective {
            if is_synthetic {
                let src_toks = tree.arena.non_trivia_token_texts();
                let out_toks = out_tree.arena.non_trivia_token_texts();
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

        // L3: Van Wyk scanned token highlight partition & totality (uses `SyntaxArena` tokens
        // rather than legacy C-like `lex_grammar_source`, so floats, sigils, kebab-case, and
        // non-C comments highlight cleanly).
        let lexed_strs: Vec<String> = out_tree
            .arena
            .non_trivia_token_texts()
            .into_iter()
            .map(str::to_owned)
            .collect();
        let tok_vals: Vec<Val> = lexed_strs.iter().cloned().map(Val::str).collect();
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
                        if **t == lexed_strs[i] && !scope.is_empty() && **scope != "unknown" => {}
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
            grammar::grammar_parse_str(g, &neg.text, world),
            EvalFlow::Ok(Val::None)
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
