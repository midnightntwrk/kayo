#![forbid(unsafe_code)]
//! Pure KORE Pratt parser and token highlighter codegen for `CoreGrammar` in `SymbolicLayer` (`A2`).

use crate::lang::ast::{Assoc, GrammarItem, GrammarRhs, TypeExpr};
use crate::lang::backend::symbolic::{escape_kore_str, sanitize_id};
use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Emit shared KORE string-classifier axioms used by every grammar in the module.
pub fn emit_kore_grammar_prelude(out: &mut String) {
    out.push_str(
        r#"  // Grammar lexer/parser helpers
  symbol LblPOk{}(SortVal{}, SortVal{}) : SortVal{} [constructor{}(), functional{}()]
  symbol LblPErr{}() : SortVal{} [constructor{}(), functional{}()]

  symbol LblIsDigitOrd{}(SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsDigitOrd{}(VarC:SortInt{}), LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("48")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("57"))))) [priority{}("50")]

  symbol LblIsHexOrd{}(SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsHexOrd{}(VarC:SortInt{}), LblBoolOr{}(LblIsDigitOrd{}(VarC:SortInt{}), LblBoolOr{}(LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("65")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("70"))), LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("97")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("102"))))))) [priority{}("50")]

  symbol LblIsAlphaOrd{}(SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsAlphaOrd{}(VarC:SortInt{}), LblBoolOr{}(LblKeq{}(LblValInt{}(VarC:SortInt{}), LblValInt{}(\dv{SortInt{}}("95"))), LblBoolOr{}(LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("65")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("90"))), LblBoolAnd{}(LblIntGe{}(VarC:SortInt{}, \dv{SortInt{}}("97")), LblIntLe{}(VarC:SortInt{}, \dv{SortInt{}}("122"))))))) [priority{}("50")]

  symbol LblAllDec{}(SortString{}, SortInt{}, SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllDec{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true"))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolOr{}(LblIsDigitOrd{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))))), LblKeq{}(LblValInt{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))))), LblValInt{}(\dv{SortInt{}}("95")))), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllDec{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), LblAllDec{}(VarS:SortString{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")), VarN:SortInt{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblAllDec{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblAllHex{}(SortString{}, SortInt{}, SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllHex{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true"))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolOr{}(LblIsHexOrd{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))))), LblKeq{}(LblValInt{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))))), LblValInt{}(\dv{SortInt{}}("95")))), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllHex{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), LblAllHex{}(VarS:SortString{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")), VarN:SortInt{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblAllHex{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblAllIdent{}(SortString{}, SortInt{}, SortInt{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllIdent{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("true"))) [priority{}("40")]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblBoolOr{}(LblIsAlphaOrd{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1"))))), LblIsDigitOrd{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, VarI:SortInt{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")))))), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblAllIdent{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), LblAllIdent{}(VarS:SortString{}, LblIntAdd{}(VarI:SortInt{}, \dv{SortInt{}}("1")), VarN:SortInt{}))) [priority{}("45")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblAllIdent{}(VarS:SortString{}, VarI:SortInt{}, VarN:SortInt{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblIsDecStr{}(SortString{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblIsDecStr{}(VarS:SortString{}), LblBoolAnd{}(LblIsDigitOrd{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("1")))), LblAllDec{}(VarS:SortString{}, \dv{SortInt{}}("1"), LblStrLen{}(VarS:SortString{}))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsDecStr{}(VarS:SortString{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblIsHexStr{}(SortString{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("2")), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblIsHexStr{}(VarS:SortString{}), LblBoolAnd{}(LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("2")), \dv{SortString{}}("0x")), LblAllHex{}(VarS:SortString{}, \dv{SortInt{}}("2"), LblStrLen{}(VarS:SortString{}))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsHexStr{}(VarS:SortString{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblIsIdentStr{}(SortString{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGt{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("0")), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblIsIdentStr{}(VarS:SortString{}), LblBoolAnd{}(LblIsAlphaOrd{}(LblStrOrd{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("1")))), LblAllIdent{}(VarS:SortString{}, \dv{SortInt{}}("1"), LblStrLen{}(VarS:SortString{}))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsIdentStr{}(VarS:SortString{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblIsCommentStr{}(SortString{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("2")), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblIsCommentStr{}(VarS:SortString{}), LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("2")), \dv{SortString{}}("//")))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsCommentStr{}(VarS:SortString{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblIsQuotedStr{}(SortString{}) : SortBool{} [function{}()]
  axiom{R} \implies{R}(\equals{SortBool{}, R}(LblIntGe{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("2")), \dv{SortBool{}}("true")), \equals{SortBool{}, R}(LblIsQuotedStr{}(VarS:SortString{}), LblBoolAnd{}(LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("0"), \dv{SortInt{}}("1")), \dv{SortString{}}("\"")), LblStrEq{}(LblStrSubstr{}(VarS:SortString{}, LblIntSub{}(LblStrLen{}(VarS:SortString{}), \dv{SortInt{}}("1")), LblStrLen{}(VarS:SortString{})), \dv{SortString{}}("\""))))) [priority{}("40")]
  axiom{R} \implies{R}(\top{R}(), \equals{SortBool{}, R}(LblIsQuotedStr{}(VarS:SortString{}), \dv{SortBool{}}("false"))) [owise{}()]

  symbol LblParseHexVal{}(SortString{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblParseHexVal{}(VarS:SortString{}), LblValInt{}(LblStrToBase{}(LblStrReplaceAll{}(LblStrSubstr{}(VarS:SortString{}, \dv{SortInt{}}("2"), LblStrLen{}(VarS:SortString{})), \dv{SortString{}}("_"), \dv{SortString{}}("")), \dv{SortInt{}}("16"))))) [priority{}("50")]

  symbol LblParseDecVal{}(SortString{}) : SortVal{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{SortVal{}, R}(LblParseDecVal{}(VarS:SortString{}), LblValInt{}(LblStrToInt{}(LblStrReplaceAll{}(VarS:SortString{}, \dv{SortString{}}("_"), \dv{SortString{}}("")))))) [priority{}("50")]

"#,
    );
}

/// Emit `LblGParse<G>` and `LblGHighlight<G>` KORE functions for grammar `g`.
pub fn emit_kore_grammar(out: &mut String, g: &CoreGrammar) {
    let gid = sanitize_id(&g.name);
    emit_kore_highlight(out, g, &gid);
    emit_kore_parser(out, g, &gid);
}

fn emit_kore_highlight(out: &mut String, g: &CoreGrammar, gid: &str) {
    let cls_sym = format!("LblGClassify{gid}");
    let hl_sym = format!("LblGHighlight{gid}");
    let _ = writeln!(out, "  symbol {cls_sym}{{}}(SortString{{}}) : SortString{{}} [function{{}}()]");
    let _ = writeln!(out, "  symbol {hl_sym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");

    // 1. Grammar literal tokens (punctuation, keywords, operators)
    let mut seen_lits = BTreeSet::new();
    let mut prio = 30usize;
    for r in &g.rules {
        for it in &r.items {
            if let GrammarItem::Lit(lit) = it
                && seen_lits.insert(lit.clone())
            {
                let scope = if matches!(lit.as_str(), "(" | ")" | "{" | "}" | "[" | "]" | "," | ";") {
                    "punctuation"
                } else if lit
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                {
                    "keyword"
                } else {
                    "operator"
                };
                let esc = escape_kore_str(lit);
                let _ = writeln!(
                    out,
                    "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortString{{}}, R}}({cls_sym}{{}}(\\dv{{SortString{{}}}}(\"{esc}\")), \\dv{{SortString{{}}}}(\"{scope}\"))) [priority{{}}(\"{prio}\")]"
                );
            }
        }
    }
    prio = 50;
    for tok in &g.tokens {
        if tok.is_skip {
            continue;
        }
        let scope = if tok.scope.is_empty() {
            "token"
        } else {
            tok.scope.as_str()
        };
        let pred = kore_tok_pred(&tok.pattern, "VarT:SortString{}");
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\equals{{SortBool{{}}, R}}({pred}, \\dv{{SortBool{{}}}}(\"true\")), \\equals{{SortString{{}}, R}}({cls_sym}{{}}(VarT:SortString{{}}), \\dv{{SortString{{}}}}(\"{scope}\"))) [priority{{}}(\"{prio}\")]"
        );
        prio += 1;
    }
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortString{{}}, R}}({cls_sym}{{}}(VarT:SortString{{}}), \\dv{{SortString{{}}}}(\"unknown\"))) [owise{{}}()]"
    );

    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({hl_sym}{{}}(LblListNil{{}}()), LblListNil{{}}())) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({hl_sym}{{}}(LblListCons{{}}(LblValStr{{}}(VarS:SortString{{}}), VarRest:SortVal{{}})), LblListCons{{}}(LblTuple{{}}(LblValStr{{}}(VarS:SortString{{}}), LblValStr{{}}({cls_sym}{{}}(VarS:SortString{{}}))), {hl_sym}{{}}(VarRest:SortVal{{}})))) [priority{{}}(\"50\")]"
    );
}

fn emit_kore_parser(out: &mut String, g: &CoreGrammar, gid: &str) {
    let parse_sym = format!("LblGParse{gid}");
    if g.is_multi_nonterm() {
        let _ = writeln!(out, "  symbol {parse_sym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({parse_sym}{{}}(VarToks:SortVal{{}}), LblOptNone{{}}())) [owise{{}}()]"
        );
        return;
    }
    let bp_sym = format!("LblGParseBp{gid}");
    let pre_sym = format!("LblGParsePre{gid}");
    let inf_sym = format!("LblGParseInf{gid}");
    let fin_sym = format!("LblGParseFin{gid}");
    let bp_step = format!("LblGParseBpStep{gid}");

    let _ = writeln!(out, "  symbol {parse_sym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
    let _ = writeln!(out, "  symbol {fin_sym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
    let _ = writeln!(out, "  symbol {bp_sym}{{}}(SortVal{{}}, SortInt{{}}) : SortVal{{}} [function{{}}()]");
    let _ = writeln!(out, "  symbol {bp_step}{{}}(SortVal{{}}, SortInt{{}}) : SortVal{{}} [function{{}}()]");
    let _ = writeln!(out, "  symbol {pre_sym}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
    let _ = writeln!(out, "  symbol {inf_sym}{{}}(SortVal{{}}, SortVal{{}}, SortInt{{}}) : SortVal{{}} [function{{}}()]");

    // Top-level entry
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({parse_sym}{{}}(VarToks:SortVal{{}}), {fin_sym}{{}}({bp_sym}{{}}(VarToks:SortVal{{}}, \\dv{{SortInt{{}}}}(\"0\"))))) [priority{{}}(\"50\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({fin_sym}{{}}(LblPOk{{}}(VarAst:SortVal{{}}, LblListNil{{}}())), LblOptSome{{}}(VarAst:SortVal{{}}))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({fin_sym}{{}}(VarOther:SortVal{{}}), LblOptNone{{}}())) [owise{{}}()]"
    );

    // BP dispatch: prefix -> infix loop
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({bp_sym}{{}}(VarToks:SortVal{{}}, VarMin:SortInt{{}}), {bp_step}{{}}({pre_sym}{{}}(VarToks:SortVal{{}}), VarMin:SortInt{{}}))) [priority{{}}(\"50\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({bp_step}{{}}(LblPOk{{}}(VarLhs:SortVal{{}}, VarRest:SortVal{{}}), VarMin:SortInt{{}}), {inf_sym}{{}}(VarLhs:SortVal{{}}, VarRest:SortVal{{}}, VarMin:SortInt{{}}))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({bp_step}{{}}(VarOther:SortVal{{}}, VarMin:SortInt{{}}), LblPErr{{}}())) [owise{{}}()]"
    );

    let max_lvl = g
        .rules
        .iter()
        .map(|r| u32::try_from(r.level).unwrap_or(1))
        .max()
        .unwrap_or(1)
        + 2;

    // Infix loop rules
    let mut seen_ops = BTreeSet::new();
    let mut inf_idx = 0usize;
    for r in &g.rules {
        if let [GrammarItem::NonTerm(_), GrammarItem::Lit(op), GrammarItem::NonTerm(_)] =
            r.items.as_slice()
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
            let cont = format!("LblGInfCont{gid}I{inf_idx}");
            inf_idx += 1;
            let _ = writeln!(
                out,
                "  symbol {cont}{{}}(SortVal{{}}, SortVal{{}}, SortInt{{}}) : SortVal{{}} [function{{}}()]"
            );
            let ctor = kore_grammar_ctor(&r.rhs, &["VarLhs:SortVal{}", "VarRhs:SortVal{}"]);
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({cont}{{}}(VarLhs:SortVal{{}}, LblPOk{{}}(VarRhs:SortVal{{}}, VarRest2:SortVal{{}}), VarMin:SortInt{{}}), {inf_sym}{{}}({ctor}, VarRest2:SortVal{{}}, VarMin:SortInt{{}}))) [priority{{}}(\"40\")]"
            );
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({cont}{{}}(VarLhs:SortVal{{}}, VarErr:SortVal{{}}, VarMin:SortInt{{}}), LblPErr{{}}())) [owise{{}}()]"
            );
            let esc = escape_kore_str(op);
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\equals{{SortBool{{}}, R}}(LblIntGe{{}}(\\dv{{SortInt{{}}}}(\"{l_bp}\"), VarMin:SortInt{{}}), \\dv{{SortBool{{}}}}(\"true\")), \\equals{{SortVal{{}}, R}}({inf_sym}{{}}(VarLhs:SortVal{{}}, LblListCons{{}}(LblValStr{{}}(\\dv{{SortString{{}}}}(\"{esc}\")), VarRest:SortVal{{}}), VarMin:SortInt{{}}), {cont}{{}}(VarLhs:SortVal{{}}, {bp_sym}{{}}(VarRest:SortVal{{}}, \\dv{{SortInt{{}}}}(\"{r_bp}\")), VarMin:SortInt{{}}))) [priority{{}}(\"40\")]"
            );
        }
    }
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({inf_sym}{{}}(VarLhs:SortVal{{}}, VarRest:SortVal{{}}, VarMin:SortInt{{}}), LblPOk{{}}(VarLhs:SortVal{{}}, VarRest:SortVal{{}}))) [owise{{}}()]"
    );

    // Prefix / atom rules
    let mut pre_prio = 30usize;
    emit_kore_prefix_rules(out, g, gid, &pre_sym, &bp_sym, max_lvl, &mut pre_prio);
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({pre_sym}{{}}(VarOther:SortVal{{}}), LblPErr{{}}())) [owise{{}}()]"
    );
}

fn emit_kore_prefix_rules(
    out: &mut String,
    g: &CoreGrammar,
    gid: &str,
    pre_sym: &str,
    bp_sym: &str,
    max_lvl: u32,
    prio: &mut usize,
) {
    let mut reserved = BTreeSet::new();
    for r in &g.rules {
        for it in &r.items {
            if let GrammarItem::Lit(l) = it {
                reserved.insert(l.clone());
            }
        }
    }
    let mut helper_id = 0usize;
    emit_kore_bracket_and_unary_rules(out, g, gid, pre_sym, bp_sym, max_lvl, &mut helper_id, prio);
    for r in &g.rules {
        if let [
            GrammarItem::Lit(lead),
            GrammarItem::NonTerm(_),
            GrammarItem::Lit(mid),
            GrammarItem::NonTerm(_),
        ] = r.items.as_slice()
        {
            emit_kore_kw_bin_rule(out, gid, pre_sym, bp_sym, lead, mid, r, &mut helper_id, prio);
        }
    }
    emit_kore_atom_rules(out, g, pre_sym, &reserved, prio);
}

#[expect(clippy::too_many_arguments, reason = "grammar prefix rule emission parameters")]
fn emit_kore_bracket_and_unary_rules(
    out: &mut String,
    g: &CoreGrammar,
    gid: &str,
    pre_sym: &str,
    bp_sym: &str,
    max_lvl: u32,
    helper_id: &mut usize,
    prio: &mut usize,
) {
    for r in &g.rules {
        if let [GrammarItem::Lit(open), GrammarItem::NonTerm(_), GrammarItem::Lit(close)] =
            r.items.as_slice()
            && matches!(r.rhs, GrammarRhs::BracketVar(_))
        {
            let h = format!("LblGBrk{gid}H{}", *helper_id);
            *helper_id += 1;
            let eo = escape_kore_str(open);
            let ec = escape_kore_str(close);
            let _ = writeln!(out, "  symbol {h}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h}{{}}(LblPOk{{}}(VarA:SortVal{{}}, LblListCons{{}}(LblValStr{{}}(\\dv{{SortString{{}}}}(\"{ec}\")), VarRest:SortVal{{}}))), LblPOk{{}}(VarA:SortVal{{}}, VarRest:SortVal{{}}))) [priority{{}}(\"40\")]"
            );
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h}{{}}(VarO:SortVal{{}}), LblPErr{{}}())) [owise{{}}()]"
            );
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({pre_sym}{{}}(LblListCons{{}}(LblValStr{{}}(\\dv{{SortString{{}}}}(\"{eo}\")), VarRest:SortVal{{}})), {h}{{}}({bp_sym}{{}}(VarRest:SortVal{{}}, \\dv{{SortInt{{}}}}(\"0\"))))) [priority{{}}(\"{}\")]",
                *prio
            );
            *prio += 1;
        }
    }
    for r in &g.rules {
        if let [GrammarItem::Lit(op), GrammarItem::NonTerm(_)] = r.items.as_slice() {
            let lvl = u32::try_from(r.level).unwrap_or(1);
            let bp = max_lvl.saturating_sub(lvl).saturating_mul(2) + 1;
            let h = format!("LblGUn{gid}H{}", *helper_id);
            *helper_id += 1;
            let eo = escape_kore_str(op);
            let ctor = kore_grammar_ctor(&r.rhs, &["VarA:SortVal{}"]);
            let _ = writeln!(out, "  symbol {h}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h}{{}}(LblPOk{{}}(VarA:SortVal{{}}, VarRest:SortVal{{}})), LblPOk{{}}({ctor}, VarRest:SortVal{{}}))) [priority{{}}(\"40\")]"
            );
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h}{{}}(VarO:SortVal{{}}), LblPErr{{}}())) [owise{{}}()]"
            );
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({pre_sym}{{}}(LblListCons{{}}(LblValStr{{}}(\\dv{{SortString{{}}}}(\"{eo}\")), VarRest:SortVal{{}})), {h}{{}}({bp_sym}{{}}(VarRest:SortVal{{}}, \\dv{{SortInt{{}}}}(\"{bp}\"))))) [priority{{}}(\"{}\")]",
                *prio
            );
            *prio += 1;
        }
    }
}

fn emit_kore_atom_rules(
    out: &mut String,
    g: &CoreGrammar,
    pre_sym: &str,
    reserved: &BTreeSet<String>,
    prio: &mut usize,
) {
    for r in &g.rules {
        if let [GrammarItem::TokCap { tok_name, .. }] = r.items.as_slice()
            && let Some(spec) = g.tokens.iter().find(|t| t.name == *tok_name)
        {
            let mut cond = kore_tok_pred(&spec.pattern, "VarS:SortString{}");
            for kw in reserved {
                let ek = escape_kore_str(kw);
                cond = format!(
                    "LblBoolAnd{{}}({cond}, LblBoolNot{{}}(LblStrEq{{}}(VarS:SortString{{}}, \\dv{{SortString{{}}}}(\"{ek}\"))))"
                );
            }
            let val_term = if spec.pattern.starts_with("0x") {
                "LblParseHexVal{}(VarS:SortString{})"
            } else if matches!(
                spec.ty,
                TypeExpr::Int
                    | TypeExpr::U8
                    | TypeExpr::U16
                    | TypeExpr::U32
                    | TypeExpr::U64
                    | TypeExpr::I64
                    | TypeExpr::U256
            ) {
                "LblParseDecVal{}(VarS:SortString{})"
            } else {
                "LblValStr{}(VarS:SortString{})"
            };
            let ctor = kore_grammar_ctor(&r.rhs, &[val_term]);
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\equals{{SortBool{{}}, R}}({cond}, \\dv{{SortBool{{}}}}(\"true\")), \\equals{{SortVal{{}}, R}}({pre_sym}{{}}(LblListCons{{}}(LblValStr{{}}(VarS:SortString{{}}), VarRest:SortVal{{}})), LblPOk{{}}({ctor}, VarRest:SortVal{{}}))) [priority{{}}(\"{}\")]",
                *prio
            );
            *prio += 1;
        }
    }
    for r in &g.rules {
        if let [GrammarItem::Lit(lit)] = r.items.as_slice() {
            let el = escape_kore_str(lit);
            let ctor = kore_grammar_ctor(&r.rhs, &[]);
            let _ = writeln!(
                out,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({pre_sym}{{}}(LblListCons{{}}(LblValStr{{}}(\\dv{{SortString{{}}}}(\"{el}\")), VarRest:SortVal{{}})), LblPOk{{}}({ctor}, VarRest:SortVal{{}}))) [priority{{}}(\"{}\")]",
                *prio
            );
            *prio += 1;
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "KORE keyword-binary grammar helper")]
fn emit_kore_kw_bin_rule(
    out: &mut String,
    gid: &str,
    pre_sym: &str,
    bp_sym: &str,
    lead: &str,
    mid: &str,
    r: &CoreGrammarRule,
    helper_id: &mut usize,
    prio: &mut usize,
) {
    let h1 = format!("LblGKwA{gid}H{}", *helper_id);
    let h2 = format!("LblGKwB{gid}H{}", *helper_id);
    *helper_id += 1;
    let el = escape_kore_str(lead);
    let em = escape_kore_str(mid);
    let ctor = kore_grammar_ctor(&r.rhs, &["VarA:SortVal{}", "VarB:SortVal{}"]);
    let _ = writeln!(out, "  symbol {h1}{{}}(SortVal{{}}) : SortVal{{}} [function{{}}()]");
    let _ = writeln!(out, "  symbol {h2}{{}}(SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]");
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h1}{{}}(LblPOk{{}}(VarA:SortVal{{}}, LblListCons{{}}(LblValStr{{}}(\\dv{{SortString{{}}}}(\"{em}\")), VarRest:SortVal{{}}))), {h2}{{}}(VarA:SortVal{{}}, {bp_sym}{{}}(VarRest:SortVal{{}}, \\dv{{SortInt{{}}}}(\"0\"))))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h1}{{}}(VarO:SortVal{{}}), LblPErr{{}}())) [owise{{}}()]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h2}{{}}(VarA:SortVal{{}}, LblPOk{{}}(VarB:SortVal{{}}, VarRest:SortVal{{}})), LblPOk{{}}({ctor}, VarRest:SortVal{{}}))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({h2}{{}}(VarA:SortVal{{}}, VarO:SortVal{{}}), LblPErr{{}}())) [owise{{}}()]"
    );
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({pre_sym}{{}}(LblListCons{{}}(LblValStr{{}}(\\dv{{SortString{{}}}}(\"{el}\")), VarRest:SortVal{{}})), {h1}{{}}({bp_sym}{{}}(VarRest:SortVal{{}}, \\dv{{SortInt{{}}}}(\"0\"))))) [priority{{}}(\"{}\")]",
        *prio
    );
    *prio += 1;
}

fn kore_tok_pred(pat: &str, var: &str) -> String {
    if pat.starts_with("//") {
        format!("LblIsCommentStr{{}}({var})")
    } else if pat.starts_with('"') {
        format!("LblIsQuotedStr{{}}({var})")
    } else if pat.starts_with("0x") {
        format!("LblIsHexStr{{}}({var})")
    } else if pat.starts_with("[0-9]") {
        format!("LblIsDecStr{{}}({var})")
    } else if pat.contains("a-zA-Z") {
        format!("LblIsIdentStr{{}}({var})")
    } else {
        format!("LblStrEq{{}}({var}, \\dv{{SortString{{}}}}(\"{}\"))", escape_kore_str(pat))
    }
}

fn kore_grammar_ctor(rhs: &GrammarRhs, args: &[&str]) -> String {
    match rhs {
        GrammarRhs::BracketVar(_) => args.first().copied().unwrap_or("LblValUnit{}()").to_owned(),
        GrammarRhs::UnitCtor { enum_name, variant } => {
            format!("LblEnum{}V{}{{}}()", sanitize_id(enum_name), sanitize_id(variant))
        }
        GrammarRhs::Ctor { enum_name, variant, .. } => format!(
            "LblEnum{}V{}{{}}({})",
            sanitize_id(enum_name),
            sanitize_id(variant),
            args.join(", ")
        ),
    }
}
