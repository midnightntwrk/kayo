#![forbid(unsafe_code)]
//! Pure Lean 4 Pratt parser, token matcher, and syntax highlighter emission for `LeanLayer` (`A4`).

use crate::lang::ast::{Assoc, GrammarItem, GrammarRhs, TypeExpr};
use crate::lang::backend::lean::expr::lean_str_lit;
use crate::lang::core_ir::{CoreGrammar, CoreGrammarRule};
use std::collections::BTreeSet;
use std::fmt::Write as _;

pub(super) fn emit_lean_grammar(out: &mut String, g: &CoreGrammar) {
    emit_lean_tok_matcher(out, g);
    emit_lean_highlight_fn(out, g);
    emit_lean_parse_fn(out, g);
}

fn emit_lean_tok_matcher(out: &mut String, g: &CoreGrammar) {
    let gn = &g.name;
    let _ = writeln!(out, "def __kayo_tok_match_{gn} (pat tok : String) : Bool :=");
    out.push_str("  let cs := tok.toList\n");
    out.push_str("  if cs.isEmpty then false\n");
    out.push_str("  else if pat.startsWith \"[0-9]\" then\n");
    out.push_str("    match cs with\n");
    out.push_str("    | c0 :: rest => c0.isDigit && rest.all (fun c => c.isDigit || c == '_')\n");
    out.push_str("    | [] => false\n");
    out.push_str("  else if pat.startsWith \"0x\" then\n");
    out.push_str("    (tok.startsWith \"0x\" || tok.startsWith \"0X\") && cs.length > 2 && (cs.drop 2).all (fun c => c.isDigit || c == '_' || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F'))\n");
    out.push_str("  else if pat.startsWith \"//\" then tok.startsWith \"//\"\n");
    out.push_str("  else if pat.startsWith \"\\\"\" then tok.startsWith \"\\\"\" && tok.endsWith \"\\\"\" && cs.length >= 2\n");
    out.push_str("  else if pat.startsWith \"[a-zA-Z_]\" || pat.startsWith \"[a-z_]\" then\n");
    out.push_str("    match cs with\n");
    out.push_str("    | c0 :: rest => (c0.isAlpha || c0 == '_') && rest.all (fun c => c.isAlphanum || c == '_')\n");
    out.push_str("    | [] => false\n");
    out.push_str("  else pat == tok\n\n");
}

fn emit_lean_highlight_fn(out: &mut String, g: &CoreGrammar) {
    let gn = &g.name;
    let mut kw_lits = BTreeSet::new();
    let mut op_lits = BTreeSet::new();
    let mut punct_lits = BTreeSet::new();
    for r in &g.rules {
        for item in &r.items {
            if let GrammarItem::Lit(lit) = item {
                if lit.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                    kw_lits.insert(lit.clone());
                } else if matches!(lit.as_str(), "(" | ")" | "[" | "]" | "{" | "}" | "," | ";") {
                    punct_lits.insert(lit.clone());
                } else {
                    op_lits.insert(lit.clone());
                }
            }
        }
    }
    let _ = writeln!(
        out,
        "def __kayo_fn_{gn}_highlight (toks : List String) : KayoRes (List (String × String)) :="
    );
    out.push_str("  KayoRes.ok <| toks.map (fun t =>\n");
    out.push_str("    let cls : String :=\n");
    if kw_lits.is_empty() {
        out.push_str("      if false then \"keyword\"\n");
    } else {
        let ks: Vec<String> = kw_lits.iter().map(|s| lean_str_lit(s)).collect();
        let _ = writeln!(out, "      if ([{}] : List String).contains t then \"keyword\"", ks.join(", "));
    }
    if !op_lits.is_empty() {
        let os: Vec<String> = op_lits.iter().map(|s| lean_str_lit(s)).collect();
        let _ = writeln!(out, "      else if ([{}] : List String).contains t then \"operator\"", os.join(", "));
    }
    if !punct_lits.is_empty() {
        let ps: Vec<String> = punct_lits.iter().map(|s| lean_str_lit(s)).collect();
        let _ = writeln!(out, "      else if ([{}] : List String).contains t then \"punctuation\"", ps.join(", "));
    }
    for spec in &g.tokens {
        let _ = writeln!(
            out,
            "      else if __kayo_tok_match_{gn} {} t then {}",
            lean_str_lit(&spec.pattern),
            lean_str_lit(&spec.scope)
        );
    }
    out.push_str("      else \"unknown\"\n");
    out.push_str("    (t, cls))\n\n");
}

fn emit_lean_parse_fn(out: &mut String, g: &CoreGrammar) {
    let gn = &g.name;
    let ast = &g.ast_ty;
    if g.is_multi_nonterm() {
        let _ = writeln!(
            out,
            "def __kayo_fn_{gn}_lex (_src : String) : KayoRes (List String) := KayoRes.ok []\n"
        );
        let _ = writeln!(
            out,
            "def __kayo_fn_{gn}_parse (_toks : List String) : KayoRes (Option {ast}) := KayoRes.ok Option.none\n"
        );
        let _ = writeln!(
            out,
            "def __kayo_fn_{gn}_parse_str (_src : String) : KayoRes (Option {ast}) := KayoRes.ok Option.none\n"
        );
        return;
    }
    let max_lvl = g
        .rules
        .iter()
        .map(|r| u32::try_from(r.level).unwrap_or(1))
        .max()
        .unwrap_or(1)
        + 2;
    let mut reserved = BTreeSet::new();
    for r in &g.rules {
        for it in &r.items {
            if let GrammarItem::Lit(l) = it {
                reserved.insert(l.clone());
            }
        }
    }
    let res_list: Vec<String> = reserved.iter().map(|s| lean_str_lit(s)).collect();

    out.push_str("mutual\n");
    emit_parse_bp_lean(out, g, max_lvl);
    emit_parse_infix_lean(out, g, max_lvl);
    emit_parse_prefix_lean(out, g, max_lvl, &res_list);
    out.push_str("end\n\n");

    let _ = writeln!(
        out,
        "def __kayo_fn_{gn}_parse (toks : List String) : KayoRes (Option {ast}) :=\n  match __kayo_parse_bp_{gn} (toks.length * 8 + 16) toks 0 with\n  | Option.some (v, []) => KayoRes.ok (Option.some v)\n  | _ => KayoRes.ok Option.none\n"
    );
    let _ = writeln!(
        out,
        "def __kayo_fn_{gn}_lex (_src : String) : KayoRes (List String) := KayoRes.ok []\n"
    );
    let _ = writeln!(
        out,
        "def __kayo_fn_{gn}_parse_str (_src : String) : KayoRes (Option {ast}) := KayoRes.ok Option.none\n"
    );
}

fn emit_parse_bp_lean(out: &mut String, g: &CoreGrammar, _max_lvl: u32) {
    let gn = &g.name;
    let ast = &g.ast_ty;
    let _ = writeln!(
        out,
        "def __kayo_parse_bp_{gn} : Nat → List String → Nat → Option ({ast} × List String)\n  | 0, _, _ => Option.none\n  | fuel + 1, toks, minBp =>\n    match __kayo_parse_pre_{gn} fuel toks with\n    | Option.none => Option.none\n    | Option.some (lhs, rest) => __kayo_parse_inf_{gn} fuel lhs rest minBp\n"
    );
}

fn emit_parse_infix_lean(out: &mut String, g: &CoreGrammar, max_lvl: u32) {
    let gn = &g.name;
    let ast = &g.ast_ty;
    let infix_rules: Vec<&CoreGrammarRule> = g
        .rules
        .iter()
        .filter(|r| {
            matches!(
                r.items.as_slice(),
                [GrammarItem::NonTerm(_), GrammarItem::Lit(_), GrammarItem::NonTerm(_)]
            )
        })
        .collect();
    let _ = writeln!(
        out,
        "def __kayo_parse_inf_{gn} : Nat → {ast} → List String → Nat → Option ({ast} × List String)\n  | 0, lhs, toks, _ => Option.some (lhs, toks)\n  | _, lhs, [], _ => Option.some (lhs, [])\n  | fuel + 1, lhs, tok :: rest, minBp =>"
    );
    if infix_rules.is_empty() {
        out.push_str("    Option.some (lhs, tok :: rest)\n\n");
        return;
    }
    let mut seen_ops = BTreeSet::new();
    let mut first = true;
    for r in &infix_rules {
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
            let kw = if first { "if" } else { "else if" };
            first = false;
            let ctor = lean_grammar_ctor(&r.rhs, &["lhs", "rhs"]);
            let _ = writeln!(
                out,
                "    {kw} tok == {} && {l_bp} >= minBp then\n      match __kayo_parse_bp_{gn} fuel rest {r_bp} with\n      | Option.some (rhs, rest2) => __kayo_parse_inf_{gn} fuel {ctor} rest2 minBp\n      | Option.none => Option.none",
                lean_str_lit(op)
            );
        }
    }
    out.push_str("    else Option.some (lhs, tok :: rest)\n\n");
}

fn emit_parse_prefix_lean(out: &mut String, g: &CoreGrammar, max_lvl: u32, res_list: &[String]) {
    let gn = &g.name;
    let ast = &g.ast_ty;
    let _ = writeln!(
        out,
        "def __kayo_parse_pre_{gn} : Nat → List String → Option ({ast} × List String)\n  | 0, _ => Option.none\n  | _, [] => Option.none\n  | fuel + 1, tok :: rest =>"
    );
    let _ = writeln!(out, "    let r : Option ({ast} × List String) := Option.none");

    // Try candidate prefix rules linearly in priority order (O(N) code size, lazy short-circuit):
    // 1. Bracket rules
    for r in &g.rules {
        if let [GrammarItem::Lit(open), GrammarItem::NonTerm(_), GrammarItem::Lit(close)] =
            r.items.as_slice()
            && matches!(r.rhs, GrammarRhs::BracketVar(_))
        {
            let _ = writeln!(
                out,
                "    let r := match r with | Option.some v => Option.some v | Option.none => if tok == {} then match __kayo_parse_bp_{gn} fuel rest 0 with | Option.some (a, ctok :: rest2) => if ctok == {} then Option.some (a, rest2) else Option.none | _ => Option.none else Option.none",
                lean_str_lit(open),
                lean_str_lit(close)
            );
        }
    }
    // 2. Prefix unary rules
    for r in &g.rules {
        if let [GrammarItem::Lit(op), GrammarItem::NonTerm(_)] = r.items.as_slice() {
            let lvl = u32::try_from(r.level).unwrap_or(1);
            let bp = max_lvl.saturating_sub(lvl).saturating_mul(2) + 1;
            let ctor = lean_grammar_ctor(&r.rhs, &["a"]);
            let _ = writeln!(
                out,
                "    let r := match r with | Option.some v => Option.some v | Option.none => if tok == {} then match __kayo_parse_bp_{gn} fuel rest {bp} with | Option.some (a, rest2) => Option.some ({ctor}, rest2) | Option.none => Option.none else Option.none",
                lean_str_lit(op)
            );
        }
    }
    // 3. General N-item keyword-led statement/rule forms (e.g. `"rule" lhs "=>" rhs ";" => ...`)
    for r in &g.rules {
        if r.items.len() >= 3
            && let Some(GrammarItem::Lit(lead)) = r.items.first()
            && !matches!(r.rhs, GrammarRhs::BracketVar(_))
            && r.items[1..]
                .iter()
                .all(|it| matches!(it, GrammarItem::Lit(_) | GrammarItem::NonTerm(_)))
        {
            let body = emit_lean_kw_seq_rule(gn, r);
            let _ = writeln!(
                out,
                "    let r := match r with | Option.some v => Option.some v | Option.none => if tok == {} then {body} else Option.none",
                lean_str_lit(lead)
            );
        }
    }
    // 4. Token-capture atoms
    for r in &g.rules {
        if let [GrammarItem::TokCap { tok_name, .. }] = r.items.as_slice()
            && let Some(spec) = g.tokens.iter().find(|t| t.name == *tok_name)
        {
            let res_chk = if res_list.is_empty() {
                String::new()
            } else {
                format!(" && !([{}] : List String).contains tok", res_list.join(", "))
            };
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
            let branch = if is_int {
                let ctor = lean_grammar_ctor(&r.rhs, &["v"]);
                format!("(match kayoParseIntTok tok with | Option.some v => Option.some ({ctor}, rest) | Option.none => Option.none)")
            } else {
                let ctor = lean_grammar_ctor(&r.rhs, &["tok"]);
                format!("Option.some ({ctor}, rest)")
            };
            let _ = writeln!(
                out,
                "    let r := match r with | Option.some v => Option.some v | Option.none => if __kayo_tok_match_{gn} {} tok{res_chk} then {branch} else Option.none",
                lean_str_lit(&spec.pattern)
            );
        }
    }
    // 5. Unit keyword atoms
    for r in &g.rules {
        if let [GrammarItem::Lit(lit)] = r.items.as_slice() {
            let ctor = lean_grammar_ctor(&r.rhs, &[]);
            let _ = writeln!(
                out,
                "    let r := match r with | Option.some v => Option.some v | Option.none => if tok == {} then Option.some ({ctor}, rest) else Option.none",
                lean_str_lit(lit)
            );
        }
    }
    out.push_str("    r\n\n");
}

fn emit_lean_kw_seq_rule(gn: &str, r: &CoreGrammarRule) -> String {
    let mut nt_vars = Vec::new();
    let mut steps: Vec<(usize, &GrammarItem, Option<String>)> = Vec::new();
    for (idx, item) in r.items[1..].iter().enumerate() {
        let nt_v = if matches!(item, GrammarItem::NonTerm(_)) {
            let v = format!("__nt{idx}");
            nt_vars.push(v.clone());
            Some(v)
        } else {
            None
        };
        steps.push((idx, item, nt_v));
    }
    let nt_refs: Vec<&str> = nt_vars.iter().map(String::as_str).collect();
    let ctor = lean_grammar_ctor(&r.rhs, &nt_refs);
    let final_rest = if steps.is_empty() {
        "rest".to_owned()
    } else {
        format!("__rs{}", steps.len() - 1)
    };
    let mut acc = format!("Option.some ({ctor}, {final_rest})");
    for (idx, item, nt_v) in steps.into_iter().rev() {
        let cur_rest = if idx == 0 {
            "rest".to_owned()
        } else {
            format!("__rs{}", idx - 1)
        };
        let next_rest = format!("__rs{idx}");
        match item {
            GrammarItem::Lit(lit) => {
                acc = format!(
                    "(match {cur_rest} with | __m{idx} :: {next_rest} => if __m{idx} == {} then {acc} else Option.none | [] => Option.none)",
                    lean_str_lit(lit)
                );
            }
            GrammarItem::NonTerm(_) => {
                let v = nt_v.as_deref().unwrap_or("__nt");
                acc = format!(
                    "(match __kayo_parse_bp_{gn} fuel {cur_rest} 0 with | Option.some ({v}, {next_rest}) => {acc} | Option.none => Option.none)"
                );
            }
            GrammarItem::TokCap { .. } | GrammarItem::TypedNonTerm { .. } => {}
        }
    }
    acc
}

fn lean_grammar_ctor(rhs: &GrammarRhs, args: &[&str]) -> String {
    match rhs {
        GrammarRhs::Ctor { enum_name, variant, .. } => {
            if args.is_empty() {
                format!("{enum_name}.{variant}")
            } else {
                format!("({enum_name}.{variant} {})", args.join(" "))
            }
        }
        GrammarRhs::UnitCtor { enum_name, variant } => format!("{enum_name}.{variant}"),
        GrammarRhs::BracketVar(_) => args.first().copied().unwrap_or("()").to_owned(),
    }
}
