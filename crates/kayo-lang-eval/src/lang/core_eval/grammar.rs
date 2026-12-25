#![forbid(unsafe_code)]
//! Embedded `grammar` LALR(1) parsing, fallback parser, and syntax highlighting for `core_eval`.

use super::{EvalFlow, Val, World};
use crate::lang::core_ir::{CoreGrammar, CoreTokenSpec, GrammarRhs};
use crate::lang::grammar_lr::{
    CfgAction, CfgTerm, LrAction, LrTable, cached_lalr1_table, scan_next_token_context_aware,
};
use std::sync::Arc;

pub(super) fn grammar_parse_str(g: &CoreGrammar, src: &str, w: &World<'_>) -> EvalFlow {
    let parsed = if let Some(mname) = g.scanner_machine() {
        super::grammar_ddg::parse_scanner_grammar_str(g, mname, src, w)
    } else if g.is_data_dependent() {
        match super::grammar_ddg::parse_ddg_str(g, src, w) {
            Ok(p) => p,
            Err(reason) => return EvalFlow::Incomplete(reason),
        }
    } else {
        parse_str_lr_context_aware(g, src, w)
    };
    EvalFlow::Ok(parsed.map_or(Val::None, |v| Val::Some(Box::new(v))))
}

pub(super) fn grammar_parse(g: &CoreGrammar, toks: &[Val], w: &World<'_>) -> EvalFlow {
    if g.scanner_machine().is_some() {
        let parsed = super::grammar_ddg::parse_val_tokens_lr(g, toks, w);
        return EvalFlow::Ok(parsed.map_or(Val::None, |v| Val::Some(Box::new(v))));
    }
    let strs: Option<Vec<&str>> = toks
        .iter()
        .map(|v| match v {
            Val::Str(s) => Some(s.as_str()),
            _ => None,
        })
        .collect();
    let Some(strs) = strs else {
        return EvalFlow::Ok(Val::None);
    };
    if g.is_data_dependent() {
        let owned: Vec<String> = strs.into_iter().map(str::to_owned).collect();
        let parsed = match super::grammar_ddg::parse_ddg_tokens(g, &owned, w) {
            Ok(p) => p,
            Err(reason) => return EvalFlow::Incomplete(reason),
        };
        return EvalFlow::Ok(parsed.map_or(Val::None, |v| Val::Some(Box::new(v))));
    }
    let parsed = parse_tokens_lr(g, &strs, w);
    EvalFlow::Ok(parsed.map_or(Val::None, |v| Val::Some(Box::new(v))))
}

pub(super) fn get_or_build_lr_table(g: &CoreGrammar, w: &World<'_>) -> Arc<LrTable> {
    if let Some(existing) = w.lr_tables.borrow().get(&g.name) {
        return Arc::clone(existing);
    }
    let table = cached_lalr1_table(g);
    w.lr_tables
        .borrow_mut()
        .insert(g.name.clone(), Arc::clone(&table));
    table
}

pub(super) fn classify_lr_token(
    g: &CoreGrammar,
    table: &LrTable,
    state: usize,
    tok: &str,
) -> Option<(usize, Val)> {
    let state_acts = &table.actions[state];
    // 1. Prefer exact literal terminal when active in the current LR state.
    if let Some(&tid) = table.cfg.lit_to_term.get(tok)
        && state_acts.contains_key(&tid)
    {
        return Some((tid, Val::str(tok)));
    }
    // 2. Try declared lexical tokens in declaration order (contextual keywords allowed when
    //    their literal terminal is NOT active in the current LR state!).
    let lit_exists = table.cfg.lit_to_term.contains_key(tok);
    for spec in &g.tokens {
        if spec.is_skip {
            continue;
        }
        let Some(&tid) = table.cfg.tok_to_term.get(&spec.name) else {
            continue;
        };
        if !state_acts.contains_key(&tid) {
            continue;
        }
        if let Some(val) = match_token_spec_contextual(
            g,
            spec,
            tok,
            lit_exists && state_acts.contains_key(&table.cfg.lit_to_term[tok]),
        ) {
            return Some((tid, val));
        }
    }
    None
}

pub(super) fn match_token_spec_contextual(
    g: &CoreGrammar,
    spec: &CoreTokenSpec,
    tok: &str,
    block_ident_lit: bool,
) -> Option<Val> {
    if block_ident_lit {
        return None;
    }
    let matched = g
        .token_dfas
        .get(&spec.name)
        .map_or_else(
            || crate::lang::grammar_lr::match_token_prefix(spec, tok) == Some(tok.len()),
            |dfa| dfa.matches_exact(tok),
        );
    if !matched {
        return None;
    }
    crate::lang::grammar_lr::parse_token_val_for_type(&spec.ty, tok)
}

fn token_val_for_term(g: &CoreGrammar, table: &LrTable, tid: usize, text: &str) -> Option<Val> {
    match &table.cfg.terms[tid] {
        CfgTerm::Eof => Some(Val::Unit),
        CfgTerm::Lit(_) => Some(Val::str(text)),
        CfgTerm::Tok(tname) => {
            if let Some(spec) = g.tokens.iter().find(|t| t.name == *tname) {
                return match_token_spec_contextual(g, spec, text, false);
            }
            Some(Val::str(text))
        }
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "context-aware LR(1) shift/reduce loop with exact lexer-boundary and negative-parse coverage marks"
)]
pub(super) fn parse_str_lr_context_aware(g: &CoreGrammar, src: &str, w: &World<'_>) -> Option<Val> {
    let table = get_or_build_lr_table(g, w);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<Val> = Vec::new();
    let mut byte_pos = 0usize;
    let mut prev_tok: Option<String> = None;

    loop {
        let state = *state_stack.last()?;
        let Some((lookahead_tid, lookahead_text, tok_start, next_byte_pos)) =
            scan_next_token_context_aware(g, &table, state, src, byte_pos)
        else {
            if let Some(rc) = &w.rich_cov {
                let (trivia_end, fail_pos) =
                    match crate::lang::cst_runtime::grammar_skip_trivia_offset(g, src, byte_pos) {
                        Ok(after) => (after, after),
                        Err(fp) => (fp, fp),
                    };
                if trivia_end > byte_pos
                    && let Some(trivia) = src.get(byte_pos..trivia_end)
                {
                    let mut cov = rc.borrow_mut();
                    for bkey in
                        crate::lang::cst_runtime::grammar_detect_ws_comment_overlaps(g, trivia)
                    {
                        cov.record_lexer_boundary(bkey);
                    }
                }
                let mut recorded_prefix = false;
                if let Some(rest) = src.get(fail_pos..) {
                    let prefixes =
                        crate::lang::cst_runtime::grammar_classify_lex_prefix(g, state, rest);
                    if !prefixes.is_empty() {
                        let mut cov = rc.borrow_mut();
                        for tok_name in prefixes {
                            cov.record_grammar_negative(format!("lex_prefix::{}::{tok_name}", g.name));
                        }
                        recorded_prefix = true;
                    }
                }
                if !recorded_prefix
                    && let Some(nt) =
                        crate::lang::cst_runtime::grammar_lr_error_nt_class(g, state)
                {
                    rc.borrow_mut()
                        .record_grammar_negative(format!("lr_error::{}::{nt}", g.name));
                }
            }
            return None;
        };
        if let Some(rc) = &w.rich_cov
            && tok_start > byte_pos
            && let Some(trivia) = src.get(byte_pos..tok_start)
        {
            let mut cov = rc.borrow_mut();
            for bkey in crate::lang::cst_runtime::grammar_detect_ws_comment_overlaps(g, trivia) {
                cov.record_lexer_boundary(bkey);
            }
        }

        let Some(act) = table.actions[state].get(&lookahead_tid).copied() else {
            if let Some(rc) = &w.rich_cov
                && let Some(nt) = crate::lang::cst_runtime::grammar_lr_error_nt_class(g, state)
            {
                rc.borrow_mut()
                    .record_grammar_negative(format!("lr_error::{}::{nt}", g.name));
            }
            return None;
        };
        match act {
            LrAction::Shift(next_state) => {
                if let Some(rc) = &w.rich_cov
                    && let Some(prev) = &prev_tok
                    && !lookahead_text.is_empty()
                    && let Some(hkey) = crate::lang::cst_runtime::grammar_detect_merge_hazard_boundary(
                        g,
                        prev,
                        &lookahead_text,
                    )
                {
                    rc.borrow_mut().record_lexer_boundary(hkey);
                }
                let tok_val = token_val_for_term(g, &table, lookahead_tid, &lookahead_text)?;
                if !lookahead_text.is_empty() {
                    prev_tok = Some(lookahead_text);
                }
                state_stack.push(next_state);
                val_stack.push(tok_val);
                byte_pos = next_byte_pos;
            }
            LrAction::Reduce(prod_idx) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || val_stack.len() < pop_n {
                    return None;
                }
                let start = val_stack.len() - pop_n;
                let children: Vec<Val> = val_stack.drain(start..).collect();
                state_stack.truncate(state_stack.len() - pop_n);
                let reduced = reduce_lr_prod(g, prod, children, w)?;
                if matches!(prod.action, CfgAction::Accept) {
                    return Some(reduced);
                }
                let top_state = *state_stack.last()?;
                let next_state = *table.gotos[top_state].get(&prod.lhs)?;
                state_stack.push(next_state);
                val_stack.push(reduced);
            }
            LrAction::Accept => return val_stack.pop(),
            LrAction::NonAssocError => {
                if let Some(rc) = &w.rich_cov
                    && let Some(key) =
                        crate::lang::cst_runtime::grammar_non_assoc_key_at(g, state, lookahead_tid)
                {
                    rc.borrow_mut()
                        .record_grammar_negative(format!("lr_non_assoc::{}::{key}", g.name));
                }
                return None;
            }
        }
    }
}

pub(super) fn reduce_lr_prod(
    g: &CoreGrammar,
    prod: &crate::lang::grammar_lr::CfgProd,
    children: Vec<Val>,
    w: &World<'_>,
) -> Option<Val> {
    Some(match &prod.action {
        CfgAction::Accept => return children.into_iter().next(),
        CfgAction::OptNone => Val::None,
        CfgAction::OptSome => Val::Some(Box::new(children.into_iter().next()?)),
        CfgAction::ListEmpty => Val::List(crate::lang::val::ListVal::default()),
        CfgAction::ListSingle => Val::List(vec![children.into_iter().next()?].into()),
        CfgAction::ListPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            xs.push(it.next()?);
            Val::List(xs)
        }
        CfgAction::ListSepPush => {
            let mut it = children.into_iter();
            let Val::List(mut xs) = it.next()? else {
                return None;
            };
            let _sep = it.next()?;
            xs.push(it.next()?);
            Val::List(xs)
        }
        CfgAction::PassThrough => children.into_iter().next()?,
        CfgAction::UserRule { rhs, arg_slots } => {
            let prod_key = format!("grammar::{}::{}", g.name, prod.label);
            *w.grammar_hits.borrow_mut().entry(prod_key).or_default() += 1;
            match rhs {
                GrammarRhs::BracketVar(_) => {
                    let slot = *arg_slots.first()?;
                    children.get(slot)?.clone()
                }
                GrammarRhs::UnitCtor { enum_name, variant } => {
                    if let Some(rc) = &w.rich_cov {
                        let parent_key = format!("{}::{enum_name}::{variant}", g.name);
                        rc.borrow_mut().record_grammar_parse(&parent_key);
                    }
                    Val::ctor(enum_name.clone(), variant.clone(), Vec::new())
                }
                GrammarRhs::Ctor {
                    enum_name, variant, ..
                } => {
                    let args: Vec<Val> = arg_slots
                        .iter()
                        .filter_map(|&slot| children.get(slot).cloned())
                        .collect();
                    if let Some(rc) = &w.rich_cov {
                        let parent_key = format!("{}::{enum_name}::{variant}", g.name);
                        let mut cov = rc.borrow_mut();
                        cov.record_grammar_parse(&parent_key);
                        for (&rhs_idx, arg) in arg_slots.iter().zip(&args) {
                            let nt_slot = matches!(
                                prod.rhs.get(rhs_idx),
                                Some(crate::lang::grammar_lr::CfgSym::NonTerm(_))
                            )
                            .then(|| {
                                prod.rhs[..rhs_idx]
                                    .iter()
                                    .filter(|sym| {
                                        matches!(sym, crate::lang::grammar_lr::CfgSym::NonTerm(_))
                                    })
                                    .count()
                            });
                            let mut record_child = |ce: &str, cv: &str| {
                                let child_key = format!("{}::{ce}::{cv}", g.name);
                                cov.record_syntax_path(parent_key.clone(), child_key.clone());
                                if let Some(slot) = nt_slot {
                                    cov.record_syntax_slot(parent_key.clone(), slot, child_key);
                                }
                            };
                            match arg {
                                Val::Ctor(_) | Val::CtorStruct(_) => {
                                    if let Some((ce, cv)) = arg.variant_path() {
                                        record_child(ce, cv);
                                    }
                                }
                                Val::Some(inner) => {
                                    if let Some((ce, cv)) = inner.variant_path() {
                                        record_child(ce, cv);
                                    }
                                }
                                Val::List(vs) => {
                                    for v in vs {
                                        if let Some((ce, cv)) = v.variant_path() {
                                            record_child(ce, cv);
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    Val::ctor(enum_name.clone(), variant.clone(), args)
                }
            }
        }
    })
}

#[expect(
    clippy::too_many_lines,
    reason = "token-list LR(1) shift/reduce loop with exact nullable-token and negative-parse coverage marks"
)]
pub(super) fn parse_tokens_lr(g: &CoreGrammar, toks: &[&str], w: &World<'_>) -> Option<Val> {
    let table = get_or_build_lr_table(g, w);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<Val> = Vec::new();
    let mut owned_toks: Vec<String> = toks.iter().map(|s| (*s).to_owned()).collect();
    let mut pos = 0usize;

    loop {
        let state = *state_stack.last()?;
        let (lookahead_tid, lookahead_val) = if pos < owned_toks.len() {
            if let Some(pair) = classify_lr_token(g, &table, state, &owned_toks[pos]) {
                pair
            } else {
                // Record nullable-token empty boundary when `""` is rejected by a nullable token DFA.
                if owned_toks[pos].is_empty()
                    && let Some(rc) = &w.rich_cov
                {
                    let state_acts = &table.actions[state];
                    for spec in &g.tokens {
                        if !spec.is_skip
                            && let Some(&tid) = table.cfg.tok_to_term.get(&spec.name)
                            && state_acts.contains_key(&tid)
                            && g.token_dfas.get(&spec.name).is_some_and(|dfa| {
                                dfa.states
                                    .get(dfa.start as usize)
                                    .is_some_and(|st| st.accept)
                            })
                        {
                            rc.borrow_mut().record_lexer_boundary(format!(
                                "tok_boundary::{}::{}::nullable_empty",
                                g.name, spec.name
                            ));
                        }
                    }
                }
                // `grammar.parse_split`: split at the longest proper prefix `classify_lr_token` accepts.
                let cur = owned_toks[pos].clone();
                let mut split_hit = None;
                for split_at in (1..cur.len()).rev() {
                    if !cur.is_char_boundary(split_at) {
                        continue;
                    }
                    let prefix = &cur[..split_at];
                    if let Some(pair) = classify_lr_token(g, &table, state, prefix) {
                        let rest = cur[split_at..].to_owned();
                        prefix.clone_into(&mut owned_toks[pos]);
                        owned_toks.insert(pos + 1, rest);
                        split_hit = Some(pair);
                        break;
                    }
                }
                if let Some(pair) = split_hit {
                    pair
                } else {
                    if let Some(rc) = &w.rich_cov {
                        let prefixes =
                            crate::lang::cst_runtime::grammar_classify_lex_prefix(g, state, &cur);
                        if !prefixes.is_empty() {
                            let mut cov = rc.borrow_mut();
                            for tok_name in prefixes {
                                cov.record_grammar_negative(format!(
                                    "lex_prefix::{}::{tok_name}",
                                    g.name
                                ));
                            }
                        } else if let Some(nt) =
                            crate::lang::cst_runtime::grammar_lr_error_nt_class(g, state)
                        {
                            rc.borrow_mut()
                                .record_grammar_negative(format!("lr_error::{}::{nt}", g.name));
                        }
                    }
                    return None;
                }
            }
        } else {
            (0usize, Val::Unit)
        };

        let Some(act) = table.actions[state].get(&lookahead_tid).copied() else {
            if let Some(rc) = &w.rich_cov
                && let Some(nt) = crate::lang::cst_runtime::grammar_lr_error_nt_class(g, state)
            {
                rc.borrow_mut()
                    .record_grammar_negative(format!("lr_error::{}::{nt}", g.name));
            }
            return None;
        };
        match act {
            LrAction::Shift(next_state) => {
                state_stack.push(next_state);
                val_stack.push(lookahead_val);
                pos += 1;
            }
            LrAction::Reduce(prod_idx) => {
                let prod = &table.cfg.prods[prod_idx];
                let pop_n = prod.rhs.len();
                if state_stack.len() <= pop_n || val_stack.len() < pop_n {
                    return None;
                }
                let start = val_stack.len() - pop_n;
                let children: Vec<Val> = val_stack.drain(start..).collect();
                state_stack.truncate(state_stack.len() - pop_n);
                let reduced = reduce_lr_prod(g, prod, children, w)?;
                if matches!(prod.action, CfgAction::Accept) {
                    return Some(reduced);
                }
                let top_state = *state_stack.last()?;
                let next_state = *table.gotos[top_state].get(&prod.lhs)?;
                state_stack.push(next_state);
                val_stack.push(reduced);
            }
            LrAction::Accept => {
                return val_stack.pop();
            }
            LrAction::NonAssocError => {
                if let Some(rc) = &w.rich_cov
                    && let Some(key) =
                        crate::lang::cst_runtime::grammar_non_assoc_key_at(g, state, lookahead_tid)
                {
                    rc.borrow_mut()
                        .record_grammar_negative(format!("lr_non_assoc::{}::{key}", g.name));
                }
                return None;
            }
        }
    }
}

pub(super) fn grammar_highlight(g: &CoreGrammar, toks: &[Val]) -> Vec<Val> {
    let lit_classes = crate::lang::cst::GrammarLiteralClasses::from_grammar(g);
    toks.iter()
        .filter_map(|v| match v {
            Val::Str(s) => {
                let scope = classify_token_with_classes(g, &lit_classes, s);
                Some(Val::Tuple(
                    Box::new(v.clone()),
                    Box::new(Val::str(scope)),
                ))
            }
            _ => None,
        })
        .collect()
}

fn classify_token_with_classes(
    g: &CoreGrammar,
    lit_classes: &crate::lang::cst::GrammarLiteralClasses,
    tok: &str,
) -> String {
    if let Some(cls) = lit_classes.classify(tok) {
        return cls.to_owned();
    }
    for spec in &g.tokens {
        if spec.is_skip {
            continue;
        }
        let matched = if let Some(dfa) = g.token_dfas.get(&spec.name) {
            dfa.matches_exact(tok)
        } else {
            crate::lang::grammar_lr::token_matches_spec(spec, tok)
        };
        if matched {
            return if spec.scope.is_empty() {
                "token".to_owned()
            } else {
                spec.scope.clone()
            };
        }
    }
    "unknown".to_owned()
}

#[cfg(test)]
mod tests {
    use crate::lang::eval_spec;

    #[test]
    fn grammar_eval_honors_skip_tokens_for_double_slash_operator() {
        let src = r#"
tokens FloorLex {
    #[skip] Ws  = "[ \t\r\n]+",
            Num : Int = "[0-9]+",
}

enum DivExpr {
    Lit(Int),
    FloorDiv(DivExpr, DivExpr),
}

grammar FloorGrammar : FloorLex <-> DivExpr {
    Num(n)     <-> DivExpr::Lit(n);
    a "//" b   <-> DivExpr::FloorDiv(a, b);

    precedence {
        left DivExpr::FloorDiv;
    }
}

test floor_div {
    FloorGrammar_parse_str("10 // 3")
}
"#;
        let out = eval_spec(src).expect("grammar with // operator should evaluate");
        assert!(
            matches!(
                out,
                crate::lang::core_eval::EvalOutcome::Finished(ref val)
                    if format!("{val:?}").contains("FloorDiv")
            ),
            "expected FloorDiv parse result, got {out:?}"
        );
    }

    #[test]
    fn token_list_split_takes_the_longest_classifying_prefix() {
        const SRC: &str = r#"
tokens SplitLex { Num: Int = "[0-9]+", }
enum SplitExpr { Lit(Int), Imp(SplitExpr, SplitExpr), Eq(SplitExpr, SplitExpr) }
grammar SplitLang: SplitLex <-> SplitExpr {
    a "==>" b <-> SplitExpr::Imp(a, b);
    a "==" b <-> SplitExpr::Eq(a, b);
    Num(n) <-> SplitExpr::Lit(n);
    precedence { left SplitExpr::Eq; left SplitExpr::Imp; }
}
tokens PairLex { N: U8 = "[0-9]+", }
enum Pair { Two(U8, U8) }
grammar PairLang: PairLex <-> Pair { N(a) N(b) <-> Pair::Two(a, b); }
"#;
        for (call, want) in [
            (
                r#"SplitLang_parse(["1", "==>2"])"#,
                "Option::Some(SplitExpr::Imp(SplitExpr::Lit(1), SplitExpr::Lit(2)))",
            ),
            (
                r#"SplitLang_parse(["1==>2"])"#,
                "Option::Some(SplitExpr::Imp(SplitExpr::Lit(1), SplitExpr::Lit(2)))",
            ),
            (
                r#"SplitLang_parse(["1==2==>3"])"#,
                "Option::Some(SplitExpr::Imp(SplitExpr::Eq(SplitExpr::Lit(1), SplitExpr::Lit(2)), SplitExpr::Lit(3)))",
            ),
            (r#"SplitLang_parse(["12"])"#, "Option::Some(SplitExpr::Lit(12))"),
            (r#"SplitLang_parse(["12x"])"#, "Option::None"),
            (r#"SplitLang_parse(["x1"])"#, "Option::None"),
            (r#"SplitLang_parse([""])"#, "Option::None"),
            (r#"PairLang_parse(["300"])"#, "Option::Some(Pair::Two(30, 0))"),
        ] {
            let out = eval_spec(&format!("{SRC}\ntest t {{ {call} == {want} }}"));
            assert!(
                matches!(
                    out,
                    Ok(crate::lang::core_eval::EvalOutcome::Finished(
                        crate::lang::val::Val::Bool(true)
                    ))
                ),
                "{call}: {out:?}"
            );
        }
    }
}
