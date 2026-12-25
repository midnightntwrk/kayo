#![forbid(unsafe_code)]
//! Tier B World-1 scanner-backed `LR(1)` driver and Tier C memoized data-dependent
//! parser & bidirectional unparser over `Str` and `Bytes`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::expr;
use super::grammar::{get_or_build_lr_table, match_token_spec_contextual, reduce_lr_prod};
use super::machine::{init_machine_state, try_auto_rules};
use super::{Env, EvalFlow, StepFlow, Val, World};
use crate::lang::val::{CtorVal, StepVal};
use crate::lang::core_ir::{
    BinOp, ByteReadKind, Expr, GrammarItem, GrammarRepeat, GrammarRhs, TypeExpr,
};
use crate::lang::core_ir::{
    CoreGrammar, CoreGrammarRule, CoreMachine, CoreNonTerm, FnDecl, IntWidth,
};
use crate::lang::grammar_lr::{
    CfgAction, LrAction, format_rule_label, match_token_prefix, try_skip_grammar_trivia_for_grammar,
};
use crate::lang::val::ListVal;

fn eval_expr(e: &Expr, w: &World<'_>, env: &mut Env) -> EvalFlow {
    w.observe_grammar_fault(expr::eval_expr(e, w, env))
}

fn eval_call_fn(f: &FnDecl, args: Vec<Val>, env: &Env, w: &World<'_>) -> EvalFlow {
    w.observe_grammar_fault(expr::eval_call_fn(f, args, env, w))
}

// =============================================================================
// Tier B: World-1 Scanner Machine + Static LR(1) Driver
// =============================================================================

/// Execute a pure World-1 scanner `machine` (`tapes { src: Str, ..., tokens: List<Tok> }`
/// and `states { ..., terminal Eof }`, no `emits`) on `src`, returning the accumulated
/// `tokens` list iff the scanner reaches `terminal Eof` (fail-closed on any stuck state!).
pub(super) fn run_world1_scanner(mname: &str, src: &str, w: &World<'_>) -> Option<Vec<Val>> {
    let m = *w.machines.get(mname)?;
    let (mut cur_tapes, mut cur_st) = init_scanner_step(m, src, w);
    for _ in 0..=w.limits.machine_steps {
        let state_variant = cur_st.variant_path().map(|(_, v)| v);
        if state_variant == Some("Eof") {
            return match cur_tapes.get("tokens") {
                Some(Val::List(ts)) => Some(ts.to_vec()),
                _ => None,
            };
        }
        // Autonomous scanning step (fail-closed: getting stuck in a non-Eof state returns `None`)
        match try_auto_rules(m, &cur_tapes, &cur_st, w) {
            StepFlow::Stepped(sr) => {
                cur_tapes = sr.tapes;
                cur_st = sr.state;
            }
            StepFlow::Stuck => return None,
            StepFlow::Refused(r) => {
                w.observe_grammar_fault(EvalFlow::Refused(r));
                return None;
            }
            StepFlow::Incomplete(r) => {
                w.observe_grammar_fault(EvalFlow::Incomplete(r));
                return None;
            }
            StepFlow::SoundnessFault(r) => {
                w.observe_grammar_fault(EvalFlow::SoundnessFault(r));
                return None;
            }
        }
    }
    w.observe_grammar_fault(EvalFlow::Incomplete(w.limits.fuel_exhausted_reason()));
    None
}

fn init_scanner_step(m: &CoreMachine, src: &str, w: &World<'_>) -> (BTreeMap<String, Val>, Val) {
    // 1. Prefer explicit `<Scanner>_init(src: Str) -> <Scanner>` helper if declared
    let init_fn_name = format!("{}_init", m.name);
    if let Some(&f) = w.fns.get(&init_fn_name)
        && let EvalFlow::Ok(v) = eval_call_fn(f, vec![Val::str(src)], &Env::new(), w)
    {
        let last = match v {
            Val::List(steps) => steps.into_iter().last(),
            step @ Val::Step(_) => Some(step),
            _ => None,
        };
        if let Some(Val::Step(step)) = last {
            let StepVal { tapes, state, .. } = Arc::unwrap_or_clone(step);
            return (tapes, state);
        }
    }

    // 2. Clean default initialization from `m.tapes`
    let mut tapes = BTreeMap::new();
    for t in &m.tapes {
        let val = if t.name == "src" && matches!(t.ty, TypeExpr::Str) {
            Val::str(src)
        } else if t.name == "indents"
            && let TypeExpr::List(item) = &t.ty
        {
            Val::List(vec![default_tape_val(item)].into())
        } else if t.name == "at_bol" && matches!(t.ty, TypeExpr::Bool) {
            Val::Bool(true)
        } else {
            default_tape_val(&t.ty)
        };
        tapes.insert(t.name.clone(), val);
    }
    (tapes, init_machine_state(m, &w.program.machines))
}

fn default_tape_val(ty: &TypeExpr) -> Val {
    match ty {
        TypeExpr::Bool => Val::Bool(false),
        TypeExpr::U8 | TypeExpr::U16 | TypeExpr::U32 | TypeExpr::U64 | TypeExpr::I64 => {
            Val::Int(IntWidth::from_type(ty), 0)
        }
        TypeExpr::Int => Val::Z(0.into()),
        TypeExpr::Str => Val::str(String::new()),
        TypeExpr::Bytes => Val::Bytes(Arc::new(Vec::new())),
        TypeExpr::List(_) => Val::List(ListVal::default()),
        TypeExpr::Map(_, _) => Val::Map(Arc::new(BTreeMap::new())),
        TypeExpr::Option(_) => Val::None,
        _ => Val::Unit,
    }
}

/// Parse `src` using a Tier B scanner-backed `LR(1)` grammar (`grammar G : MyScanner <-> Ast`).
pub(super) fn parse_scanner_grammar_str(
    g: &CoreGrammar,
    mname: &str,
    src: &str,
    w: &World<'_>,
) -> Option<Val> {
    let toks = run_world1_scanner(mname, src, w)?;
    parse_val_tokens_lr(g, &toks, w)
}

/// Execute the compiled `LALR(1)` parse table over a typed `Vec<Val>` enum token stream.
pub(super) fn parse_val_tokens_lr(g: &CoreGrammar, toks: &[Val], w: &World<'_>) -> Option<Val> {
    let table = get_or_build_lr_table(g, w);
    let mut state_stack: Vec<usize> = vec![0];
    let mut val_stack: Vec<Val> = Vec::new();
    let mut pos = 0usize;

    loop {
        let state = *state_stack.last()?;
        let (lookahead_tid, lookahead_val) = if pos < toks.len() {
            match &toks[pos] {
                Val::Ctor(cv) => {
                    let CtorVal { enum_name: en, variant: vn, args } = &**cv;
                    let key = format!("{en}::{vn}");
                    let tid = *table.cfg.tok_to_term.get(&key)?;
                    let payload = args.first().cloned().unwrap_or(Val::Unit);
                    (tid, payload)
                }
                Val::Str(s) => {
                    let tid = *table.cfg.lit_to_term.get(s.as_str())?;
                    (tid, toks[pos].clone())
                }
                _ => return None,
            }
        } else {
            (0usize, Val::Unit)
        };

        match table.actions[state].get(&lookahead_tid).copied()? {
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
            LrAction::Accept => return val_stack.pop(),
            LrAction::NonAssocError => return None,
        }
    }
}

// =============================================================================
// Tier C: Memoized Data-Dependent Grammars over `Str` and `Bytes`
// =============================================================================

#[derive(Clone, Copy)]
enum DdgInput<'a> {
    Str(&'a str),
    Tokens(&'a [String]),
    Bytes(&'a [u8]),
}

impl DdgInput<'_> {
    fn len(self) -> usize {
        match self {
            Self::Str(s) => s.len(),
            Self::Tokens(ts) => ts.len(),
            Self::Bytes(b) => b.len(),
        }
    }
}

type DdgMemoKey = (String, Vec<Val>, usize);
type DdgMemoVal = (std::rc::Rc<Vec<(Val, usize)>>, usize);
type DdgMemoMap = BTreeMap<DdgMemoKey, DdgMemoVal>;
type DdgDepthMemoKey = (String, Vec<Val>, usize, usize);
type DdgDepthMemoMap = BTreeMap<DdgDepthMemoKey, DdgMemoVal>;

const MAX_DDG_DEPTH: usize = 256;
const MAX_DDG_STEPS: usize = 500_000;

#[derive(Default)]
struct DdgLimits {
    hit_cycle: bool,
    hit_depth: bool,
    ever_hit_depth: bool,
}

struct DdgCtx<'a, 'w> {
    g: &'a CoreGrammar,
    w: &'w World<'w>,
    nt_map: BTreeMap<&'a str, &'a CoreNonTerm>,
    sym_lits: Vec<String>,
    skip_trivia: bool,
    input: DdgInput<'a>,
    memo: DdgMemoMap,
    depth_memo: DdgDepthMemoMap,
    active: BTreeSet<DdgMemoKey>,
    limits: DdgLimits,
    max_depth_seen: usize,
    depth: usize,
    steps: usize,
    aborted: Option<String>,
}

fn push_unique_parse_set(
    out: &mut Vec<(Val, usize)>,
    seen_pos: &mut BTreeSet<usize>,
    cand: (Val, usize),
) {
    if seen_pos.insert(cand.1) {
        out.push(cand);
    }
}

fn rule_direct_left_rec_var<'a>(nt: &CoreNonTerm, rule: &'a CoreGrammarRule) -> Option<&'a str> {
    match rule.items.first()? {
        GrammarItem::NonTerm(var) => Some(var.as_str()),
        GrammarItem::TypedNonTerm {
            var,
            nonterm,
            args,
            repeat: GrammarRepeat::One,
        } if nonterm == &nt.name && args.is_empty() && nt.params.is_empty() => Some(var.as_str()),
        _ => None,
    }
}

fn ddg_skips_trivia(g: &CoreGrammar) -> bool {
    if g.tokens.iter().any(|t| t.is_skip) {
        return true;
    }
    // Zero-skip grammars implicitly skip ASCII whitespace (matching Tier A
    // `try_skip_grammar_trivia_for_grammar` and self-hosted `obj_lex_str`),
    // EXCEPT character-level grammars (such as `RawStrGrammar` with `AnyChar = "."`)
    // where a non-skip token or literal explicitly matches ASCII whitespace.
    let ws_token = g.tokens.iter().any(|t| {
        !t.is_skip
            && [" ", "\t", "\n", "\r"]
                .iter()
                .any(|ws| crate::lang::grammar_lr::token_matches_spec(t, ws))
    });
    if ws_token {
        return false;
    }
    let ws_lit = g.nonterms.iter().any(|nt| {
        nt.rules.iter().any(|r| {
            r.items.iter().any(|it| match it {
                GrammarItem::Lit(lit) => lit.bytes().any(|b| b.is_ascii_whitespace()),
                GrammarItem::TypedNonTerm {
                    repeat:
                        GrammarRepeat::Sep0(s)
                        | GrammarRepeat::Sep1(s)
                        | GrammarRepeat::Sep0Trailing(s)
                        | GrammarRepeat::Sep1Trailing(s),
                    ..
                } => s.bytes().any(|b| b.is_ascii_whitespace()),
                _ => false,
            })
        })
    });
    !ws_lit
}

/// Parse `src: &str` with a Tier C data-dependent grammar (`where` guards, parameterized NTs).
///
/// # Errors
/// Returns `Err(reason)` if the nesting-depth (`256`) or step (`500_000`) budget is exhausted,
/// allowing callers to report `EvalFlow::Incomplete` rather than a truncated `None`.
pub(super) fn parse_ddg_str(
    g: &CoreGrammar,
    src: &str,
    w: &World<'_>,
) -> Result<Option<Val>, String> {
    let Some(start_nt) = g.nonterms.first() else {
        return Ok(None);
    };
    let nt_map = g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut ctx = DdgCtx {
        g,
        w,
        nt_map,
        sym_lits: crate::lang::grammar_lr::symbolic_literals(g),
        skip_trivia: ddg_skips_trivia(g),
        input: DdgInput::Str(src),
        memo: BTreeMap::new(),
        depth_memo: BTreeMap::new(),
        active: BTreeSet::new(),
        limits: DdgLimits::default(),
        max_depth_seen: 0,
        depth: 0,
        steps: 0,
        aborted: None,
    };
    let cands = ctx.parse_nt(start_nt, &[], 0);
    if let Some(reason) = ctx.aborted {
        return Err(reason);
    }
    for (val, end_pos) in cands.iter() {
        let final_pos = if ctx.skip_trivia {
            match try_skip_grammar_trivia_for_grammar(g, src, *end_pos) {
                Ok(p) => p,
                Err(_) => continue,
            }
        } else {
            *end_pos
        };
        if final_pos == src.len() {
            return Ok(Some(val.clone()));
        }
    }
    if ctx.limits.ever_hit_depth {
        return Err(format!("ddg-depth-limit:{MAX_DDG_DEPTH}"));
    }
    Ok(None)
}

/// Parse pre-lexed `toks: &[String]` with a Tier C data-dependent grammar (`where` guards, parameterized NTs).
///
/// # Errors
/// Returns `Err(reason)` if the nesting-depth or step budget is exhausted.
pub(super) fn parse_ddg_tokens(
    g: &CoreGrammar,
    toks: &[String],
    w: &World<'_>,
) -> Result<Option<Val>, String> {
    let Some(start_nt) = g.nonterms.first() else {
        return Ok(None);
    };
    let nt_map = g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut ctx = DdgCtx {
        g,
        w,
        nt_map,
        sym_lits: Vec::new(),
        skip_trivia: false,
        input: DdgInput::Tokens(toks),
        memo: BTreeMap::new(),
        depth_memo: BTreeMap::new(),
        active: BTreeSet::new(),
        limits: DdgLimits::default(),
        max_depth_seen: 0,
        depth: 0,
        steps: 0,
        aborted: None,
    };
    let cands = ctx.parse_nt(start_nt, &[], 0);
    if let Some(reason) = ctx.aborted {
        return Err(reason);
    }
    for (val, end_pos) in cands.iter() {
        if *end_pos == toks.len() {
            return Ok(Some(val.clone()));
        }
    }
    if ctx.limits.ever_hit_depth {
        return Err(format!("ddg-depth-limit:{MAX_DDG_DEPTH}"));
    }
    Ok(None)
}

/// Parse `bytes: &[u8]` with a Tier C binary wire grammar (`grammar G : Bytes <-> Ast`).
///
/// # Errors
/// Returns `Err(reason)` if the nesting-depth or step budget is exhausted.
pub(super) fn parse_ddg_bytes(
    g: &CoreGrammar,
    bytes: &[u8],
    w: &World<'_>,
) -> Result<Option<Val>, String> {
    let Some(start_nt) = g.nonterms.first() else {
        return Ok(None);
    };
    let nt_map = g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut ctx = DdgCtx {
        g,
        w,
        nt_map,
        sym_lits: Vec::new(),
        skip_trivia: false,
        input: DdgInput::Bytes(bytes),
        memo: BTreeMap::new(),
        depth_memo: BTreeMap::new(),
        active: BTreeSet::new(),
        limits: DdgLimits::default(),
        max_depth_seen: 0,
        depth: 0,
        steps: 0,
        aborted: None,
    };
    let cands = ctx.parse_nt(start_nt, &[], 0);
    if let Some(reason) = ctx.aborted {
        return Err(reason);
    }
    for (val, end_pos) in cands.iter() {
        if *end_pos == bytes.len() {
            return Ok(Some(val.clone()));
        }
    }
    if ctx.limits.ever_hit_depth {
        return Err(format!("ddg-depth-limit:{MAX_DDG_DEPTH}"));
    }
    Ok(None)
}

impl<'a> DdgCtx<'a, '_> {
    fn advance_trivia(&self, pos: usize) -> Option<usize> {
        match self.input {
            DdgInput::Str(s) if self.skip_trivia => {
                try_skip_grammar_trivia_for_grammar(self.g, s, pos).ok()
            }
            _ => Some(pos),
        }
    }

    fn match_lit_at(&self, pos: usize, lit: &str) -> Option<usize> {
        let p = self.advance_trivia(pos)?;
        match self.input {
            DdgInput::Str(s) => {
                if !s[p..].starts_with(lit) {
                    return None;
                }
                let ends_word = lit
                    .as_bytes()
                    .last()
                    .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
                let next_is_word = s
                    .as_bytes()
                    .get(p + lit.len())
                    .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_');
                if ends_word && next_is_word {
                    return None;
                }
                if self.skip_trivia
                    && self
                        .sym_lits
                        .iter()
                        .any(|other| other.len() > lit.len() && s[p..].starts_with(other.as_str()))
                {
                    return None;
                }
                Some(p + lit.len())
            }
            DdgInput::Tokens(toks) => toks.get(p).is_some_and(|t| t == lit).then_some(p + 1),
            DdgInput::Bytes(b) => {
                let lb = lit.as_bytes();
                b[p..].starts_with(lb).then_some(p + lb.len())
            }
        }
    }

    fn record_rule_hit(&self, nt: &CoreNonTerm, rule: &CoreGrammarRule) {
        let prod_key = format!(
            "grammar::{}::{}",
            self.g.name,
            format_rule_label(&nt.name, rule)
        );
        *self
            .w
            .grammar_hits
            .borrow_mut()
            .entry(prod_key)
            .or_default() += 1;
    }

    fn parse_nt(
        &mut self,
        nt: &'a CoreNonTerm,
        param_vals: &[Val],
        pos: usize,
    ) -> std::rc::Rc<Vec<(Val, usize)>> {
        if self.aborted.is_some() {
            return std::rc::Rc::new(Vec::new());
        }
        self.steps += 1;
        if self.steps > MAX_DDG_STEPS {
            self.aborted = Some(format!("ddg-step-limit:{MAX_DDG_STEPS}"));
            return std::rc::Rc::new(Vec::new());
        }
        if self.depth > MAX_DDG_DEPTH {
            self.limits.hit_depth = true;
            self.limits.ever_hit_depth = true;
            return std::rc::Rc::new(Vec::new());
        }
        let key = (nt.name.clone(), param_vals.to_vec(), pos);
        if let Some((cached, sub_depth)) = self.memo.get(&key)
            && self.depth + *sub_depth <= MAX_DDG_DEPTH
        {
            self.max_depth_seen = self.max_depth_seen.max(self.depth + *sub_depth);
            return std::rc::Rc::clone(cached);
        }
        let depth_key = (nt.name.clone(), param_vals.to_vec(), pos, self.depth);
        if let Some((cached, max_d)) = self.depth_memo.get(&depth_key) {
            self.limits.hit_depth = true;
            self.limits.ever_hit_depth = true;
            self.max_depth_seen = self.max_depth_seen.max(*max_d);
            return std::rc::Rc::clone(cached);
        }
        if !self.active.insert(key.clone()) {
            self.limits.hit_cycle = true;
            return std::rc::Rc::new(Vec::new());
        }
        let entry_depth = self.depth;
        let outer_cycle = self.limits.hit_cycle;
        let outer_depth = self.limits.hit_depth;
        let outer_max = self.max_depth_seen;
        self.limits.hit_cycle = false;
        self.limits.hit_depth = false;
        self.max_depth_seen = entry_depth;
        self.depth += 1;

        let mut base_env = Captures::new();
        for (p, v) in nt.params.iter().zip(param_vals.iter()) {
            base_env.insert(p.name.clone(), v.clone());
        }

        let mut base_rules = Vec::new();
        let mut lr_rules = Vec::new();
        for rule in &nt.rules {
            if let Some(first_var) = rule_direct_left_rec_var(nt, rule) {
                lr_rules.push((rule, first_var));
            } else {
                base_rules.push(rule);
            }
        }

        let mut base_results = Vec::new();
        let mut base_seen = BTreeSet::new();
        for rule in base_rules {
            if self.aborted.is_some() {
                break;
            }
            let hits = self.match_items(nt, param_vals, rule, 0, pos, base_env.clone());
            if !hits.is_empty() {
                self.record_rule_hit(nt, rule);
                for hit in hits {
                    push_unique_parse_set(&mut base_results, &mut base_seen, hit);
                }
            }
        }

        let results = if self.aborted.is_some() {
            Vec::new()
        } else if lr_rules.is_empty() {
            base_results
        } else {
            self.extend_left_rec_iter(nt, param_vals, &base_env, &lr_rules, base_results)
        };

        self.depth -= 1;
        self.active.remove(&key);
        let had_cycle = self.limits.hit_cycle;
        let had_depth = self.limits.hit_depth;
        let sub_depth = self.max_depth_seen.saturating_sub(entry_depth);
        let local_max = self.max_depth_seen;
        self.limits.hit_cycle = outer_cycle || had_cycle;
        self.limits.hit_depth = outer_depth || had_depth;
        self.max_depth_seen = outer_max.max(local_max);
        let results = std::rc::Rc::new(results);
        if self.aborted.is_none() && !had_cycle {
            if had_depth {
                self.depth_memo
                    .insert(depth_key, (std::rc::Rc::clone(&results), local_max));
            } else {
                self.memo
                    .insert(key, (std::rc::Rc::clone(&results), sub_depth));
            }
        }
        results
    }

    /// Iterative post-order DFS left-recursion extension: strictly advances `pos` on every step
    /// (`np > cur_pos`) with `visited_lr_pos` deduplication, so left-associative chains terminate
    /// in at most `input.len()` steps without consuming nesting depth or Rust call stack.
    fn extend_left_rec_iter(
        &mut self,
        nt: &'a CoreNonTerm,
        param_vals: &[Val],
        base_env: &Captures,
        lr_rules: &[(&'a CoreGrammarRule, &'a str)],
        seeds: Vec<(Val, usize)>,
    ) -> Vec<(Val, usize)> {
        enum LrFrame {
            Expand(Val, usize),
            Emit(Val, usize),
        }

        let mut stack: Vec<LrFrame> = seeds
            .into_iter()
            .rev()
            .map(|(v, p)| LrFrame::Expand(v, p))
            .collect();
        let mut visited_lr_pos = BTreeSet::new();
        let mut out = Vec::new();
        let mut out_seen = BTreeSet::new();

        while let Some(frame) = stack.pop() {
            if self.aborted.is_some() {
                return Vec::new();
            }
            match frame {
                LrFrame::Emit(val, pos) => {
                    push_unique_parse_set(&mut out, &mut out_seen, (val, pos));
                }
                LrFrame::Expand(cur_val, cur_pos) => {
                    if !visited_lr_pos.insert(cur_pos) {
                        continue;
                    }
                    self.steps += 1;
                    if self.steps > MAX_DDG_STEPS {
                        self.aborted = Some(format!("ddg-step-limit:{MAX_DDG_STEPS}"));
                        return Vec::new();
                    }
                    stack.push(LrFrame::Emit(cur_val.clone(), cur_pos));
                    let mut nexts = Vec::new();
                    let mut next_seen = BTreeSet::new();
                    for &(rule, first_var) in lr_rules {
                        if self.aborted.is_some() {
                            return Vec::new();
                        }
                        let mut e0 = base_env.clone();
                        e0.insert(first_var.to_owned(), cur_val.clone());
                        let hits = self.match_items(nt, param_vals, rule, 1, cur_pos, e0);
                        let mut progressed = false;
                        for (nv, np) in hits {
                            if np > cur_pos {
                                progressed = true;
                                push_unique_parse_set(&mut nexts, &mut next_seen, (nv, np));
                            }
                        }
                        if progressed {
                            self.record_rule_hit(nt, rule);
                        }
                    }
                    for (nv, np) in nexts.into_iter().rev() {
                        stack.push(LrFrame::Expand(nv, np));
                    }
                }
            }
        }
        out
    }

    fn collect_repeat_dfs(
        &mut self,
        nonterm: &str,
        eval_args: &[Val],
        sep: Option<&str>,
        seeds: Vec<(Vec<Val>, usize)>,
    ) -> Vec<(Vec<Val>, usize)> {
        enum Frame {
            Expand(Vec<Val>, usize),
            Emit(Vec<Val>, usize),
        }

        let mut stack: Vec<Frame> = seeds
            .into_iter()
            .rev()
            .map(|(vals, pos)| Frame::Expand(vals, pos))
            .collect();
        let mut visited_pos = BTreeSet::new();
        let mut emitted_pos = BTreeSet::new();
        let mut out = Vec::new();

        while let Some(frame) = stack.pop() {
            if self.aborted.is_some() {
                return Vec::new();
            }
            match frame {
                Frame::Emit(vals, pos) => {
                    if emitted_pos.insert(pos) {
                        out.push((vals, pos));
                    }
                }
                Frame::Expand(cur_vals, cur_pos) => {
                    if !visited_pos.insert(cur_pos) {
                        continue;
                    }
                    stack.push(Frame::Emit(cur_vals.clone(), cur_pos));
                    let next_start = if let Some(s) = sep {
                        self.match_lit_at(cur_pos, s)
                    } else if cur_pos < self.input.len() {
                        Some(cur_pos)
                    } else {
                        None
                    };
                    if let Some(start_pos) = next_start {
                        let mut nexts = Vec::new();
                        let mut next_seen = BTreeSet::new();
                        let matched = self.match_single_target(nonterm, eval_args, start_pos);
                        for (v, np) in matched.iter() {
                            if *np > cur_pos && next_seen.insert(*np) {
                                let mut nv = cur_vals.clone();
                                nv.push(v.clone());
                                nexts.push((nv, *np));
                            }
                        }
                        for (nv, np) in nexts.into_iter().rev() {
                            stack.push(Frame::Expand(nv, np));
                        }
                    }
                }
            }
        }
        out
    }

    #[expect(
        clippy::too_many_lines,
        reason = "backtracking item sequence matcher across all Tier C constructs"
    )]
    fn match_items(
        &mut self,
        nt: &'a CoreNonTerm,
        param_vals: &[Val],
        rule: &'a CoreGrammarRule,
        idx: usize,
        pos: usize,
        env: Captures,
    ) -> Vec<(Val, usize)> {
        if self.aborted.is_some() {
            return Vec::new();
        }
        self.steps += 1;
        if self.steps > MAX_DDG_STEPS {
            self.aborted = Some(format!("ddg-step-limit:{MAX_DDG_STEPS}"));
            return Vec::new();
        }
        if idx >= rule.items.len() {
            // Check optional trailing `where { requires ...; }` guard!
            if let Some(guard) = &rule.guard {
                match eval_expr(guard, self.w, &mut locals(rule, &env)) {
                    EvalFlow::Ok(Val::Bool(true)) => {}
                    _ => return Vec::new(),
                }
            }
            return build_rhs_val(&rule.rhs, &env)
                .map(|val| vec![(val, pos)])
                .unwrap_or_default();
        }

        match &rule.items[idx] {
            GrammarItem::Lit(lit) => {
                let Some(next_pos) = self.match_lit_at(pos, lit) else {
                    return Vec::new();
                };
                self.match_items(nt, param_vals, rule, idx + 1, next_pos, env)
            }
            GrammarItem::TokCap { tok_name, var } => {
                let Some((val, next_pos)) = self.match_token(tok_name, pos) else {
                    return Vec::new();
                };
                let mut e2 = env;
                e2.insert(var.clone(), val);
                self.match_items(nt, param_vals, rule, idx + 1, next_pos, e2)
            }
            GrammarItem::NonTerm(var) => {
                let mut out = Vec::new();
                let mut seen = BTreeSet::new();
                let parsed = self.parse_nt(nt, param_vals, pos);
                for (val, next_pos) in parsed.iter() {
                    if self.aborted.is_some() {
                        return Vec::new();
                    }
                    let mut e2 = env.clone();
                    e2.insert(var.clone(), val.clone());
                    for cand in self.match_items(nt, param_vals, rule, idx + 1, *next_pos, e2) {
                        push_unique_parse_set(&mut out, &mut seen, cand);
                    }
                }
                out
            }
            GrammarItem::ByteRead {
                var,
                kind,
                len_expr,
            } => {
                let Some((val, next_pos)) =
                    self.match_byte_read(*kind, len_expr.as_deref(), pos, &mut locals(rule, &env))
                else {
                    return Vec::new();
                };
                let mut e2 = env;
                e2.insert(var.clone(), val);
                self.match_items(nt, param_vals, rule, idx + 1, next_pos, e2)
            }
            GrammarItem::TypedNonTerm {
                var,
                nonterm,
                args,
                repeat,
            } => {
                let mut eval_args = Vec::with_capacity(args.len());
                for a in args {
                    match eval_expr(a, self.w, &mut locals(rule, &env)) {
                        EvalFlow::Ok(v) => eval_args.push(v),
                        _ => return Vec::new(),
                    }
                }
                match repeat {
                    GrammarRepeat::One => {
                        let mut out = Vec::new();
                        let mut seen = BTreeSet::new();
                        let matched = self.match_single_target(nonterm, &eval_args, pos);
                        for (val, next_pos) in matched.iter() {
                            if self.aborted.is_some() {
                                return Vec::new();
                            }
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), val.clone());
                            for cand in
                                self.match_items(nt, param_vals, rule, idx + 1, *next_pos, e2)
                            {
                                push_unique_parse_set(&mut out, &mut seen, cand);
                            }
                        }
                        out
                    }
                    GrammarRepeat::Opt => {
                        let mut out = Vec::new();
                        let mut seen = BTreeSet::new();
                        let mut matched_at_pos = false;
                        let matched = self.match_single_target(nonterm, &eval_args, pos);
                        for (val, next_pos) in matched.iter() {
                            if self.aborted.is_some() {
                                return Vec::new();
                            }
                            if *next_pos == pos {
                                matched_at_pos = true;
                            }
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), Val::Some(Box::new(val.clone())));
                            for cand in
                                self.match_items(nt, param_vals, rule, idx + 1, *next_pos, e2)
                            {
                                push_unique_parse_set(&mut out, &mut seen, cand);
                            }
                        }
                        if !matched_at_pos {
                            let mut e2 = env;
                            e2.insert(var.clone(), Val::None);
                            for cand in self.match_items(nt, param_vals, rule, idx + 1, pos, e2) {
                                push_unique_parse_set(&mut out, &mut seen, cand);
                            }
                        }
                        out
                    }
                    GrammarRepeat::Many0 => {
                        let states =
                            self.collect_repeat_dfs(nonterm, &eval_args, None, vec![(Vec::new(), pos)]);
                        let mut out = Vec::new();
                        let mut seen = BTreeSet::new();
                        for (vals, np) in states {
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), Val::List(vals.into()));
                            for cand in self.match_items(nt, param_vals, rule, idx + 1, np, e2) {
                                push_unique_parse_set(&mut out, &mut seen, cand);
                            }
                        }
                        out
                    }
                    GrammarRepeat::Many1 => {
                        let matched = self.match_single_target(nonterm, &eval_args, pos);
                        let seeds: Vec<_> = matched
                            .iter()
                            .map(|(v0, np0)| (vec![v0.clone()], *np0))
                            .collect();
                        let states = self.collect_repeat_dfs(nonterm, &eval_args, None, seeds);
                        let mut out = Vec::new();
                        let mut seen = BTreeSet::new();
                        for (vals, np) in states {
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), Val::List(vals.into()));
                            for cand in self.match_items(nt, param_vals, rule, idx + 1, np, e2) {
                                push_unique_parse_set(&mut out, &mut seen, cand);
                            }
                        }
                        out
                    }
                    GrammarRepeat::Sep0(sep)
                    | GrammarRepeat::Sep1(sep)
                    | GrammarRepeat::Sep0Trailing(sep)
                    | GrammarRepeat::Sep1Trailing(sep) => {
                        let matched = self.match_single_target(nonterm, &eval_args, pos);
                        let seeds: Vec<_> = matched
                            .iter()
                            .map(|(v0, np0)| (vec![v0.clone()], *np0))
                            .collect();
                        let sep1_states =
                            self.collect_repeat_dfs(nonterm, &eval_args, Some(sep), seeds);
                        let mut states = if matches!(
                            repeat,
                            GrammarRepeat::Sep0Trailing(_) | GrammarRepeat::Sep1Trailing(_)
                        ) {
                            let mut trailing = Vec::new();
                            let mut t_seen = BTreeSet::new();
                            for (vals, np) in &sep1_states {
                                if let Some(after) = self.match_lit_at(*np, sep)
                                    && t_seen.insert(after)
                                {
                                    trailing.push((vals.clone(), after));
                                }
                            }
                            for (vals, np) in sep1_states {
                                if t_seen.insert(np) {
                                    trailing.push((vals, np));
                                }
                            }
                            trailing
                        } else {
                            sep1_states
                        };
                        if !repeat.is_sep1() && !states.iter().any(|(_, p)| *p == pos) {
                            states.push((Vec::new(), pos));
                        }
                        let mut out = Vec::new();
                        let mut seen = BTreeSet::new();
                        for (vals, np) in states {
                            let mut e2 = env.clone();
                            e2.insert(var.clone(), Val::List(vals.into()));
                            for cand in self.match_items(nt, param_vals, rule, idx + 1, np, e2) {
                                push_unique_parse_set(&mut out, &mut seen, cand);
                            }
                        }
                        out
                    }
                }
            }
            GrammarItem::TokVariant { .. } => Vec::new(),
        }
    }

    fn match_single_target(
        &mut self,
        target: &str,
        args: &[Val],
        pos: usize,
    ) -> std::rc::Rc<Vec<(Val, usize)>> {
        if let Some(&sub_nt) = self.nt_map.get(target) {
            return self.parse_nt(sub_nt, args, pos);
        }
        // Check if `target` is a declared `mapping` composed into `grammar : Bytes <-> Ast`!
        if let DdgInput::Bytes(bytes) = self.input
            && let Some(m) = self.w.program.mappings.iter().find(|m| m.name == target)
        {
            let Some((raw_val, next_pos)) = read_mapping_src_bytes(&m.src_ty, bytes, pos) else {
                return std::rc::Rc::new(Vec::new());
            };
            let Some(dec_fn) = self.w.fns.get(&format!("{target}_decode")) else {
                return std::rc::Rc::new(Vec::new());
            };
            return std::rc::Rc::new(
                match eval_call_fn(dec_fn, vec![raw_val], &Env::new(), self.w) {
                    EvalFlow::Ok(Val::Some(v)) => vec![(*v, next_pos)],
                    _ => Vec::new(),
                },
            );
        }
        std::rc::Rc::new(self.match_token(target, pos).into_iter().collect())
    }

    fn match_token(&self, tok_name: &str, pos: usize) -> Option<(Val, usize)> {
        let spec = self
            .g
            .tokens
            .iter()
            .find(|t| t.name == tok_name && !t.is_skip)?;
        match self.input {
            DdgInput::Str(src) => {
                let p = self.advance_trivia(pos)?;
                let len = match_token_prefix(spec, &src[p..])?;
                let slice = &src[p..p + len];
                let val = match_token_spec_contextual(self.g, spec, slice, false)?;
                Some((val, p + len))
            }
            DdgInput::Tokens(toks) => {
                let tok = toks.get(pos)?;
                let val = match_token_spec_contextual(self.g, spec, tok, false)?;
                Some((val, pos + 1))
            }
            DdgInput::Bytes(_) => None,
        }
    }

    fn match_byte_read(
        &self,
        kind: ByteReadKind,
        len_expr: Option<&Expr>,
        pos: usize,
        env: &mut Env,
    ) -> Option<(Val, usize)> {
        let DdgInput::Bytes(bytes) = self.input else {
            return None;
        };
        match kind {
            ByteReadKind::U8 => {
                let b = *bytes.get(pos)?;
                Some((Val::Int(IntWidth::U8, i128::from(b)), pos + 1))
            }
            ByteReadKind::U16Be => {
                let s = bytes.get(pos..pos + 2)?;
                let v = u16::from_be_bytes([s[0], s[1]]);
                Some((Val::Int(IntWidth::U16, i128::from(v)), pos + 2))
            }
            ByteReadKind::U16Le => {
                let s = bytes.get(pos..pos + 2)?;
                let v = u16::from_le_bytes([s[0], s[1]]);
                Some((Val::Int(IntWidth::U16, i128::from(v)), pos + 2))
            }
            ByteReadKind::U32Be => {
                let s = bytes.get(pos..pos + 4)?;
                let v = u32::from_be_bytes([s[0], s[1], s[2], s[3]]);
                Some((Val::Int(IntWidth::U32, i128::from(v)), pos + 4))
            }
            ByteReadKind::U32Le => {
                let s = bytes.get(pos..pos + 4)?;
                let v = u32::from_le_bytes([s[0], s[1], s[2], s[3]]);
                Some((Val::Int(IntWidth::U32, i128::from(v)), pos + 4))
            }
            ByteReadKind::Take => {
                let expr = len_expr?;
                let EvalFlow::Ok(value) = eval_expr(expr, self.w, env) else {
                    return None;
                };
                let n = super::stdlib::val_as_usize(&value)?;
                let s = bytes.get(pos..pos.checked_add(n)?)?;
                Some((Val::Bytes(Arc::new(s.to_vec())), pos + n))
            }
        }
    }
}

fn read_mapping_src_bytes(ty: &TypeExpr, bytes: &[u8], pos: usize) -> Option<(Val, usize)> {
    match ty {
        TypeExpr::U8 => {
            let b = *bytes.get(pos)?;
            Some((Val::Int(IntWidth::U8, i128::from(b)), pos + 1))
        }
        TypeExpr::U16 => {
            let s = bytes.get(pos..pos + 2)?;
            Some((
                Val::Int(IntWidth::U16, i128::from(u16::from_be_bytes([s[0], s[1]]))),
                pos + 2,
            ))
        }
        TypeExpr::U32 => {
            let s = bytes.get(pos..pos + 4)?;
            Some((
                Val::Int(
                    IntWidth::U32,
                    i128::from(u32::from_be_bytes([s[0], s[1], s[2], s[3]])),
                ),
                pos + 4,
            ))
        }
        _ => None,
    }
}

fn write_mapping_src_bytes(ty: &TypeExpr, val: &Val, out: &mut Vec<u8>) -> Option<()> {
    let Val::Int(_, n) = val else {
        return None;
    };
    match ty {
        TypeExpr::U8 => {
            out.push(u8::try_from(*n).ok()?);
            Some(())
        }
        TypeExpr::U16 => {
            out.extend_from_slice(&u16::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        TypeExpr::U32 => {
            out.extend_from_slice(&u32::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        _ => None,
    }
}

fn build_rhs_val(rhs: &GrammarRhs, env: &Captures) -> Option<Val> {
    match rhs {
        GrammarRhs::BracketVar(v) => env.get(v).cloned(),
        GrammarRhs::UnitCtor { enum_name, variant } => {
            if enum_name == "Str" && variant == "empty" {
                return Some(Val::str(String::new()));
            }
            Some(Val::ctor(enum_name.clone(), variant.clone(), Vec::new()))
        }
        GrammarRhs::Ctor {
            enum_name,
            variant,
            args,
        } => {
            if enum_name == "Str" && variant == "empty" && args.is_empty() {
                return Some(Val::str(String::new()));
            }
            if enum_name == "Str" && variant == "concat" && args.len() == 2 {
                let (Val::Str(a), Val::Str(b)) = (env.get(&args[0])?, env.get(&args[1])?) else {
                    return None;
                };
                return Some(Val::str(format!("{a}{b}")));
            }
            let mut vals = Vec::with_capacity(args.len());
            for a in args {
                vals.push(env.get(a)?.clone());
            }
            Some(Val::ctor(enum_name.clone(), variant.clone(), vals))
        }
    }
}

// =============================================================================
// Bidirectional Tier C Unparsers (Bytes Wire Framing + Guard-Aware Text)
// =============================================================================

/// Unparse an AST value back into exact wire `Bytes` for `grammar G : Bytes <-> Ast`,
/// automatically solving `Bytes::take(len)` length fields and `mapping` encoders!
pub(super) fn unparse_ddg_bytes(g: &CoreGrammar, ast: &Val, w: &World<'_>) -> Option<Vec<u8>> {
    let start_nt = g.nonterms.first()?;
    let nt_map: BTreeMap<&str, &CoreNonTerm> =
        g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut out = Vec::new();
    unparse_ddg_bytes_nt(&nt_map, start_nt, ast, w, &mut out)?;
    Some(out)
}

#[expect(
    clippy::too_many_lines,
    reason = "bidirectional binary wire unparser solving length fields and mappings"
)]
fn unparse_ddg_bytes_nt(
    nt_map: &BTreeMap<&str, &CoreNonTerm>,
    nt: &CoreNonTerm,
    val: &Val,
    w: &World<'_>,
    out: &mut Vec<u8>,
) -> Option<()> {
    for rule in &nt.rules {
        let Some(mut bindings) = match_rule_rhs_bindings(&rule.rhs, val) else {
            continue;
        };
        // 1. Solve implicit length variables from `payload:Bytes::take(len_var)`!
        for it in &rule.items {
            if let GrammarItem::ByteRead {
                var,
                kind: ByteReadKind::Take,
                len_expr: Some(len_box),
            } = it
                && let Expr::Var(len_var, _) = len_box.as_ref()
                && !bindings.contains_key(&len_var.name_hint)
                && let Some(Val::Bytes(bs)) = bindings.get(var)
            {
                let n = i128::try_from(bs.len()).ok()?;
                let width = rule
                    .items
                    .iter()
                    .find_map(|other| match other {
                        GrammarItem::ByteRead { var: v, kind, .. }
                            if v == &len_var.name_hint =>
                        {
                            match kind {
                                ByteReadKind::U8 => Some(IntWidth::U8),
                                ByteReadKind::U16Be | ByteReadKind::U16Le => Some(IntWidth::U16),
                                ByteReadKind::U32Be | ByteReadKind::U32Le => Some(IntWidth::U32),
                                ByteReadKind::Take => None,
                            }
                        }
                        _ => None,
                    })
                    .unwrap_or(IntWidth::U64);
                bindings.insert(len_var.name_hint.clone(), Val::Int(width, n));
            }
        }
        // 2. Solve implicit equality variables from trailing `where { requires lhs == rhs; }`
        //    and verify the guard holds so out-of-image ASTs return `None` (`GGEN-2`).
        if let Some(guard) = &rule.guard {
            solve_guard_equalities(guard, w, &mut bindings, rule);
            if !matches!(
                eval_expr(guard, w, &mut locals(rule, &bindings)),
                EvalFlow::Ok(Val::Bool(true))
            ) {
                continue;
            }
        }

        let mut trial = Vec::new();
        let mut ok = true;
        for it in &rule.items {
            match it {
                GrammarItem::Lit(lit) => trial.extend_from_slice(lit.as_bytes()),
                GrammarItem::ByteRead {
                    var,
                    kind,
                    len_expr,
                } => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    if *kind == ByteReadKind::Take
                        && let Some(len_box) = len_expr
                    {
                        let expected_len = match eval_expr(len_box, w, &mut locals(rule, &bindings)) {
                            EvalFlow::Ok(Val::Int(_, n)) => usize::try_from(n).ok(),
                            EvalFlow::Ok(Val::Z(n)) => {
                                u64::try_from(n).ok().and_then(|v| usize::try_from(v).ok())
                            }
                            _ => None,
                        };
                        match (v, expected_len) {
                            (Val::Bytes(bs), Some(exp)) if bs.len() == exp => {}
                            _ => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if write_byte_read(*kind, v, &mut trial).is_none() {
                        ok = false;
                        break;
                    }
                }
                GrammarItem::TypedNonTerm {
                    var,
                    nonterm,
                    repeat,
                    ..
                } => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    let emit_one = |elem: &Val, dst: &mut Vec<u8>| -> Option<()> {
                        if let Some(&sub_nt) = nt_map.get(nonterm.as_str()) {
                            return unparse_ddg_bytes_nt(nt_map, sub_nt, elem, w, dst);
                        }
                        if let Some(m) = w.program.mappings.iter().find(|m| m.name == *nonterm) {
                            let enc_fn = w.fns.get(&format!("{nonterm}_encode"))?;
                            let EvalFlow::Ok(raw) =
                                eval_call_fn(enc_fn, vec![elem.clone()], &Env::new(), w)
                            else {
                                return None;
                            };
                            return write_mapping_src_bytes(&m.src_ty, &raw, dst);
                        }
                        None
                    };
                    let res = match repeat {
                        GrammarRepeat::One => emit_one(v, &mut trial),
                        GrammarRepeat::Opt => match v {
                            Val::None => Some(()),
                            Val::Some(inner) => emit_one(inner, &mut trial),
                            _ => None,
                        },
                        GrammarRepeat::Many0 | GrammarRepeat::Many1 => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if matches!(repeat, GrammarRepeat::Many1) && xs.is_empty() {
                                None
                            } else {
                                xs.iter().try_for_each(|x| emit_one(x, &mut trial))
                            }
                        }
                        GrammarRepeat::Sep0(sep)
                        | GrammarRepeat::Sep1(sep)
                        | GrammarRepeat::Sep0Trailing(sep)
                        | GrammarRepeat::Sep1Trailing(sep) => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if repeat.is_sep1() && xs.is_empty() {
                                None
                            } else {
                                xs.iter().enumerate().try_for_each(|(i, x)| {
                                    if i > 0 {
                                        trial.extend_from_slice(sep.as_bytes());
                                    }
                                    emit_one(x, &mut trial)
                                })
                            }
                        }
                    };
                    if res.is_none() {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            out.extend_from_slice(&trial);
            return Some(());
        }
    }
    None
}

/// Guard-aware text unparser for Tier C `Str`/`TokensGroup` grammars (e.g. XML matching tags
/// where `where { requires close == open; }` automatically fills `close = open`!).
pub(super) fn unparse_ddg_str(g: &CoreGrammar, ast: &Val, w: &World<'_>) -> Option<String> {
    let start_nt = g.nonterms.first()?;
    let nt_map: BTreeMap<&str, &CoreNonTerm> =
        g.nonterms.iter().map(|nt| (nt.name.as_str(), nt)).collect();
    let mut toks = Vec::new();
    unparse_ddg_str_nt(g, &nt_map, start_nt, ast, w, &mut toks)?;
    Some(crate::lang::cst::join_tokens_safely(g, &toks))
}

fn format_ddg_token_val(g: &CoreGrammar, tok_name: &str, v: &Val) -> Option<String> {
    crate::lang::cst::unparse_token_val(g, tok_name, v)
}

#[expect(
    clippy::too_many_lines,
    reason = "guard-aware recursive unparser for Tier C text grammars"
)]
fn unparse_ddg_str_nt(
    g: &CoreGrammar,
    nt_map: &BTreeMap<&str, &CoreNonTerm>,
    nt: &CoreNonTerm,
    val: &Val,
    w: &World<'_>,
    out: &mut Vec<String>,
) -> Option<()> {
    for rule in &nt.rules {
        let Some(mut bindings) = match_rule_rhs_bindings(&rule.rhs, val) else {
            continue;
        };
        if let Some(guard) = &rule.guard {
            solve_guard_equalities(guard, w, &mut bindings, rule);
            if !matches!(
                eval_expr(guard, w, &mut locals(rule, &bindings)),
                EvalFlow::Ok(Val::Bool(true))
            ) {
                continue;
            }
        }
        let mut trial: Vec<String> = Vec::new();
        let mut ok = true;
        for it in &rule.items {
            match it {
                GrammarItem::Lit(lit) => trial.push(lit.clone()),
                GrammarItem::TokCap { tok_name, var } => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    let Some(formatted) = format_ddg_token_val(g, tok_name, v) else {
                        ok = false;
                        break;
                    };
                    trial.push(formatted);
                }
                GrammarItem::NonTerm(var) => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    if unparse_ddg_str_nt(g, nt_map, nt, v, w, &mut trial).is_none() {
                        ok = false;
                        break;
                    }
                }
                GrammarItem::TypedNonTerm {
                    var,
                    nonterm,
                    repeat,
                    ..
                } => {
                    let Some(v) = bindings.get(var) else {
                        ok = false;
                        break;
                    };
                    let emit_one = |elem: &Val, dst: &mut Vec<String>| -> Option<()> {
                        if let Some(&sub_nt) = nt_map.get(nonterm.as_str()) {
                            return unparse_ddg_str_nt(g, nt_map, sub_nt, elem, w, dst);
                        }
                        dst.push(format_ddg_token_val(g, nonterm, elem)?);
                        Some(())
                    };
                    let res = match repeat {
                        GrammarRepeat::One => emit_one(v, &mut trial),
                        GrammarRepeat::Opt => match v {
                            Val::None => Some(()),
                            Val::Some(inner) => emit_one(inner, &mut trial),
                            _ => None,
                        },
                        GrammarRepeat::Many0 | GrammarRepeat::Many1 => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if matches!(repeat, GrammarRepeat::Many1) && xs.is_empty() {
                                None
                            } else {
                                xs.iter().try_for_each(|x| emit_one(x, &mut trial))
                            }
                        }
                        GrammarRepeat::Sep0(sep)
                        | GrammarRepeat::Sep1(sep)
                        | GrammarRepeat::Sep0Trailing(sep)
                        | GrammarRepeat::Sep1Trailing(sep) => {
                            let Val::List(xs) = v else {
                                ok = false;
                                break;
                            };
                            if repeat.is_sep1() && xs.is_empty() {
                                None
                            } else {
                                xs.iter().enumerate().try_for_each(|(i, x)| {
                                    if i > 0 {
                                        trial.push(sep.clone());
                                    }
                                    emit_one(x, &mut trial)
                                })
                            }
                        }
                    };
                    if res.is_none() {
                        ok = false;
                        break;
                    }
                }
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            out.extend(trial);
            return Some(());
        }
    }
    None
}

fn match_rule_rhs_bindings(rhs: &GrammarRhs, val: &Val) -> Option<Captures> {
    match (rhs, val) {
        (GrammarRhs::UnitCtor { enum_name, variant }, Val::Ctor(cv))
            if &cv.enum_name == enum_name && &cv.variant == variant && cv.args.is_empty() =>
        {
            Some(Captures::new())
        }
        (
            GrammarRhs::Ctor {
                enum_name,
                variant,
                args,
            },
            Val::Ctor(cv),
        ) if &cv.enum_name == enum_name && &cv.variant == variant && args.len() == cv.args.len() => {
            let vargs = &cv.args;
            let mut env = Captures::new();
            for (a, v) in args.iter().zip(vargs.iter()) {
                env.insert(a.clone(), v.clone());
            }
            Some(env)
        }
        _ => None,
    }
}

fn solve_guard_equalities(guard: &Expr, w: &World<'_>, env: &mut Captures, rule: &CoreGrammarRule) {
    match guard {
        Expr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
            ..
        } => {
            solve_guard_equalities(lhs, w, env, rule);
            solve_guard_equalities(rhs, w, env, rule);
        }
        Expr::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
            ..
        } => {
            if let Expr::Var(v, _) = lhs.as_ref()
                && !env.contains_key(&v.name_hint)
                && let EvalFlow::Ok(val) = eval_expr(rhs, w, &mut locals(rule, env))
            {
                env.insert(v.name_hint.clone(), val);
            } else if let Expr::Var(v, _) = rhs.as_ref()
                && !env.contains_key(&v.name_hint)
                && let EvalFlow::Ok(val) = eval_expr(lhs, w, &mut locals(rule, env))
            {
                env.insert(v.name_hint.clone(), val);
            }
        }
        _ => {}
    }
}

fn write_byte_read(kind: ByteReadKind, val: &Val, out: &mut Vec<u8>) -> Option<()> {
    match (kind, val) {
        (ByteReadKind::U8, Val::Int(_, n)) => {
            out.push(u8::try_from(*n).ok()?);
            Some(())
        }
        (ByteReadKind::U16Be, Val::Int(_, n)) => {
            out.extend_from_slice(&u16::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        (ByteReadKind::U16Le, Val::Int(_, n)) => {
            out.extend_from_slice(&u16::try_from(*n).ok()?.to_le_bytes());
            Some(())
        }
        (ByteReadKind::U32Be, Val::Int(_, n)) => {
            out.extend_from_slice(&u32::try_from(*n).ok()?.to_be_bytes());
            Some(())
        }
        (ByteReadKind::U32Le, Val::Int(_, n)) => {
            out.extend_from_slice(&u32::try_from(*n).ok()?.to_le_bytes());
            Some(())
        }
        (ByteReadKind::Take, Val::Bytes(bs)) => {
            out.extend_from_slice(bs);
            Some(())
        }
        _ => None,
    }
}

type Captures = BTreeMap<String, Val>;
fn locals(rule: &CoreGrammarRule, captures: &Captures) -> Env {
    let mut env = Env::new();
    for (n, v) in captures {
        if let Some(id) = rule.bindings.get(n) {
            env.insert(*id, v.clone());
        }
    }
    env
}
