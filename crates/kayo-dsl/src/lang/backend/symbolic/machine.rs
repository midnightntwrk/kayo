#![forbid(unsafe_code)]
//! Machine lowering for `SymbolicLayer` (`A2`): emits genuine KORE `\rewrites{SortCfg{}}` rules
//! (zero abstract placeholders!) PLUS executable `LblStep<M>`, `LblInput<M>R<rule>`, `LblRun<M>`,
//! `LblResume<M>`, and `LblTraceInput<M>R<rule>` equations.

use crate::lang::ast::{RuleDecl, StateExpr, TypeExpr, VariantKind, WhereClause};
use crate::lang::backend::native::expr::state_pat_to_pat;
use crate::lang::backend::symbolic::expr::{KoreEmitCtx, KoreTryMode, join_bool_guards};
use crate::lang::backend::symbolic::{repeat_sort, sanitize_id};
use crate::lang::core_ir::CoreMachine;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Emit KORE state constructors, `\rewrites{SortCfg{}}` axioms, and executable step/run equations
/// for machine `m`.
pub fn emit_machine_kore(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
) {
    let m_id = sanitize_id(&m.name);

    // 1. State typestate constructors
    for st in &m.states {
        let sym = format!("LblState{m_id}V{}", sanitize_id(&st.name));
        if emitted_syms.insert(sym.clone()) {
            let arity = match &st.kind {
                VariantKind::Unit => 0,
                VariantKind::Tuple(ts) => ts.len(),
                VariantKind::Struct(fs) => fs.len(),
            };
            let params = repeat_sort("SortVal{}", arity);
            let _ = writeln!(
                out,
                "  symbol {sym}{{}}({params}) : SortVal{{}} [constructor{{}}(), functional{{}}()]"
            );
        }
    }

    // 2. Configuration cell symbol: `(state, tapes, event)`
    let cfg_sym = format!("LblCfg{m_id}");
    if emitted_syms.insert(cfg_sym.clone()) {
        let _ = writeln!(
            out,
            "  symbol {cfg_sym}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}) : SortCfg{{}} [constructor{{}}(), functional{{}}()]"
        );
    }

    // 3. Emit per-rule single-rule evaluators `LblRule<M>R<r>(tapes, state, [args...,] hooks) -> StepOk | StepStuck | Refused`
    let mut auto_rule_syms = Vec::new();
    for (idx, rule) in m.rules.iter().enumerate() {
        let rsym = emit_single_rule_kore(out, emitted_syms, kctx, m, rule, idx);
        if !rule.has_input_parens && rule.input.is_none() {
            auto_rule_syms.push(rsym);
        }
    }

    // 4. Chain automatic rules in deterministic order inside `LblStep<M>(tapes, state, hooks)`
    let step_sym = format!("LblStep{m_id}");
    if emitted_syms.insert(step_sym.clone()) {
        let _ = writeln!(
            out,
            "  symbol {step_sym}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        let chain_expr = build_rule_chain(kctx, &auto_rule_syms, 0);
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({step_sym}{{}}(VarMT:SortVal{{}}, VarMS:SortVal{{}}, VarMH:SortVal{{}}), {chain_expr})) [priority{{}}(\"50\")]"
        );
    }

    // 5. Emit `LblRun<M>(tapes, state, trace, fuel, hooks)` + `LblResume<M>(trace, hooks)`
    emit_run_and_resume_kore(out, emitted_syms, kctx, m);

    // 6. Emit `LblTraceInput<M>R<rule>(trace, [args...,] hooks)` for every callable rule
    for rule in &m.rules {
        if rule.has_input_parens || rule.input.is_some() {
            emit_trace_input_kore(out, emitted_syms, kctx, m, rule);
        }
    }
}

fn emit_single_rule_kore(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
    idx: usize,
) -> String {
    let m_id = sanitize_id(&m.name);
    let r_id = sanitize_id(&rule.name);
    let is_callable = rule.has_input_parens || rule.input.is_some();
    let mut input_params: Vec<(&String, &TypeExpr)> = Vec::new();
    if let Some((pname, pty)) = &rule.input {
        input_params.push((pname, pty));
    }
    for (pname, pty) in &rule.extra_inputs {
        input_params.push((pname, pty));
    }
    let sym = if is_callable {
        format!("LblInput{m_id}R{r_id}")
    } else {
        format!("LblRule{m_id}R{r_id}I{idx}")
    };
    let arity = 3 + input_params.len();
    if emitted_syms.insert(sym.clone()) {
        let sorts = repeat_sort("SortVal{}", arity);
        let _ = writeln!(
            out,
            "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
        );
    }

    let saved = kctx.snapshot();
    kctx.try_mode = KoreTryMode::OptionFn;
    let mut seen = BTreeSet::new();
    let mut guards = Vec::new();

    // Input parameter bindings
    let input_vars: Vec<String> = input_params
        .iter()
        .map(|(pname, pty)| {
            let kv = kctx.fresh_var(&format!("In{}", sanitize_id(pname)), "SortVal{}");
            seen.insert((*pname).clone());
            kctx.bind_var(pname, kv.clone(), (*pty).clone());
            kv
        })
        .collect();

    // State `From` pattern
    let state_pat_k = if let Some(st) = &rule.state_trans {
        let sp = state_pat_to_pat(&m.name, &st.from);
        kctx.lower_pat(&sp, None, &mut seen, &mut guards)
    } else {
        kctx.fresh_var("St", "SortVal{}")
    };

    // Tape patterns (binding every tape; readonly tapes without explicit diff auto-bind by name!)
    let mut tape_pat_args = Vec::with_capacity(m.tapes.len());
    let mut pre_tape_vars = Vec::with_capacity(m.tapes.len());
    for t in &m.tapes {
        if let Some(diff) = rule.diffs.iter().find(|d| d.tape == t.name) {
            let tp = kctx.lower_pat(&diff.pat, Some(&t.ty), &mut seen, &mut guards);
            tape_pat_args.push(tp.clone());
            pre_tape_vars.push((t.name.clone(), tp));
        } else {
            let tv = kctx.fresh_var(&format!("Tp{}", sanitize_id(&t.name)), "SortVal{}");
            if t.readonly && !seen.contains(&t.name) {
                seen.insert(t.name.clone());
                kctx.bind_var(&t.name, tv.clone(), t.ty.clone());
            }
            tape_pat_args.push(tv.clone());
            pre_tape_vars.push((t.name.clone(), tv));
        }
    }
    let tapes_lhs = format!("LblTapes{m_id}{{}}({})", tape_pat_args.join(", "));

    // Lower `where` clauses + target state + `after` tape diffs atomically
    let body_k = lower_rule_where_and_commit(
        kctx,
        m,
        rule,
        &rule.where_clauses,
        &pre_tape_vars,
        &state_pat_k,
        "LblOptNone{}()".to_owned(),
    );

    // Emit genuine `\rewrites{SortCfg{}}` axiom for unconditional automatic rules
    if !is_callable && rule.where_clauses.is_empty() {
        emit_unconditional_rewrite_axiom(out, kctx, m, rule, &pre_tape_vars, &tapes_lhs, &state_pat_k);
    }

    let mut lhs_args = vec![tapes_lhs, state_pat_k];
    lhs_args.extend(input_vars);
    lhs_args.push("VarKayoHooks:SortVal{}".to_owned());

    let ante = join_bool_guards(&guards);
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}({ante}, \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {body_k})) [priority{{}}(\"40\")]",
        lhs_args.join(", ")
    );
    let fallback_vars: Vec<String> = (0..arity)
        .map(|i| format!("VarFB{i}:SortVal{{}}"))
        .collect();
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblStepStuck{{}}())) [owise{{}}()]",
        fallback_vars.join(", ")
    );

    kctx.restore(saved);
    sym
}

fn emit_unconditional_rewrite_axiom(
    out: &mut String,
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
    pre_tape_vars: &[(String, String)],
    tapes_lhs: &str,
    state_pat_k: &str,
) {
    let m_id = sanitize_id(&m.name);
    let r_id = sanitize_id(&rule.name);
    let cfg_sym = format!("LblCfg{m_id}");
    let next_st_rw = lower_state_expr_kore(kctx, m, rule.state_trans.as_ref(), state_pat_k);
    let next_tapes_rw = lower_next_tapes_kore(kctx, m, rule, pre_tape_vars);
    let tapes_rhs_rw = format!("LblTapes{m_id}{{}}({})", next_tapes_rw.join(", "));
    let _ = writeln!(
        out,
        "  axiom {{}} \\rewrites{{SortCfg{{}}}}({cfg_sym}{{}}({state_pat_k}, {tapes_lhs}, VarEvPrev:SortVal{{}}), {cfg_sym}{{}}({next_st_rw}, {tapes_rhs_rw}, LblOptNone{{}}())) [label{{}}(\"{m_id}.{r_id}\")]"
    );
}

fn lower_next_tapes_kore(
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
    pre_tape_vars: &[(String, String)],
) -> Vec<String> {
    m.tapes
        .iter()
        .enumerate()
        .map(|(idx, t)| {
            if let Some(diff) = rule.diffs.iter().find(|d| d.tape == t.name && d.after.is_some())
                && let Some(after) = &diff.after
            {
                kctx.lower_expr(after, Some(&t.ty))
            } else {
                pre_tape_vars[idx].1.clone()
            }
        })
        .collect()
}

fn lower_rule_where_and_commit(
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
    clauses: &[WhereClause],
    pre_tape_vars: &[(String, String)],
    cur_state_k: &str,
    emitted_k: String,
) -> String {
    let Some((first, rest)) = clauses.split_first() else {
        let next_st = lower_state_expr_kore(kctx, m, rule.state_trans.as_ref(), cur_state_k);
        let next_tapes = lower_next_tapes_kore(kctx, m, rule, pre_tape_vars);
        return emit_strict_commit(kctx, &m.name, &next_tapes, &next_st, &emitted_k);
    };

    let cap = collect_capture_vars(kctx, pre_tape_vars, cur_state_k);
    match first {
        WhereClause::Requires(cond, _) => {
            lower_where_requires(kctx, m, rule, cond, rest, pre_tape_vars, cur_state_k, emitted_k, &cap)
        }
        WhereClause::Let(pat, expr, _) => {
            lower_where_let(kctx, m, rule, pat, expr, rest, pre_tape_vars, cur_state_k, emitted_k, &cap)
        }
        WhereClause::Emit(ev, _) => {
            lower_where_emit(kctx, m, rule, ev, rest, pre_tape_vars, cur_state_k, &cap)
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "recursive where-clause lowering context")]
fn lower_where_requires(
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
    cond: &crate::lang::ast::Expr,
    rest: &[WhereClause],
    pre_tape_vars: &[(String, String)],
    cur_state_k: &str,
    emitted_k: String,
    cap: &[String],
) -> String {
    let c_k = kctx.lower_expr(cond, Some(&TypeExpr::Bool));
    let sym = kctx.fresh_sym("WReq");
    let sorts = repeat_sort("SortVal{}", 1 + cap.len());
    let _ = writeln!(kctx.extra_decls, "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]");
    let next_k = lower_rule_where_and_commit(kctx, m, rule, rest, pre_tape_vars, cur_state_k, emitted_k);
    emit_rule_refused_prop(kctx, &sym, cap);
    let mut t_lhs = vec!["LblValBool{}(\\dv{SortBool{}}(\"true\"))".to_owned()];
    t_lhs.extend(cap.iter().cloned());
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {next_k})) [priority{{}}(\"40\")]",
        t_lhs.join(", ")
    );
    let mut f_lhs = vec!["VarWF:SortVal{}".to_owned()];
    f_lhs.extend(cap.iter().cloned());
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblStepStuck{{}}())) [owise{{}}()]",
        f_lhs.join(", ")
    );
    let mut call = vec![c_k];
    call.extend(cap.iter().cloned());
    format!("{sym}{{}}({})", call.join(", "))
}

#[expect(clippy::too_many_arguments, reason = "recursive where-clause lowering context")]
fn lower_where_let(
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
    pat: &crate::lang::ast::Pat,
    expr: &crate::lang::ast::Expr,
    rest: &[WhereClause],
    pre_tape_vars: &[(String, String)],
    cur_state_k: &str,
    emitted_k: String,
    cap: &[String],
) -> String {
    let vt = kctx.types.infer_expr(expr, &kctx.locals);
    let v_k = kctx.lower_expr(expr, None);
    let sym = kctx.fresh_sym("WLet");
    let sorts = repeat_sort("SortVal{}", 1 + cap.len());
    let _ = writeln!(kctx.extra_decls, "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]");
    emit_rule_refused_prop(kctx, &sym, cap);
    let saved = kctx.snapshot();
    let mut seen = BTreeSet::new();
    let mut guards = Vec::new();
    let pat_k = kctx.lower_pat(pat, vt.as_ref(), &mut seen, &mut guards);
    if let Some(ref ty) = vt {
        kctx.types.bind_pat_types(pat, ty, &mut kctx.locals);
    }
    let next_k = lower_rule_where_and_commit(kctx, m, rule, rest, pre_tape_vars, cur_state_k, emitted_k);
    kctx.restore(saved);

    let mut hit_lhs = vec![pat_k];
    hit_lhs.extend(cap.iter().cloned());
    let ante = join_bool_guards(&guards);
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}({ante}, \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {next_k})) [priority{{}}(\"40\")]",
        hit_lhs.join(", ")
    );
    let mut miss_lhs = vec!["VarWM:SortVal{}".to_owned()];
    miss_lhs.extend(cap.iter().cloned());
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblStepStuck{{}}())) [owise{{}}()]",
        miss_lhs.join(", ")
    );
    let mut call = vec![v_k];
    call.extend(cap.iter().cloned());
    format!("{sym}{{}}({})", call.join(", "))
}

#[expect(clippy::too_many_arguments, reason = "recursive where-clause lowering context")]
fn lower_where_emit(
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
    ev: &crate::lang::ast::Expr,
    rest: &[WhereClause],
    pre_tape_vars: &[(String, String)],
    cur_state_k: &str,
    cap: &[String],
) -> String {
    let ev_k = kctx.lower_expr(ev, m.emits.as_ref());
    let sym = kctx.fresh_sym("WEmit");
    let sorts = repeat_sort("SortVal{}", 1 + cap.len());
    let _ = writeln!(kctx.extra_decls, "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]");
    emit_rule_refused_prop(kctx, &sym, cap);
    let ev_v = kctx.fresh_var("EvV", "SortVal{}");
    let next_k = lower_rule_where_and_commit(
        kctx,
        m,
        rule,
        rest,
        pre_tape_vars,
        cur_state_k,
        format!("LblOptSome{{}}({ev_v})"),
    );
    let mut lhs = vec![ev_v];
    lhs.extend(cap.iter().cloned());
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {next_k})) [priority{{}}(\"40\")]",
        lhs.join(", ")
    );
    let mut call = vec![ev_k];
    call.extend(cap.iter().cloned());
    format!("{sym}{{}}({})", call.join(", "))
}

fn emit_rule_refused_prop(kctx: &mut KoreEmitCtx<'_>, sym: &str, cap: &[String]) {
    let mut r_lhs = vec!["LblRefused{}(VarRC:SortString{})".to_owned()];
    r_lhs.extend(cap.iter().cloned());
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblRefused{{}}(VarRC:SortString{{}}))) [priority{{}}(\"10\")]",
        r_lhs.join(", ")
    );
    let mut n_lhs = vec!["LblPropNone{}()".to_owned()];
    n_lhs.extend(cap.iter().cloned());
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblStepStuck{{}}())) [priority{{}}(\"11\")]",
        n_lhs.join(", ")
    );
}

fn emit_strict_commit(
    kctx: &mut KoreEmitCtx<'_>,
    machine: &str,
    next_tapes: &[String],
    next_st: &str,
    emitted: &str,
) -> String {
    let m_id = sanitize_id(machine);
    let sym = kctx.fresh_sym(&format!("Commit{m_id}"));
    let n = next_tapes.len();
    let sorts = repeat_sort("SortVal{}", n + 2);
    let _ = writeln!(
        kctx.extra_decls,
        "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
    );
    // Propagate `LblRefused` or `LblPropNone` from ANY tape or state slot!
    for slot in 0..(n + 2) {
        let mut r_lhs: Vec<String> = (0..(n + 2))
            .map(|i| {
                if i == slot {
                    "LblRefused{}(VarRC:SortString{})".to_owned()
                } else {
                    format!("VarC{i}:SortVal{{}}")
                }
            })
            .collect();
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblRefused{{}}(VarRC:SortString{{}}))) [priority{{}}(\"{}\")]",
            r_lhs.join(", "),
            10 + slot
        );
        "LblPropNone{}()".clone_into(&mut r_lhs[slot]);
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblStepStuck{{}}())) [priority{{}}(\"{}\")]",
            r_lhs.join(", "),
            25 + slot
        );
    }
    let ok_vars: Vec<String> = (0..(n + 2)).map(|i| format!("VarC{i}:SortVal{{}}")).collect();
    let tape_vars = &ok_vars[0..n];
    let st_v = &ok_vars[n];
    let ev_v = &ok_vars[n + 1];
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblStepOk{{}}(LblTapes{m_id}{{}}({}), {st_v}, {ev_v}))) [priority{{}}(\"50\")]",
        ok_vars.join(", "),
        tape_vars.join(", ")
    );
    let mut call: Vec<String> = next_tapes.to_vec();
    call.push(next_st.to_owned());
    call.push(emitted.to_owned());
    format!("{sym}{{}}({})", call.join(", "))
}

fn collect_capture_vars(
    kctx: &KoreEmitCtx<'_>,
    pre_tape_vars: &[(String, String)],
    cur_state_k: &str,
) -> Vec<String> {
    let mut set = BTreeSet::new();
    for term in kctx.vars.values() {
        extract_kore_vars(term, &mut set);
    }
    for (_, term) in pre_tape_vars {
        extract_kore_vars(term, &mut set);
    }
    extract_kore_vars(cur_state_k, &mut set);
    set.insert("VarKayoHooks:SortVal{}".to_owned());
    set.into_iter().collect()
}

fn extract_kore_vars(term: &str, out: &mut BTreeSet<String>) {
    let bytes = term.as_bytes();
    let mut i = 0usize;
    while i + 3 < bytes.len() {
        if &bytes[i..i + 3] == b"Var"
            && (i == 0 || !bytes[i - 1].is_ascii_alphanumeric())
        {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b':'
                    || bytes[i] == b'{'
                    || bytes[i] == b'}')
            {
                i += 1;
            }
            let cand = &term[start..i];
            if cand.ends_with(":SortVal{}") {
                out.insert(cand.to_owned());
            }
            continue;
        }
        i += 1;
    }
}

fn lower_state_expr_kore(
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    st: Option<&crate::lang::ast::StateTrans>,
    cur_state_k: &str,
) -> String {
    let Some(trans) = st else {
        return cur_state_k.to_owned();
    };
    lower_state_expr_val(kctx, m, &trans.to)
}

fn lower_state_expr_val(kctx: &mut KoreEmitCtx<'_>, m: &CoreMachine, se: &StateExpr) -> String {
    let m_id = sanitize_id(&m.name);
    match se {
        StateExpr::Unit(v) => format!("LblState{m_id}V{}{{}}()", sanitize_id(v)),
        StateExpr::Tuple(v, es) => {
            let ks: Vec<String> = es.iter().map(|e| kctx.lower_expr(e, None)).collect();
            format!("LblState{m_id}V{}{{}}({})", sanitize_id(v), ks.join(", "))
        }
        StateExpr::Struct(v, fs) => {
            let decl_fields: Vec<String> = m
                .states
                .iter()
                .find(|s| s.name == *v)
                .and_then(|sv| match &sv.kind {
                    VariantKind::Struct(dfs) => Some(dfs.iter().map(|f| f.name.clone()).collect()),
                    _ => None,
                })
                .unwrap_or_default();
            let ks: Vec<String> = decl_fields
                .iter()
                .map(|fname| {
                    fs.iter()
                        .find(|(k, _)| k == fname)
                        .map_or_else(|| "LblValUnit{}()".to_owned(), |(_, e)| kctx.lower_expr(e, None))
                })
                .collect();
            format!("LblState{m_id}V{}{{}}({})", sanitize_id(v), ks.join(", "))
        }
        StateExpr::If {
            cond,
            then_st,
            else_st,
        } => {
            let c_k = kctx.lower_expr(cond, Some(&TypeExpr::Bool));
            let t_k = lower_state_expr_val(kctx, m, then_st);
            let e_k = lower_state_expr_val(kctx, m, else_st);
            let mut cap_set = BTreeSet::new();
            extract_kore_vars(&t_k, &mut cap_set);
            extract_kore_vars(&e_k, &mut cap_set);
            let cap_vars: Vec<String> = cap_set.into_iter().collect();
            let sym = kctx.fresh_sym("StIf");
            let sorts = repeat_sort("SortVal{}", 1 + cap_vars.len());
            let _ = writeln!(
                kctx.extra_decls,
                "  symbol {sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
            );
            let mut r_lhs = vec!["LblRefused{}(VarRC:SortString{})".to_owned()];
            r_lhs.extend(cap_vars.iter().cloned());
            let _ = writeln!(
                kctx.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), LblRefused{{}}(VarRC:SortString{{}}))) [priority{{}}(\"10\")]",
                r_lhs.join(", ")
            );
            let mut t_lhs = vec!["LblValBool{}(\\dv{SortBool{}}(\"true\"))".to_owned()];
            t_lhs.extend(cap_vars.iter().cloned());
            let _ = writeln!(
                kctx.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {t_k})) [priority{{}}(\"40\")]",
                t_lhs.join(", ")
            );
            let mut e_lhs = vec!["LblValBool{}(\\dv{SortBool{}}(\"false\"))".to_owned()];
            e_lhs.extend(cap_vars.iter().cloned());
            let _ = writeln!(
                kctx.extra_axioms,
                "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({sym}{{}}({}), {e_k})) [priority{{}}(\"45\")]",
                e_lhs.join(", ")
            );
            let mut call = vec![c_k];
            call.extend(cap_vars);
            format!("{sym}{{}}({})", call.join(", "))
        }
    }
}

fn build_rule_chain(kctx: &mut KoreEmitCtx<'_>, syms: &[String], idx: usize) -> String {
    let Some(first) = syms.get(idx) else {
        return "LblStepStuck{}()".to_owned();
    };
    let call = format!("{first}{{}}(VarMT:SortVal{{}}, VarMS:SortVal{{}}, VarMH:SortVal{{}})");
    if idx + 1 >= syms.len() {
        return call;
    }
    let next_expr = build_rule_chain(kctx, syms, idx + 1);
    let or_sym = kctx.fresh_sym("RuleOr");
    let _ = writeln!(
        kctx.extra_decls,
        "  symbol {or_sym}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({or_sym}{{}}(LblStepStuck{{}}(), VarMT:SortVal{{}}, VarMS:SortVal{{}}, VarMH:SortVal{{}}), {next_expr})) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({or_sym}{{}}(VarRes:SortVal{{}}, VarMT:SortVal{{}}, VarMS:SortVal{{}}, VarMH:SortVal{{}}), VarRes:SortVal{{}})) [owise{{}}()]"
    );
    format!("{or_sym}{{}}({call}, VarMT:SortVal{{}}, VarMS:SortVal{{}}, VarMH:SortVal{{}})")
}

fn emit_run_and_resume_kore(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
) {
    let m_id = sanitize_id(&m.name);
    let run_sym = format!("LblRun{m_id}");
    let step_sym = format!("LblStep{m_id}");
    let chk_sym = format!("LblRunChk{m_id}");
    let res_sym = format!("LblResume{m_id}");

    if emitted_syms.insert(run_sym.clone()) {
        let _ = writeln!(
            out,
            "  symbol {run_sym}{{}}(SortVal{{}}, SortVal{{}}, SortVal{{}}, SortInt{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        let _ = writeln!(
            kctx.extra_decls,
            "  symbol {chk_sym}{{}}(SortVal{{}}, SortVal{{}}, SortInt{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({run_sym}{{}}(VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, \\dv{{SortInt{{}}}}(\"0\"), VarH:SortVal{{}}), VarTr:SortVal{{}})) [priority{{}}(\"40\")]"
        );
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({run_sym}{{}}(VarT:SortVal{{}}, VarS:SortVal{{}}, VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), {chk_sym}{{}}({step_sym}{{}}(VarT:SortVal{{}}, VarS:SortVal{{}}, VarH:SortVal{{}}), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}))) [priority{{}}(\"50\")]"
        );
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk_sym}{{}}(LblRefused{{}}(VarC:SortString{{}}), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), LblRefused{{}}(VarC:SortString{{}}))) [priority{{}}(\"10\")]"
        );
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk_sym}{{}}(LblStepStuck{{}}(), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), VarTr:SortVal{{}})) [priority{{}}(\"40\")]"
        );
        let _ = writeln!(
            kctx.extra_axioms,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk_sym}{{}}(LblStepOk{{}}(VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}}), VarTr:SortVal{{}}, VarFuel:SortInt{{}}, VarH:SortVal{{}}), {run_sym}{{}}(VarNT:SortVal{{}}, VarNS:SortVal{{}}, LblListPush{{}}(VarTr:SortVal{{}}, LblStepVal{{}}(\\dv{{SortString{{}}}}(\"{}\"), VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}})), LblIntSub{{}}(VarFuel:SortInt{{}}, \\dv{{SortInt{{}}}}(\"1\")), VarH:SortVal{{}}))) [priority{{}}(\"45\")]",
            m.name
        );
    }

    if emitted_syms.insert(res_sym.clone()) {
        let _ = writeln!(
            out,
            "  symbol {res_sym}{{}}(SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
        );
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({res_sym}{{}}(LblRefused{{}}(VarC:SortString{{}}), VarH:SortVal{{}}), LblRefused{{}}(VarC:SortString{{}}))) [priority{{}}(\"10\")]"
        );
        let _ = writeln!(
            out,
            "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({res_sym}{{}}(VarTr:SortVal{{}}, VarH:SortVal{{}}), {run_sym}{{}}(LblStepTapes{{}}(LblListLast{{}}(VarTr:SortVal{{}})), LblStepState{{}}(LblListLast{{}}(VarTr:SortVal{{}})), VarTr:SortVal{{}}, \\dv{{SortInt{{}}}}(\"200000\"), VarH:SortVal{{}}))) [priority{{}}(\"50\")]"
        );
    }
}

fn emit_trace_input_kore(
    out: &mut String,
    emitted_syms: &mut BTreeSet<String>,
    kctx: &mut KoreEmitCtx<'_>,
    m: &CoreMachine,
    rule: &RuleDecl,
) {
    let m_id = sanitize_id(&m.name);
    let r_id = sanitize_id(&rule.name);
    let ti_sym = format!("LblTraceInput{m_id}R{r_id}");
    let in_sym = format!("LblInput{m_id}R{r_id}");
    let chk_sym = format!("LblTraceInputChk{m_id}R{r_id}");
    if !emitted_syms.insert(ti_sym.clone()) {
        return;
    }
    let n_in = usize::from(rule.input.is_some()) + rule.extra_inputs.len();
    let arg_vars: Vec<String> = (0..n_in).map(|i| format!("VarA{i}:SortVal{{}}")).collect();
    let sorts = repeat_sort("SortVal{}", 2 + n_in);
    let _ = writeln!(
        out,
        "  symbol {ti_sym}{{}}({sorts}) : SortVal{{}} [function{{}}()]"
    );
    let _ = writeln!(
        kctx.extra_decls,
        "  symbol {chk_sym}{{}}(SortVal{{}}, SortVal{{}}) : SortVal{{}} [function{{}}()]"
    );
    let mut ref_lhs = vec!["LblRefused{}(VarC:SortString{})".to_owned()];
    ref_lhs.extend(arg_vars.iter().cloned());
    ref_lhs.push("VarH:SortVal{}".to_owned());
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({ti_sym}{{}}({}), LblRefused{{}}(VarC:SortString{{}}))) [priority{{}}(\"10\")]",
        ref_lhs.join(", ")
    );
    let mut ok_lhs = vec!["VarTr:SortVal{}".to_owned()];
    ok_lhs.extend(arg_vars.iter().cloned());
    ok_lhs.push("VarH:SortVal{}".to_owned());
    let mut in_call = vec![
        "LblStepTapes{}(LblListLast{}(VarTr:SortVal{}))".to_owned(),
        "LblStepState{}(LblListLast{}(VarTr:SortVal{}))".to_owned(),
    ];
    in_call.extend(arg_vars);
    in_call.push("VarH:SortVal{}".to_owned());
    let _ = writeln!(
        out,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({ti_sym}{{}}({}), {chk_sym}{{}}({in_sym}{{}}({}), VarTr:SortVal{{}}))) [priority{{}}(\"50\")]",
        ok_lhs.join(", "),
        in_call.join(", ")
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk_sym}{{}}(LblRefused{{}}(VarC:SortString{{}}), VarTr:SortVal{{}}), LblRefused{{}}(VarC:SortString{{}}))) [priority{{}}(\"10\")]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk_sym}{{}}(LblStepStuck{{}}(), VarTr:SortVal{{}}), LblRefused{{}}(\\dv{{SortString{{}}}}(\"input-rule-not-enabled\")))) [priority{{}}(\"40\")]"
    );
    let _ = writeln!(
        kctx.extra_axioms,
        "  axiom{{R}} \\implies{{R}}(\\top{{R}}(), \\equals{{SortVal{{}}, R}}({chk_sym}{{}}(LblStepOk{{}}(VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}}), VarTr:SortVal{{}}), LblListPush{{}}(VarTr:SortVal{{}}, LblStepVal{{}}(\\dv{{SortString{{}}}}(\"{}\"), VarNT:SortVal{{}}, VarNS:SortVal{{}}, VarEv:SortVal{{}})))) [priority{{}}(\"45\")]",
        m.name
    );
}
