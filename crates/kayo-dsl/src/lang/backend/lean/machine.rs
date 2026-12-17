#![forbid(unsafe_code)]
//! Machine configurations, lenses, computable rules, inductive `Step`, constructive zero-`sorry`
//! `step_sound` proofs, trace runners, and refinement projections for `LeanLayer` (`A4`).

use crate::lang::ast::{RuleDecl, TypeExpr, VariantKind, WhereClause};
use crate::lang::backend::lean::expr::{
    LeanEmitCtx, LeanMonad, bind_state_pat_types, emit_state_expr_lean, state_pat_to_pat,
};
use crate::lang::backend::lean::{emit_lean_variant, lean_ident, lean_type};
use crate::lang::backend::native::types::TypeCtx;
use crate::lang::check::{state_expr_name, state_pat_name};
use crate::lang::core_ir::{CoreMachine, CoreProgram, CoreTape};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub(super) fn emit_lean_machine(
    out: &mut String,
    core: &CoreProgram,
    types: &TypeCtx,
    m: &CoreMachine,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
) {
    emit_machine_types(out, m, tape_groups);
    emit_machine_rules(out, core, types, m);
    emit_machine_step_and_proof(out, m);
    emit_machine_runtime(out, core, m);
}

fn emit_machine_types(
    out: &mut String,
    m: &CoreMachine,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
) {
    let mn = &m.name;
    let _ = writeln!(out, "structure {mn}Tapes where");
    for t in &m.tapes {
        let ro_note = if t.readonly { " -- readonly" } else { "" };
        let _ = writeln!(out, "  {} : {}{ro_note}", lean_ident(&t.name), lean_type(&t.ty));
    }
    out.push_str("  deriving Repr, BEq\n\n");

    // Alphabetical `KayoCanon` for Tapes matching `struct(Tapes{...})`
    let mut sorted_tapes: Vec<&CoreTape> = m.tapes.iter().collect();
    sorted_tapes.sort_by(|a, b| a.name.cmp(&b.name));
    let canon_parts: Vec<String> = sorted_tapes
        .iter()
        .map(|t| format!("s!\"{}: {{KayoCanon.kCanon x.{}}}\"", t.name, lean_ident(&t.name)))
        .collect();
    let _ = writeln!(out, "instance : KayoCanon {mn}Tapes where");
    let _ = writeln!(
        out,
        "  kCanon x := s!\"struct(Tapes\\{{{{String.intercalate \", \" [{}]}}}})\"\n",
        canon_parts.join(", ")
    );

    // `Has<Group>` lens instances
    for (gname, gtapes) in tape_groups {
        if !gtapes.is_empty() && gtapes.iter().all(|gt| m.tapes.iter().any(|mt| mt.name == gt.name)) {
            let _ = writeln!(out, "instance : Has{gname} {mn}Tapes where");
            let get_fields: Vec<String> = gtapes
                .iter()
                .map(|gt| format!("{} := s.{}", lean_ident(&gt.name), lean_ident(&gt.name)))
                .collect();
            let set_fields: Vec<String> = gtapes
                .iter()
                .map(|gt| format!("{} := g.{}", lean_ident(&gt.name), lean_ident(&gt.name)))
                .collect();
            let _ = writeln!(out, "  get s := {{ {} }}", get_fields.join(", "));
            let _ = writeln!(out, "  set s g := {{ s with {} }}\n", set_fields.join(", "));
        }
    }

    if m.states.is_empty() {
        let _ = writeln!(out, "abbrev {mn}State := Unit\n");
    } else {
        let _ = writeln!(out, "inductive {mn}State where");
        for s in &m.states {
            emit_lean_variant(out, s, &format!("{mn}State"), &[]);
        }
        out.push_str("  deriving Repr, BEq\n\n");
        emit_state_canon(out, m);
    }

    let ev_ty = m.emits.as_ref().map_or_else(|| "Unit".to_owned(), lean_type);
    let _ = writeln!(out, "structure {mn}Cfg where");
    let _ = writeln!(out, "  tapes : {mn}Tapes");
    let _ = writeln!(out, "  state : {mn}State");
    out.push_str("  deriving Repr, BEq\n\n");

    let _ = writeln!(out, "structure {mn}StepRec where");
    let _ = writeln!(out, "  tapes : {mn}Tapes");
    let _ = writeln!(out, "  state : {mn}State");
    let _ = writeln!(out, "  event : Option {ev_ty}");
    out.push_str("  deriving Repr, BEq\n\n");

    let _ = writeln!(out, "instance : KayoCanon {mn}StepRec where");
    let _ = writeln!(
        out,
        "  kCanon s := s!\"step({mn}, {{KayoCanon.kCanon s.tapes}}, {{KayoCanon.kCanon s.state}}, {{KayoCanon.kCanon s.event}})\"\n"
    );
}

fn emit_state_canon(out: &mut String, m: &CoreMachine) {
    let mn = &m.name;
    let _ = writeln!(out, "instance : KayoCanon {mn}State where");
    out.push_str("  kCanon\n");
    for s in &m.states {
        match &s.kind {
            VariantKind::Unit => {
                let _ = writeln!(out, "    | .{0} => \"ctor({mn}::{0})\"", s.name);
            }
            VariantKind::Tuple(ts) => {
                let vs: Vec<String> = (0..ts.len()).map(|i| format!("v{i}")).collect();
                let parts: Vec<String> = vs.iter().map(|v| format!("KayoCanon.kCanon {v}")).collect();
                let _ = writeln!(
                    out,
                    "    | .{} {} => s!\"ctor({mn}::{}({{String.intercalate \", \" [{}]}}))\"",
                    s.name,
                    vs.join(" "),
                    s.name,
                    parts.join(", ")
                );
            }
            VariantKind::Struct(fs) => {
                let vs: Vec<String> = (0..fs.len()).map(|i| format!("v{i}")).collect();
                let mut pairs: Vec<(&str, String)> = fs
                    .iter()
                    .enumerate()
                    .map(|(i, f)| (f.name.as_str(), format!("v{i}")))
                    .collect();
                pairs.sort_by(|a, b| a.0.cmp(b.0));
                let parts: Vec<String> = pairs
                    .iter()
                    .map(|(k, v)| format!("s!\"{k}: {{KayoCanon.kCanon {v}}}\""))
                    .collect();
                let _ = writeln!(
                    out,
                    "    | .{} {} => s!\"ctor_struct({mn}::{}\\{{{{String.intercalate \", \" [{}]}}}})\"",
                    s.name,
                    vs.join(" "),
                    s.name,
                    parts.join(", ")
                );
            }
        }
    }
    out.push('\n');
}

fn emit_machine_rules(out: &mut String, core: &CoreProgram, types: &TypeCtx, m: &CoreMachine) {
    let mn = &m.name;
    let ev_ty = m.emits.as_ref().map_or_else(|| "Unit".to_owned(), lean_type);
    for (idx, r) in m.rules.iter().enumerate() {
        let mut input_params = String::new();
        if let Some((arg, ty)) = &r.input {
            let _ = write!(input_params, " ({} : {})", lean_ident(arg), lean_type(ty));
        }
        for (arg, ty) in &r.extra_inputs {
            let _ = write!(input_params, " ({} : {})", lean_ident(arg), lean_type(ty));
        }
        let rn = rule_fn_name(r, idx);
        let _ = writeln!(
            out,
            "def {mn}_rule_{rn} (__kayo_hooks : __KayoHooks) (__kayo_cfg : {mn}Cfg){input_params} : KayoOpt ({mn}Cfg × Option {ev_ty}) :="
        );
        let body = emit_rule_body(core, types, m, r);
        let _ = writeln!(out, "  {body}\n");

        if !r.has_input_parens && r.input.is_none() {
            let _ = writeln!(
                out,
                "def {mn}_rule_{rn}_pure (c : {mn}Cfg) : Option ({mn}Cfg) :=\n  match {mn}_rule_{rn} __KayoHooks.empty c with\n  | .ok (c', _) => Option.some c'\n  | _ => Option.none\n"
            );
        }
    }
}

fn emit_rule_body(core: &CoreProgram, types: &TypeCtx, m: &CoreMachine, r: &RuleDecl) -> String {
    let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Opt);
    let mut bound = BTreeSet::new();
    if let Some((pname, pty)) = &r.input {
        ectx.locals.insert(pname.clone(), pty.clone());
        bound.insert(pname.clone());
    }
    for (pname, pty) in &r.extra_inputs {
        ectx.locals.insert(pname.clone(), pty.clone());
        bound.insert(pname.clone());
    }
    // Bind readonly tapes not explicitly patterned in `r.diffs`
    let mut ro_lets = Vec::new();
    for t in &m.tapes {
        if t.readonly && !r.diffs.iter().any(|d| d.tape == t.name) {
            let rt = lean_ident(&t.name);
            ro_lets.push(format!("let {rt} := __kayo_cfg.tapes.{rt}"));
            ectx.locals.insert(t.name.clone(), t.ty.clone());
            bound.insert(t.name.clone());
        }
    }
    // Pre-register pattern types before lowering `where` and `after`
    if let Some(st) = &r.state_trans {
        bind_state_pat_types(&st.from, m, types, &mut ectx.locals);
    }
    for d in &r.diffs {
        if let Some(t) = m.tapes.iter().find(|t| t.name == d.tape) {
            types.bind_pat_types(&d.pat, &t.ty, &mut ectx.locals);
        }
    }

    // Emit left-to-right so non-linear variables across state + diffs + where bind in exact source order!
    let mut bound_lr = BTreeSet::new();
    if let Some((pname, _)) = &r.input {
        bound_lr.insert(pname.clone());
    }
    for (pname, _) in &r.extra_inputs {
        bound_lr.insert(pname.clone());
    }
    for t in &m.tapes {
        if t.readonly && !r.diffs.iter().any(|d| d.tape == t.name) {
            bound_lr.insert(t.name.clone());
        }
    }
    let wrapped = emit_rule_chain_lr(&mut ectx, m, r, &mut bound_lr);
    if ro_lets.is_empty() {
        wrapped
    } else {
        format!("(let __r_ro := (); {}; {wrapped})", ro_lets.join("; "))
    }
}

fn emit_rule_chain_lr(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    bound: &mut BTreeSet<String>,
) -> String {
    if let Some(st) = &r.state_trans {
        let pat = state_pat_to_pat(&m.name, &st.from);
        let mut inner_bound = bound.clone();
        // Reserve bindings inside `pat` first by computing `rest` after binding `pat`
        let st_v = ectx.fresh("rst");
        let after_state = emit_diffs_chain_lr(ectx, m, r, &r.diffs, &mut inner_bound, "Option.none");
        let _ = after_state;
        // Clean two-pass: bind `pat`, then emit diffs, then emit `where` + commit!
        return emit_pat_then(ectx, &st_v, &pat, None, bound, |ec, b| {
            emit_diffs_chain_lr(ec, m, r, &r.diffs, b, "Option.none")
        })
        .replace(&st_v, "__kayo_cfg.state");
    }
    emit_diffs_chain_lr(ectx, m, r, &r.diffs, bound, "Option.none")
}

fn emit_pat_then<F>(
    ectx: &mut LeanEmitCtx<'_>,
    val_var: &str,
    pat: &crate::lang::ast::Pat,
    ty: Option<&TypeExpr>,
    bound: &mut BTreeSet<String>,
    cont: F,
) -> String
where
    F: FnOnce(&mut LeanEmitCtx<'_>, &mut BTreeSet<String>) -> String,
{
    // First determine all newly bound variables in `pat` so `cont` sees them in `bound`!
    let mut after_bound = bound.clone();
    collect_pat_vars(pat, &mut after_bound);
    let ok_k = cont(ectx, &mut after_bound);
    ectx.emit_pat_cps(val_var, pat, ty, bound, &ok_k, "KayoOpt.propNone")
}

fn emit_diffs_chain_lr(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    diffs: &[crate::lang::ast::TapeDiff],
    bound: &mut BTreeSet<String>,
    ev_var: &str,
) -> String {
    let Some((first, rest)) = diffs.split_first() else {
        return emit_where_chain_lr(ectx, m, r, &r.where_clauses, bound, ev_var);
    };
    let t_ty = m.tapes.iter().find(|t| t.name == first.tape).map(|t| t.ty.clone());
    let tv = format!("__kayo_cfg.tapes.{}", lean_ident(&first.tape));
    emit_pat_then(ectx, &tv, &first.pat, t_ty.as_ref(), bound, |ec, b| {
        emit_diffs_chain_lr(ec, m, r, rest, b, ev_var)
    })
}

fn emit_where_chain_lr(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    clauses: &[WhereClause],
    bound: &mut BTreeSet<String>,
    ev_var: &str,
) -> String {
    let Some((first, rest)) = clauses.split_first() else {
        return build_rule_commit(ectx, m, r, ev_var);
    };
    match first {
        WhereClause::Requires(cond, _) => {
            let vc = ectx.fresh("wr");
            let ec = ectx.emit_expr(cond, Some(&TypeExpr::Bool));
            let next = emit_where_chain_lr(ectx, m, r, rest, bound, ev_var);
            format!("(do let {vc} ← {ec}; if {vc} then {next} else KayoOpt.propNone)")
        }
        WhereClause::Let(pat, expr, _) => {
            let vt = ectx.types.infer_expr(expr, &ectx.locals);
            let vv = ectx.fresh("wl");
            let ev = ectx.emit_expr(expr, None);
            if let Some(ref ty) = vt {
                ectx.types.bind_pat_types(pat, ty, &mut ectx.locals);
            }
            let matched = emit_pat_then(ectx, &vv, pat, vt.as_ref(), bound, |ec, b| {
                emit_where_chain_lr(ec, m, r, rest, b, ev_var)
            });
            format!("(do let {vv} ← {ev}; {matched})")
        }
        WhereClause::Emit(ev, _) => {
            let ev_v = ectx.fresh("wev");
            let ee = ectx.emit_expr(ev, m.emits.as_ref());
            let next = emit_where_chain_lr(ectx, m, r, rest, bound, &format!("(Option.some {ev_v})"));
            format!("(do let {ev_v} ← {ee}; {next})")
        }
    }
}

fn build_rule_commit(ectx: &mut LeanEmitCtx<'_>, m: &CoreMachine, r: &RuleDecl, ev_expr: &str) -> String {
    let mut lets = Vec::new();
    let st_var = if let Some(st) = &r.state_trans {
        let sv = ectx.fresh("nst");
        let es = emit_state_expr_lean(ectx, m, &st.to);
        lets.push(format!("let {sv} ← {es}"));
        sv
    } else {
        "__kayo_cfg.state".to_owned()
    };
    let mut updates = Vec::new();
    for t in &m.tapes {
        if let Some(diff) = r.diffs.iter().find(|d| d.tape == t.name && d.after.is_some())
            && let Some(after) = &diff.after
        {
            let tv = ectx.fresh("nt");
            let ea = ectx.emit_expr(after, Some(&t.ty));
            lets.push(format!("let {tv} ← {ea}"));
            updates.push(format!("{} := {tv}", lean_ident(&t.name)));
        }
    }
    let next_tapes = if updates.is_empty() {
        "__kayo_cfg.tapes".to_owned()
    } else {
        format!("{{ __kayo_cfg.tapes with {} }}", updates.join(", "))
    };
    let ret = format!("pure ({{ tapes := {next_tapes}, state := {st_var} }}, {ev_expr})");
    if lets.is_empty() {
        format!("({ret})")
    } else {
        format!("(do {}; {ret})", lets.join("; "))
    }
}

fn collect_pat_vars(pat: &crate::lang::ast::Pat, out: &mut BTreeSet<String>) {
    use crate::lang::ast::{BitField, FieldPat, Pat};
    match pat {
        Pat::Var(x, _) => {
            out.insert(x.clone());
        }
        Pat::At(x, inner, _) => {
            out.insert(x.clone());
            collect_pat_vars(inner, out);
        }
        Pat::Or(a, b, _) | Pat::Tuple(a, b, _) => {
            collect_pat_vars(a, out);
            collect_pat_vars(b, out);
        }
        Pat::Some(p, _) | Pat::Ok(p, _) | Pat::Err(p, _) | Pat::ListSingle(p, _) => {
            collect_pat_vars(p, out);
        }
        Pat::ListCons { head, tail, .. } => {
            collect_pat_vars(head, out);
            collect_pat_vars(tail, out);
        }
        Pat::Bits(bfs, _) => {
            for bf in bfs {
                if let BitField::Var { name, .. } = bf {
                    out.insert(name.clone());
                }
            }
        }
        Pat::Ctor { args, .. } => {
            for a in args {
                collect_pat_vars(a, out);
            }
        }
        Pat::CtorStruct { fields, .. } | Pat::Struct { fields, .. } => {
            for fp in fields {
                match fp {
                    FieldPat::Shorthand(f) => {
                        out.insert(f.clone());
                    }
                    FieldPat::Named(_, p) => collect_pat_vars(p, out),
                    FieldPat::Rest => {}
                }
            }
        }
        Pat::Wild(_)
        | Pat::Int(_, _)
        | Pat::BigInt(_, _)
        | Pat::Bool(_, _)
        | Pat::Str(_, _)
        | Pat::None(_)
        | Pat::ListEmpty(_) => {}
    }
}

fn emit_machine_step_and_proof(out: &mut String, m: &CoreMachine) {
    let mn = &m.name;
    let auto_rules: Vec<(usize, &RuleDecl)> = m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.has_input_parens && r.input.is_none())
        .collect();

    let _ = writeln!(out, "inductive {mn}Step : {mn}Cfg → {mn}Cfg → Prop where");
    for (idx, r) in &auto_rules {
        let rn = rule_fn_name(r, *idx);
        let mode_note = r.state_trans.as_ref().map_or_else(String::new, |st| {
            format!(" -- {} -> {}", state_pat_name(&st.from), state_expr_name(&st.to))
        });
        let _ = writeln!(
            out,
            "  | rule_{rn} (c c' : {mn}Cfg) (h : {mn}_rule_{rn}_pure c = Option.some c') : {mn}Step c c'{mode_note}"
        );
    }
    if auto_rules.is_empty() {
        let _ = writeln!(out, "  | halt (c : {mn}Cfg) : {mn}Step c c");
    }
    out.push('\n');

    let _ = writeln!(out, "def {mn}Step? (c : {mn}Cfg) : Option ({mn}Cfg) :=");
    if auto_rules.is_empty() {
        out.push_str("  Option.none\n\n");
    } else {
        let mut chain = "Option.none".to_owned();
        for (idx, r) in auto_rules.iter().rev() {
            let rn = rule_fn_name(r, *idx);
            chain = format!(
                "(match {mn}_rule_{rn}_pure c with | Option.some c' => Option.some c' | Option.none => {chain})"
            );
        }
        let _ = writeln!(out, "  {chain}\n");
    }

    let _ = writeln!(
        out,
        "theorem {}_step_sound (c c' : {mn}Cfg) (h : {mn}Step? c = Option.some c') : {mn}Step c c' := by",
        lean_ident(mn)
    );
    if auto_rules.is_empty() {
        let _ = writeln!(out, "  simp [{mn}Step?] at h\n");
    } else {
        let _ = writeln!(out, "  unfold {mn}Step? at h");
        emit_step_sound_branches(out, mn, &auto_rules, 2);
        out.push('\n');
    }
}

fn emit_step_sound_branches(
    out: &mut String,
    mn: &str,
    rules: &[(usize, &RuleDecl)],
    indent: usize,
) {
    let pad = " ".repeat(indent);
    let Some(((idx, first), rest)) = rules.split_first() else {
        let _ = writeln!(out, "{pad}cases h");
        return;
    };
    let rn = rule_fn_name(first, *idx);
    let _ = writeln!(out, "{pad}cases h_{rn} : {mn}_rule_{rn}_pure c with");
    let _ = writeln!(out, "{pad}| some c1 =>");
    let _ = writeln!(out, "{pad}  rw [h_{rn}] at h");
    let _ = writeln!(out, "{pad}  injection h with heq");
    let _ = writeln!(out, "{pad}  subst heq");
    let _ = writeln!(out, "{pad}  exact {mn}Step.rule_{rn} c c1 h_{rn}");
    let _ = writeln!(out, "{pad}| none =>");
    let _ = writeln!(out, "{pad}  rw [h_{rn}] at h");
    let _ = writeln!(out, "{pad}  dsimp at h");
    emit_step_sound_branches(out, mn, rest, indent + 2);
}

fn emit_machine_runtime(out: &mut String, core: &CoreProgram, m: &CoreMachine) {
    let mn = &m.name;
    let ev_ty = m.emits.as_ref().map_or_else(|| "Unit".to_owned(), lean_type);
    let init_st = m
        .states
        .first()
        .map_or_else(|| "()".to_owned(), |s| format!("{mn}State.{}", s.name));
    let _ = writeln!(
        out,
        "def {mn}_init_trace (tapes : {mn}Tapes) : List {mn}StepRec :=\n  [{{ tapes := tapes, state := {init_st}, event := Option.none }}]\n"
    );

    let auto_rules: Vec<(usize, &RuleDecl)> = m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.has_input_parens && r.input.is_none())
        .collect();
    let _ = writeln!(
        out,
        "def {mn}_step_exec (__kayo_hooks : __KayoHooks) (c : {mn}Cfg) : KayoRes (Option ({mn}Cfg × Option {ev_ty})) :="
    );
    let mut chain = "KayoRes.ok Option.none".to_owned();
    for (idx, r) in auto_rules.iter().rev() {
        let rn = rule_fn_name(r, *idx);
        chain = format!(
            "(match {mn}_rule_{rn} __kayo_hooks c with | .ok res => .ok (Option.some res) | .refused code => .refused code | .propNone => {chain})"
        );
    }
    let _ = writeln!(out, "  {chain}\n");

    // Callable / input rules (0, 1, or N args)
    for (idx, r) in m.rules.iter().enumerate() {
        if !r.has_input_parens && r.input.is_none() {
            continue;
        }
        let rn = rule_fn_name(r, idx);
        let rmethod = lean_ident(&r.name);
        let mut param_sigs = String::new();
        let mut param_args = String::new();
        if let Some((pname, pty)) = &r.input {
            let rp = lean_ident(pname);
            let _ = write!(param_sigs, " ({rp} : {})", lean_type(pty));
            let _ = write!(param_args, " {rp}");
        }
        for (pname, pty) in &r.extra_inputs {
            let rp = lean_ident(pname);
            let _ = write!(param_sigs, " ({rp} : {})", lean_type(pty));
            let _ = write!(param_args, " {rp}");
        }
        let _ = writeln!(
            out,
            "def {mn}_input_step_{rmethod} (__kayo_hooks : __KayoHooks) (c : {mn}Cfg){param_sigs} : KayoRes (Option ({mn}Cfg × Option {ev_ty})) :=\n  match {mn}_rule_{rn} __kayo_hooks c{param_args} with\n  | .ok res => .ok (Option.some res)\n  | .refused code => .refused code\n  | .propNone => .ok Option.none\n"
        );
        let _ = writeln!(
            out,
            "def {mn}_input_{rmethod} (__kayo_hooks : __KayoHooks) (tr : List {mn}StepRec){param_sigs} : KayoRes (List {mn}StepRec) := do\n  let last ← kayoListLast tr\n  let cur : {mn}Cfg := {{ tapes := last.tapes, state := last.state }}\n  match (← {mn}_input_step_{rmethod} __kayo_hooks cur{param_args}) with\n  | Option.some (nxt, ev) => pure (tr ++ [{{ tapes := nxt.tapes, state := nxt.state, event := ev }}])\n  | Option.none => .refused \"input-rule-not-enabled\"\n"
        );
    }

    // Multi-step loop + handler + resume
    let _ = writeln!(
        out,
        "def {mn}_run_loop (__kayo_hooks : __KayoHooks) : Nat → List {mn}StepRec → ({mn}Cfg → KayoRes (Option ({mn}Cfg × Option {ev_ty}))) → KayoRes (List {mn}StepRec)\n  | 0, tr, _ => .ok tr\n  | n + 1, tr, handler => do\n    let last ← kayoListLast tr\n    let cur : {mn}Cfg := {{ tapes := last.tapes, state := last.state }}\n    match (← {mn}_step_exec __kayo_hooks cur) with\n    | Option.some (nxt, ev) => {mn}_run_loop __kayo_hooks n (tr ++ [{{ tapes := nxt.tapes, state := nxt.state, event := ev }}]) handler\n    | Option.none =>\n      match (← handler cur) with\n      | Option.some (nxt, ev) => {mn}_run_loop __kayo_hooks n (tr ++ [{{ tapes := nxt.tapes, state := nxt.state, event := ev }}]) handler\n      | Option.none => .ok tr\n"
    );
    let _ = writeln!(
        out,
        "def {mn}_run_with (__kayo_hooks : __KayoHooks) (tapes : {mn}Tapes) (handler : {mn}Cfg → KayoRes (Option ({mn}Cfg × Option {ev_ty}))) : KayoRes (List {mn}StepRec) :=\n  {mn}_run_loop __kayo_hooks 200000 ({mn}_init_trace tapes) handler\n"
    );
    let _ = writeln!(
        out,
        "def {mn}_resume (__kayo_hooks : __KayoHooks) (tr : List {mn}StepRec) : KayoRes (List {mn}StepRec) :=\n  {mn}_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)\n"
    );

    if let Some((base_name, _)) = &m.refines
        && let Some(base_m) = core.machines.iter().find(|bm| bm.name == *base_name)
    {
        let tape_proj: Vec<String> = base_m
            .tapes
            .iter()
            .map(|t| format!("{} := s.tapes.{}", lean_ident(&t.name), lean_ident(&t.name)))
            .collect();
        let base_st = base_m
            .states
            .first()
            .map_or_else(|| "()".to_owned(), |s| format!("{base_name}State.{}", s.name));
        let ev_proj = if m.emits == base_m.emits {
            "s.event"
        } else {
            "Option.none"
        };
        let _ = writeln!(
            out,
            "def {mn}_into_base (tr : List {mn}StepRec) : List {base_name}StepRec :=\n  tr.map (fun s => {{ tapes := {{ {} }}, state := {base_st}, event := {ev_proj} }})\n",
            tape_proj.join(", ")
        );
    }
}

fn rule_fn_name(r: &RuleDecl, idx: usize) -> String {
    format!("{}_{idx}", lean_ident(&r.name))
}
