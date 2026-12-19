#![forbid(unsafe_code)]
//! Machine configurations, lenses, computable rules, inductive `Step`, constructive zero-`sorry`
//! `step_sound` proofs, trace runners, and refinement projections for `LeanLayer` (`A4`).

use super::TypeCtx;
use crate::lang::backend::lean::expr::{
    LeanEmitCtx, LeanMonad, bind_state_pat_types, emit_state_expr_lean, state_pat_to_pat,
};
use crate::lang::backend::lean::{emit_lean_variant, lean_ident, lean_type};
use crate::lang::core_ir::{RuleDecl, TypeExpr, VariantKind, WhereClause};

use crate::lang::core_ir::{CoreMachine, CoreProgram, CoreTape};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

pub(super) fn emit_lean_machine(
    out: &mut String,
    core: &CoreProgram,
    types: &TypeCtx,
    m: &CoreMachine,
    types_emitted: bool,
) {
    if !types_emitted {
        emit_machine_types(out, m, &core.tape_groups);
    }
    if core
        .structs
        .iter()
        .any(|s| s.name == format!("{}__Inst", m.name))
    {
        emit_instance_bridge(out, m);
    }
    emit_machine_rules(out, core, types, m);
    emit_machine_step_and_proof(out, m);
    emit_machine_runtime(out, core, m);
}

fn emit_instance_bridge(out: &mut String, m: &CoreMachine) {
    let n = &m.name;
    let mut cfg_state = "()".to_owned();
    let mut inst_fields = vec![];
    let mut proof = "rfl".to_owned();
    if !m.states.is_empty() {
        let mut arms = String::new();
        for v in &m.states {
            let count = match &v.kind {
                VariantKind::Unit => 0,
                VariantKind::Tuple(ts) => ts.len(),
                VariantKind::Struct(fs) => fs.len(),
            };
            let mut pat = format!(".{}", v.name);
            for i in 0..count {
                let _ = write!(pat, " x{i}");
            }
            let _ = write!(arms, " | {pat} => {pat}");
        }
        cfg_state = format!("(match i.__state with{arms})");
        inst_fields.push(format!("(match c.state with{arms})"));
        proof = format!(
            "by rcases i with ⟨s{}⟩; cases s <;> rfl",
            ", _".repeat(m.tapes.len())
        );
    }
    let mut tapes = vec![];
    for t in &m.tapes {
        let f = lean_ident(&t.name);
        tapes.push(format!("i.{f}"));
        inst_fields.push(format!("c.tapes.{f}"));
    }
    let _ = writeln!(
        out,
        r"
def {n}__Inst.toCfg (i : {n}__Inst) : {n}Cfg := ⟨⟨{}⟩, {cfg_state}⟩
def {n}Cfg.toInst (c : {n}Cfg) : {n}__Inst := ⟨{}⟩

@[simp] theorem {n}Cfg.toCfg_toInst (c : {n}Cfg) : c.toInst.toCfg = c := by
  rcases c with ⟨_, s⟩
  cases s <;> rfl

@[simp] theorem {n}__Inst.toInst_toCfg (i : {n}__Inst) : i.toCfg.toInst = i := {proof}
",
        tapes.join(", "),
        inst_fields.join(", ")
    );
}

pub(super) fn emit_machine_types(
    out: &mut String,
    m: &CoreMachine,
    tape_groups: &BTreeMap<String, Vec<CoreTape>>,
) {
    let mn = &m.name;
    let _ = writeln!(out, "structure {mn}Tapes where");
    for t in &m.tapes {
        let ro_note = if t.readonly { " -- readonly" } else { "" };
        let _ = writeln!(
            out,
            "  {} : {}{ro_note}",
            lean_ident(&t.name),
            lean_type(&t.ty)
        );
    }
    out.push_str("  deriving Repr, BEq\n\n");

    // Alphabetical `KayoCanon` for Tapes matching `struct(Tapes{...})`
    let mut sorted_tapes: Vec<&CoreTape> = m.tapes.iter().collect();
    sorted_tapes.sort_by(|a, b| a.name.cmp(&b.name));
    let canon_parts: Vec<String> = sorted_tapes
        .iter()
        .map(|t| {
            format!(
                "s!\"{}: {{KayoCanon.kCanon x.{}}}\"",
                t.name,
                lean_ident(&t.name)
            )
        })
        .collect();
    let _ = writeln!(out, "instance : KayoCanon {mn}Tapes where");
    let _ = writeln!(
        out,
        "  kCanon x := s!\"struct(Tapes\\{{{{String.intercalate \", \" [{}]}}}})\"\n",
        canon_parts.join(", ")
    );

    // `Has<Group>` lens instances
    for (gname, gtapes) in tape_groups {
        if !gtapes.is_empty()
            && gtapes
                .iter()
                .all(|gt| m.tapes.iter().any(|mt| mt.name == gt.name))
        {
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

    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), lean_type);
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
                let parts: Vec<String> =
                    vs.iter().map(|v| format!("KayoCanon.kCanon {v}")).collect();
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
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), lean_type);
    for (idx, r) in m.rules.iter().enumerate() {
        let prefix = super::super::rule_arg_prefix(m, r);
        let mut input_params = String::new();
        if let Some((arg, ty)) = &r.input {
            let _ = write!(input_params, " ({prefix}{arg} : {})", lean_type(ty));
        }
        for (arg, ty) in &r.extra_inputs {
            let _ = write!(input_params, " ({prefix}{arg} : {})", lean_type(ty));
        }
        let rn = rule_fn_name(r, idx);
        let _ = writeln!(
            out,
            "def {mn}_rule_{rn} (__kayo_hooks : __KayoHooks) (__kayo_cfg : {mn}Cfg){input_params} : KayoRule ({mn}Cfg × Option {ev_ty}) :="
        );
        let body = emit_rule_body(core, types, m, r);
        let _ = writeln!(out, "  {body}\n");
    }
}

fn emit_rule_body(core: &CoreProgram, types: &TypeCtx, m: &CoreMachine, r: &RuleDecl) -> String {
    let mut ectx = LeanEmitCtx::new(core, types, LeanMonad::Opt);
    let mut lets = Vec::new();
    for t in &m.tapes {
        let rt = lean_ident(&t.name);
        lets.push(format!("let {rt} := __kayo_cfg.tapes.{rt}"));
        ectx.locals.insert(t.name.clone(), t.ty.clone());
    }
    for d in &r.diffs {
        if let Some(t) = m.tapes.iter().find(|t| t.name == d.tape) {
            types.bind_pat_types(&d.pat, &t.ty, &mut ectx.locals);
        }
    }
    if let Some(st) = &r.state_trans {
        bind_state_pat_types(&st.from, m, types, &mut ectx.locals);
    }
    for (n, t) in r.input.iter().chain(&r.extra_inputs) {
        ectx.locals.insert(n.clone(), t.clone());
    }
    let body = emit_diffs_chain_lr(
        &mut ectx,
        m,
        r,
        &r.diffs,
        &mut BTreeSet::new(),
        "Option.none",
    );
    if lets.is_empty() {
        body
    } else {
        format!("({}; {body})", lets.join("; "))
    }
}

fn emit_rule_params(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    ev_var: &str,
) -> String {
    let prefix = super::super::rule_arg_prefix(m, r);
    let mut body = emit_where_chain_lr(ectx, m, r, &r.where_clauses, ev_var);
    for (n, _) in r.input.iter().chain(&r.extra_inputs) {
        let id = lean_ident(n);
        body = format!("(let {id} := {prefix}{n}; {body})");
    }
    body
}

fn emit_pat_then<F>(
    ectx: &mut LeanEmitCtx<'_>,
    val_var: &str,
    pat: &crate::lang::core_ir::Pat,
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
    ectx.emit_pat_cps(val_var, pat, ty, bound, &ok_k, "KayoRule.propNone")
}

fn emit_diffs_chain_lr(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    diffs: &[crate::lang::core_ir::TapeDiff],
    bound: &mut BTreeSet<String>,
    ev_var: &str,
) -> String {
    let Some((first, rest)) = diffs.split_first() else {
        if let Some(st) = &r.state_trans {
            let pat = state_pat_to_pat(&m.name, &st.from);
            return emit_pat_then(
                ectx,
                "__kayo_cfg.state",
                &pat,
                None,
                &mut BTreeSet::new(),
                |ec, _| emit_rule_params(ec, m, r, ev_var),
            );
        }
        return emit_rule_params(ectx, m, r, ev_var);
    };
    let t_ty = m
        .tapes
        .iter()
        .find(|t| t.name == first.tape)
        .map(|t| t.ty.clone());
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
    ev_var: &str,
) -> String {
    let Some((first, rest)) = clauses.split_first() else {
        return build_rule_commit(ectx, m, r, ev_var);
    };
    match first {
        WhereClause::Requires(cond) => {
            let vc = ectx.fresh("wr");
            let ec = ectx.emit_expr(cond, Some(&TypeExpr::Bool));
            let next = emit_where_chain_lr(ectx, m, r, rest, ev_var);
            format!("(do let {vc} ← {ec}; if {vc} then {next} else KayoRule.propNone)")
        }
        WhereClause::Let(pat, expr) => {
            let vt = expr.ty().repr();
            let vv = ectx.fresh("wl");
            let ev = ectx.emit_expr(expr, None);
            if let Some(ref ty) = vt {
                ectx.types.bind_pat_types(pat, ty, &mut ectx.locals);
            }
            let matched = emit_pat_then(
                ectx,
                &vv,
                pat,
                vt.as_ref(),
                &mut BTreeSet::new(),
                |ec, _| emit_where_chain_lr(ec, m, r, rest, ev_var),
            );
            format!("(do let {vv} ← {ev}; {matched})")
        }
        WhereClause::Emit(ev) => {
            let ev_v = ectx.fresh("wev");
            let ee = ectx.emit_expr(ev, m.emits.as_ref());
            let next = emit_where_chain_lr(ectx, m, r, rest, &format!("(Option.some {ev_v})"));
            format!("(do let {ev_v} ← {ee}; {next})")
        }
    }
}

fn build_rule_commit(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    ev_expr: &str,
) -> String {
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
        if !t.readonly
            && let Some(diff) = r
                .diffs
                .iter()
                .find(|d| d.tape == t.name && d.after.is_some())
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

use super::super::collect_pat_vars;

// Each constructor requires a successful rule and evidence that all
// preceding automatic rules skipped. The proofs peel or reconstruct one
// dispatch per skip. A refusal or timeout never enables the next rule.
fn emit_machine_step_and_proof(out: &mut String, m: &CoreMachine) {
    let n = &m.name;
    let ev = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), lean_type);
    let rules = m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.has_input_parens && r.input.is_none())
        .map(|(i, r)| rule_fn_name(r, i))
        .collect::<Vec<_>>();
    let _ = writeln!(
        out,
        "inductive {n}Step (hooks : __KayoHooks) : {n}Cfg → Option {ev} → {n}Cfg → Prop where"
    );
    let mut prior = String::new();
    let mut chain = "KayoRule.propNone".to_owned();
    let mut sound = String::new();
    let mut complete = String::new();
    let mut args = String::new();
    let mut proof = String::new();
    for rn in rules.iter().rev() {
        chain = format!("(kayoDispatch ({n}_rule_{rn} hooks c) (fun _ => {chain}))");
    }
    for (i, rn) in rules.iter().enumerate() {
        let call = format!("{n}_rule_{rn} hooks c");
        let _ = writeln!(
            out,
            "  | rule_{rn} {{c c' : {n}Cfg}} {{ev : Option {ev}}}{prior} (hit : {call} = .ok (c', ev)) : {n}Step hooks c ev c'"
        );
        let _ = writeln!(
            sound,
            "  rcases kayoDispatch_ok.mp h with hit | ⟨skip{i}, h⟩\n  · exact .rule_{rn}{args} hit"
        );
        let _ = writeln!(
            complete,
            "  | rule_{rn}{args} hit => exact {proof}(kayoDispatch_ok.mpr (.inl hit)){}",
            "⟩))".repeat(i)
        );
        let _ = write!(prior, " (skip{i} : {call} = .propNone)");
        let _ = write!(args, " skip{i}");
        let _ = write!(proof, "(kayoDispatch_ok.mpr (.inr ⟨skip{i}, ");
    }

    let _ = writeln!(
        out,
        r"
def {n}_step_fn (hooks : __KayoHooks) (c : {n}Cfg) : KayoRule ({n}Cfg × Option {ev}) :=
  {chain}

section
variable {{hooks : __KayoHooks}} {{c c' c₁ c₂ : {n}Cfg}} {{ev ev₁ ev₂ : Option {ev}}}

theorem {n}_step_sound (h : {n}_step_fn hooks c = .ok (c', ev)) : {n}Step hooks c ev c' := by
  unfold {n}_step_fn at h
{sound}  cases h

theorem {n}_step_complete (h : {n}Step hooks c ev c') : {n}_step_fn hooks c = .ok (c', ev) := by
  unfold {n}_step_fn
  {cases}
{complete}
theorem {n}_step_deterministic (a : {n}Step hooks c ev₁ c₁) (b : {n}Step hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj (({n}_step_complete a).symm.trans ({n}_step_complete b)))

def {n}StepRel (hooks : __KayoHooks) (c c' : {n}Cfg) : Prop := ∃ ev, {n}Step hooks c ev c'

theorem {n}_deterministic (hooks : __KayoHooks) : Deterministic ({n}StepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact ({n}_step_deterministic h k).1

abbrev {n}Star (hooks : __KayoHooks) := Star ({n}StepRel hooks)
abbrev {n}Preserved (hooks : __KayoHooks) := Preserved ({n}StepRel hooks)
abbrev {n}Progress (hooks : __KayoHooks) := Progress ({n}StepRel hooks)
end
",
        cases = if rules.is_empty() {
            "cases h"
        } else {
            "cases h with"
        }
    );
    emit_readonly_proofs(out, m, &rules);
}

fn emit_readonly_proofs(out: &mut String, m: &CoreMachine, rules: &[String]) {
    let n = &m.name;
    let tapes = m
        .tapes
        .iter()
        .filter(|t| t.readonly)
        .map(|t| lean_ident(&t.name))
        .collect::<Vec<_>>();
    if tapes.is_empty() {
        return;
    }
    let project = |c: &str| {
        let fields = tapes
            .iter()
            .map(|t| format!("{c}.tapes.{t}"))
            .collect::<Vec<_>>();
        if fields.len() == 1 {
            fields[0].clone()
        } else {
            format!("({})", fields.join(", "))
        }
    };
    let (before, after, current) = (project("a"), project("b"), project("c"));
    for (index, rule) in m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.has_input_parens || r.input.is_some())
    {
        let rn = rule_fn_name(rule, index);
        let mut params = String::new();
        let mut args = String::new();
        for (i, (_, ty)) in rule.input.iter().chain(&rule.extra_inputs).enumerate() {
            let _ = write!(params, " (arg{i} : {})", lean_type(ty));
            let _ = write!(args, " arg{i}");
        }
        let _ = writeln!(
            out,
            r"
theorem {n}_{rn}_readonly_input (hooks : __KayoHooks) (a b : {n}Cfg){params} (ev)
    (hit : {n}_rule_{rn} hooks a{args} = .ok (b, ev)) : {after} = {before} := by
  dsimp only [{n}_rule_{rn}, Bind.bind, pure] at hit
  repeat' split at hit
  all_goals cases hit <;> rfl"
        );
    }
    let _ = writeln!(
        out,
        r"
theorem {n}_readonly_step (hooks : __KayoHooks) (a b : {n}Cfg) (h : {n}StepRel hooks a b) :
    {after} = {before} := by
  obtain ⟨_, fired⟩ := h
  cases fired"
    );
    for (i, rn) in rules.iter().enumerate() {
        let _ = writeln!(
            out,
            r"  case rule_{rn}{} hit =>
    dsimp only [{n}_rule_{rn}, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl",
            " _".repeat(i)
        );
    }
    let _ = writeln!(
        out,
        r"
theorem {n}_readonly_star (hooks : __KayoHooks) (a b : {n}Cfg) (h : {n}Star hooks a b) :
    {after} = {before} := by
  exact h.preserved (I := fun c => {current} = {before})
    (fun x y step same => ({n}_readonly_step hooks x y step).trans same) rfl
"
    );
}

fn emit_machine_runtime(out: &mut String, core: &CoreProgram, m: &CoreMachine) {
    let mn = &m.name;
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), lean_type);
    let init_st = m
        .states
        .first()
        .map_or_else(|| "()".to_owned(), |s| format!("{mn}State.{}", s.name));
    let _ = writeln!(
        out,
        "def {mn}_init_trace (tapes : {mn}Tapes) : List {mn}StepRec :=\n  [{{ tapes := tapes, state := {init_st}, event := Option.none }}]\n"
    );

    let _ = writeln!(
        out,
        "def {mn}_step_exec (hooks : __KayoHooks) (c : {mn}Cfg) : Outcome (Option ({mn}Cfg × Option {ev_ty})) :=\n  match {mn}_step_fn hooks c with\n  | .ok r => .ok (some r)\n  | .timeout => .timeout\n  | .refused code => .refused code\n  | .propNone => .ok none\n"
    );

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
            "def {mn}_input_step_{rmethod} (__kayo_hooks : __KayoHooks) (c : {mn}Cfg){param_sigs} : Outcome (Option ({mn}Cfg × Option {ev_ty})) :=\n  match {mn}_rule_{rn} __kayo_hooks c{param_args} with\n  | .ok res => .ok (Option.some res)\n  | .timeout => .timeout\n  | .refused code => .refused code\n  | .propNone => .ok Option.none\n"
        );
        let _ = writeln!(
            out,
            "def {mn}_input_{rmethod} (__kayo_hooks : __KayoHooks) (tr : List {mn}StepRec){param_sigs} : Outcome (List {mn}StepRec) := do\n  let last ← KayoLift.kLift (kayoListLast tr)\n  let cur : {mn}Cfg := {{ tapes := last.tapes, state := last.state }}\n  match (← {mn}_input_step_{rmethod} __kayo_hooks cur{param_args}) with\n  | Option.some (nxt, ev) => pure (tr ++ [{{ tapes := nxt.tapes, state := nxt.state, event := ev }}])\n  | Option.none => .refused \"input-rule-not-enabled\"\n"
        );
    }

    // Multi-step loop + handler + resume
    let _ = writeln!(
        out,
        "def {mn}_run_loop (__kayo_hooks : __KayoHooks) : Nat → List {mn}StepRec → ({mn}Cfg → Outcome (Option ({mn}Cfg × Option {ev_ty}))) → Outcome (List {mn}StepRec)\n  | 0, _, _ => .timeout\n  | n + 1, tr, handler => do\n    let last ← KayoLift.kLift (kayoListLast tr)\n    let cur : {mn}Cfg := {{ tapes := last.tapes, state := last.state }}\n    match (← {mn}_step_exec __kayo_hooks cur) with\n    | Option.some (nxt, ev) => {mn}_run_loop __kayo_hooks n (tr ++ [{{ tapes := nxt.tapes, state := nxt.state, event := ev }}]) handler\n    | Option.none =>\n      match (← handler cur) with\n      | Option.some (nxt, ev) => {mn}_run_loop __kayo_hooks n (tr ++ [{{ tapes := nxt.tapes, state := nxt.state, event := ev }}]) handler\n      | Option.none => .ok tr\n"
    );
    let _ = writeln!(
        out,
        "def {mn}_run_with (__kayo_hooks : __KayoHooks) (tapes : {mn}Tapes) (handler : {mn}Cfg → Outcome (Option ({mn}Cfg × Option {ev_ty}))) : Outcome (List {mn}StepRec) :=\n  {mn}_run_loop __kayo_hooks 200000 ({mn}_init_trace tapes) handler\n"
    );
    let _ = writeln!(
        out,
        "def {mn}_resume (__kayo_hooks : __KayoHooks) (tr : List {mn}StepRec) : Outcome (List {mn}StepRec) :=\n  {mn}_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)\n"
    );

    if let Some(base_name) = &m.refines
        && let Some(base_m) = core.machines.iter().find(|bm| bm.name == *base_name)
    {
        let _ = writeln!(
            out,
            "abbrev {mn}_refines_{base_name} (hooks : __KayoHooks) (Rel : {mn}Cfg → {base_name}Cfg → Prop) :=\n  KayoRefinement ({mn}StepRel hooks) ({base_name}StepRel hooks) Rel\n"
        );
        let tape_proj: Vec<String> = base_m
            .tapes
            .iter()
            .map(|t| format!("{} := s.tapes.{}", lean_ident(&t.name), lean_ident(&t.name)))
            .collect();
        let base_st = base_m.states.first().map_or_else(
            || "()".to_owned(),
            |s| format!("{base_name}State.{}", s.name),
        );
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
