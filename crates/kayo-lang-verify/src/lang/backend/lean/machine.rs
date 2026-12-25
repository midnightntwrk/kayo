#![forbid(unsafe_code)]
//! Machine configurations, lenses, computable rules, inductive `Step`, constructive zero-`sorry`
//! `step_sound` proofs, trace runners, and refinement projections for `LeanLayer` (`A4`).

use super::{ConstGenericUse, LeanUnsupported, TypeCtx};
use crate::lang::backend::lean::expr::{
    LeanEmitCtx, LeanMonad, bind_state_pat_types, emit_state_expr_lean, state_pat_to_pat,
};
use crate::lang::backend::lean::data::mentions_nat;
use crate::lang::backend::lean::{emit_lean_variant, lean_ident, lean_type};
use crate::lang::core_ir::{
    CoreGenericParam, LawBody, RuleDecl, TypeExpr, VariantKind, WhereClause,
};

use crate::lang::core_ir::{CoreMachine, CoreProgram, CoreTape};
use crate::lang::typed_ir::machine_repr_name;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Whether `e` or one of its subexpressions has a type, a type annotation or a generic argument
/// that mentions one of the const `Nat` parameters `nats`.
fn expr_mentions_nat(e: &crate::lang::core_ir::Expr, nats: &BTreeSet<&str>) -> bool {
    use crate::lang::core_ir::{CoreGenericArg, Expr};
    if e.ty().repr().is_some_and(|ty| mentions_nat(&ty, nats)) {
        return true;
    }
    let here = match e {
        Expr::Call { generic_args, .. } => generic_args.iter().any(|a| match a {
            CoreGenericArg::Nat(n) => n.terms().keys().any(|k| nats.contains(k.as_str())),
            CoreGenericArg::Type(ty) => ty.repr().is_some_and(|ty| mentions_nat(&ty, nats)),
        }),
        Expr::Let { ty: Some(ty), .. } => mentions_nat(ty, nats),
        Expr::ConstParam { name, .. } => nats.contains(name.as_str()),
        _ => false,
    };
    let mut found = here;
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        found = found || expr_mentions_nat(child, nats);
    });
    found
}

/// What of machine `m` mentions one of its const `Nat` parameters, if anything does.
fn const_nat_use(m: &CoreMachine) -> Option<String> {
    let nats: BTreeSet<&str> = m
        .generic_params
        .iter()
        .filter(|p| matches!(p, CoreGenericParam::ConstNat { .. }))
        .map(CoreGenericParam::name)
        .collect();
    if nats.is_empty() {
        return None;
    }
    let mentions = |ty: &TypeExpr| mentions_nat(ty, &nats);
    if let Some(t) = m.tapes.iter().find(|t| mentions(&t.ty)) {
        return Some(format!("tape `{}`", t.name));
    }
    for s in &m.states {
        let indexed = match &s.kind {
            VariantKind::Unit => false,
            VariantKind::Tuple(ts) => ts.iter().any(mentions),
            VariantKind::Struct(fs) => fs.iter().any(|f| mentions(&f.ty)),
        };
        if indexed {
            return Some(format!("state `{}`", s.name));
        }
    }
    if m.emits.as_ref().is_some_and(mentions) {
        return Some("emitted event type".to_owned());
    }
    for r in &m.rules {
        let signature = r
            .input
            .iter()
            .chain(&r.extra_inputs)
            .map(|(_, ty)| ty)
            .chain(&r.ret_ty)
            .any(mentions);
        let mut body = false;
        r.for_each_expr(|e| body = body || expr_mentions_nat(e, &nats));
        if signature || body {
            return Some(format!("rule `{}`", r.name));
        }
    }
    None
}

/// Whether `e` or one of its subexpressions reads a const parameter.
fn expr_reads_const_param(e: &crate::lang::core_ir::Expr) -> bool {
    let mut found = matches!(e, crate::lang::core_ir::Expr::ConstParam { .. });
    crate::lang::core_ir::for_each_child(e, &mut |child| {
        found = found || expr_reads_const_param(child);
    });
    found
}

/// Refuses a law over the steps or runs of a machine that reads a const `Nat` parameter of the
/// machine.
///
/// A law is a closed Lean declaration, so the parameter would occur unbound in it, whether or
/// not a rule of the machine reads the parameter.
///
/// # Errors
/// Returns [`LeanUnsupported::ConstGenericMachine`] naming the first such law.
pub(super) fn refuse_const_generic_laws(core: &CoreProgram) -> Result<(), LeanUnsupported> {
    let laws = core
        .laws
        .iter()
        .chain(core.law_groups.iter().flat_map(|g| &g.laws));
    for law in laws {
        let (LawBody::Steps { machine, body, .. } | LawBody::Runs { machine, body, .. }) =
            &law.body
        else {
            continue;
        };
        let nats: BTreeSet<&str> = core
            .machines
            .iter()
            .filter(|m| m.name == *machine)
            .flat_map(|m| &m.generic_params)
            .filter(|p| matches!(p, CoreGenericParam::ConstNat { .. }))
            .map(CoreGenericParam::name)
            .collect();
        if expr_reads_const_param(body) || expr_mentions_nat(body, &nats) {
            return Err(LeanUnsupported::ConstGenericMachine {
                machine: machine.clone(),
                mention: ConstGenericUse::Law(law.name.clone()),
            });
        }
    }
    Ok(())
}

/// Refuses a machine that uses one of its const `Nat` parameters, and a law that does.
///
/// The tapes, states, events and rules of a machine are closed Lean declarations, so a const
/// `Nat` parameter would occur unbound in them. A machine that only declares the parameter is
/// lowered as a closed machine.
///
/// # Errors
/// Returns [`LeanUnsupported::ConstGenericMachine`] naming the first such machine or law.
pub(super) fn refuse_const_generic(core: &CoreProgram) -> Result<(), LeanUnsupported> {
    for m in &core.machines {
        if let Some(what) = const_nat_use(m) {
            return Err(LeanUnsupported::ConstGenericMachine {
                machine: m.name.clone(),
                mention: ConstGenericUse::Member(what),
            });
        }
    }
    refuse_const_generic_laws(core)
}

pub(super) fn emit_lean_machine(
    out: &mut String,
    core: &CoreProgram,
    types: &TypeCtx,
    m: &CoreMachine,
    types_emitted: bool,
) {
    if !types_emitted {
        emit_machine_types(out, core, m, m.state_enum(&core.machines), &core.tape_groups);
    }
    let repr = machine_repr_name(&m.name);
    let has_inst = core.structs.iter().any(|s| s.name == repr);
    if has_inst {
        emit_instance_bridge(out, m);
    }
    emit_machine_rules(out, core, types, m);
    emit_machine_step_and_proof(out, core, m);
    emit_machine_runtime(out, core, m);
    if has_inst && m.hooks.is_empty() {
        emit_instance_step_bridge(out, core, types, m);
    }
}

fn emit_instance_bridge(out: &mut String, m: &CoreMachine) {
    let n = &m.name;
    let inst = machine_repr_name(n);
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
def {inst}.toCfg (i : {inst}) : {n}Cfg := ⟨⟨{}⟩, {cfg_state}⟩
def {n}Cfg.toInst (c : {n}Cfg) : {inst} := ⟨{}⟩

@[simp] theorem {n}Cfg.toCfg_toInst (c : {n}Cfg) : c.toInst.toCfg = c := by
  rcases c with ⟨_, s⟩
  cases s <;> rfl

@[simp] theorem {inst}.toInst_toCfg (i : {inst}) : i.toCfg.toInst = i := {proof}
",
        tapes.join(", "),
        inst_fields.join(", ")
    );
}

#[expect(
    clippy::too_many_lines,
    reason = "emits per-rule call_sound and step_once_sound lifting lemmas against <M>Step"
)]
fn emit_instance_step_bridge(
    out: &mut String,
    core: &CoreProgram,
    types: &TypeCtx,
    m: &CoreMachine,
) {
    let n = &m.name;
    let inst = machine_repr_name(n);
    let field_count = m.tapes.len() + usize::from(!m.states.is_empty());
    let (destruct_inst, close_inst) = if m.states.is_empty() {
        let binders: Vec<String> = (0..m.tapes.len()).map(|k| format!("__f{k}")).collect();
        let binders_out: Vec<String> = (0..m.tapes.len()).map(|k| format!("__g{k}")).collect();
        let d = if binders.is_empty() {
            "  rcases i with ⟨⟩\n  rcases i' with ⟨⟩\n".to_owned()
        } else {
            format!(
                "  rcases i with ⟨{}⟩\n  rcases i' with ⟨{}⟩\n",
                binders.join(", "),
                binders_out.join(", ")
            )
        };
        (d, String::new())
    } else {
        let mut binders = vec!["__st".to_owned()];
        let mut binders_out = vec!["__st'".to_owned()];
        for k in 0..m.tapes.len() {
            binders.push(format!("__f{k}"));
            binders_out.push(format!("__g{k}"));
        }
        (
            format!(
                "  rcases i with ⟨{}⟩\n  rcases i' with ⟨{}⟩\n  cases __st\n",
                binders.join(", "),
                binders_out.join(", ")
            ),
            "cases __st' <;> ".to_owned(),
        )
    };
    let _ = field_count;

    let auto_rules: Vec<(usize, &RuleDecl)> = m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.has_input_parens && r.input.is_none())
        .collect();

    for (idx, r) in m.rules.iter().enumerate() {
        let call_name = format!("{n}__call_{}", r.name);
        let Some(core_fn) = core.fns.iter().find(|f| f.name == call_name) else {
            continue;
        };
        if types.hook_fns.contains(&call_name) || types.timeout.contains(&call_name) {
            continue;
        }
        let rn = rule_fn_name(r, idx);
        let fn_id = types.fn_ident(&call_name);
        let is_pure = types.pure.contains(&call_name);
        let is_opt = matches!(core_fn.ret_ty, TypeExpr::Option(_));
        let has_ret = r
            .ret_ty
            .as_ref()
            .is_some_and(|t| !matches!(t, TypeExpr::Unit));
        let is_input = r.has_input_parens || r.input.is_some();

        let mut arg_params = String::new();
        let mut arg_names = String::new();
        for (k, (_, ty)) in r.input.iter().chain(&r.extra_inputs).enumerate() {
            let _ = write!(arg_params, " (arg{k} : {})", lean_type(core, ty));
            let _ = write!(arg_names, " arg{k}");
        }
        let ret_param = if has_ret {
            format!(
                " (rv : {})",
                lean_type(core, r.ret_ty.as_ref().unwrap_or(&TypeExpr::Unit))
            )
        } else {
            String::new()
        };
        let ok_inner = if has_ret { "(i', rv)" } else { "i'" };
        let ok_opt = if is_opt {
            format!("Option.some {ok_inner}")
        } else {
            ok_inner.to_owned()
        };
        let rhs_ok = if is_pure {
            ok_opt
        } else if is_opt {
            format!(".ok ({ok_opt})")
        } else {
            format!(".ok {ok_opt}")
        };

        let target_stmt = if is_input {
            format!("∃ ev, {n}Step hooks i.toCfg (.input_{rn}{arg_names}) (.ok i'.toCfg ev)")
        } else if auto_rules.len() == 1 {
            format!("∃ ev, {n}Step hooks i.toCfg .auto (.ok i'.toCfg ev)")
        } else {
            format!("∃ ev, {n}_rule_{rn} hooks i.toCfg = .ok (i'.toCfg, ev)")
        };

        let rule_goal = format!("{n}_rule_{rn} hooks i.toCfg{arg_names} = .ok (i'.toCfg, ev)");
        let suffices_line = if is_input {
            format!(
                "  suffices ∃ ev, {rule_goal} by\n    rcases this with ⟨ev, hit⟩\n    exact ⟨ev, .input_{rn}{arg_names} hit⟩\n"
            )
        } else if auto_rules.len() == 1 {
            format!(
                "  suffices ∃ ev, {rule_goal} by\n    rcases this with ⟨ev, hit⟩\n    exact ⟨ev, .auto (.rule_{rn} hit)⟩\n"
            )
        } else {
            String::new()
        };

        let _ = writeln!(
            out,
            r"set_option linter.unusedSimpArgs false in
theorem {n}__call_{}_sound (hooks : __KayoHooks) (i i' : {inst}){arg_params}{ret_param}
    (h : {fn_id} i{arg_names} = {rhs_ok}) :
    {target_stmt} := by
{suffices_line}{destruct_inst}  all_goals
    simp only [{fn_id}, {n}_rule_{rn}, {inst}.toCfg, Bind.bind, Pure.pure, Id.run,
      KayoLift.kLift, kayoRes_bind_ok, kayoRes_bind_refused, kayoRes_bind_assoc,
      kayoRes_bind_ite, outcome_bind_ok, outcome_bind_refused, outcome_bind_timeout,
      outcome_bind_assoc, outcome_bind_ite, kayoRule_bind_ite, kayoLift_kayoRule_ite,
      Option.bind] at h ⊢
    try simp only [kayoRes_bind_eq, outcome_bind_eq, kayoLift_kayoRule_eq,
      kayoLift_outcome_eq, kayoRule_lift_eq, kayoRule_unwrap_eq] at h ⊢
    repeat' (split at * <;> try simp_all [{inst}.toCfg])
    all_goals try ({close_inst}simp_all [{inst}.toCfg])
    all_goals try grind
",
            r.name
        );
    }

    let step_name = format!("{n}__step_once");
    if core.fns.iter().any(|f| f.name == step_name)
        && !types.hook_fns.contains(&step_name)
        && !types.timeout.contains(&step_name)
    {
        let step_fn_id = types.fn_ident(&step_name);
        let step_is_pure = types.pure.contains(&step_name);
        let rhs_ok = if step_is_pure {
            "Option.some i'"
        } else {
            ".ok (Option.some i')"
        };
        let mut rule_unfolds = String::new();
        for &(idx, r) in &auto_rules {
            let _ = write!(rule_unfolds, ", {n}_rule_{}", rule_fn_name(r, idx));
        }
        let _ = writeln!(
            out,
            r"set_option linter.unusedSimpArgs false in
theorem {n}__step_once_sound (hooks : __KayoHooks) (i i' : {inst})
    (h : {step_fn_id} i = {rhs_ok}) :
    ∃ ev, {n}Step hooks i.toCfg .auto (.ok i'.toCfg ev) := by
  suffices ∃ ev, {n}_step_fn hooks i.toCfg = .ok (i'.toCfg, ev) by
    rcases this with ⟨ev, hit⟩
    exact ⟨ev, {n}_step_sound hit⟩
{destruct_inst}  all_goals
    simp only [{step_fn_id}, {n}_step_fn, {n}_step_from{rule_unfolds}, {inst}.toCfg, kayoDispatch,
      Bind.bind, Pure.pure, Id.run, KayoLift.kLift, kayoRes_bind_ok, kayoRes_bind_refused,
      kayoRes_bind_assoc, kayoRes_bind_ite, outcome_bind_ok, outcome_bind_refused,
      outcome_bind_timeout, outcome_bind_assoc, outcome_bind_ite, kayoRule_bind_ite,
      kayoLift_kayoRule_ite, Option.bind] at h ⊢
    try simp only [kayoRes_bind_eq, outcome_bind_eq, kayoLift_kayoRule_eq,
      kayoLift_outcome_eq, kayoRule_lift_eq, kayoRule_unwrap_eq] at h ⊢
    repeat' (split at * <;> try simp_all [{inst}.toCfg, kayoDispatch])
    all_goals try ({close_inst}simp_all [{inst}.toCfg, kayoDispatch])
    all_goals try grind
"
        );
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "emits machine Tapes, State, Cfg, StepRec, KayoCanon, and KayoKeyOrd instances"
)]
pub(super) fn emit_machine_types(
    out: &mut String,
    core: &CoreProgram,
    m: &CoreMachine,
    state_owner: &str,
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
            lean_type(core, &t.ty)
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

    let mut tapes_cmp = "Ordering.eq".to_owned();
    for t in m.tapes.iter().rev() {
        let f = lean_ident(&t.name);
        let cmp = format!("(KayoCmp.kCmp a.{f} b.{f})");
        if tapes_cmp == "Ordering.eq" {
            tapes_cmp = cmp;
        } else {
            tapes_cmp = format!("(match {cmp} with | .eq => {tapes_cmp} | o => o)");
        }
    }
    let _ = writeln!(
        out,
        "instance : KayoCmp {mn}Tapes where\n  kCmp a b := {tapes_cmp}\n"
    );
    let _ = writeln!(
        out,
        "instance : KayoKeyOrd {mn}Tapes where\n  kLt a b := KayoCmp.kCmp a b == .lt\n"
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

    if state_owner != mn.as_str() {
        let _ = writeln!(out, "abbrev {mn}State := {state_owner}State\n");
    } else if m.states.is_empty() {
        let _ = writeln!(out, "abbrev {mn}State := Unit\n");
    } else {
        let _ = writeln!(out, "inductive {mn}State where");
        for s in &m.states {
            emit_lean_variant(out, core, s, &format!("{mn}State"), &[]);
        }
        out.push_str("  deriving Repr, BEq\n\n");
        emit_state_canon(out, m);
        if m.states.len() > 1 {
            let _ = writeln!(out, "def __kayo_tag_{mn}State : {mn}State → Nat");
            for (idx, s) in m.states.iter().enumerate() {
                let arity = match &s.kind {
                    VariantKind::Unit => 0,
                    VariantKind::Tuple(ts) => ts.len(),
                    VariantKind::Struct(fs) => fs.len(),
                };
                let _ = writeln!(out, "  | .{}{} => {idx}", s.name, " _".repeat(arity));
            }
        }
        let multi_state = m.states.len() > 1;
        let _ = writeln!(
            out,
            "instance : KayoCmp {mn}State where\n  kCmp x y := match x with"
        );
        for (idx, s) in m.states.iter().enumerate() {
            let arity = match &s.kind {
                VariantKind::Unit => 0,
                VariantKind::Tuple(ts) => ts.len(),
                VariantKind::Struct(fs) => fs.len(),
            };
            let a_args: String = (0..arity).fold(String::new(), |mut acc, i| {
                let _ = write!(acc, " a{i}");
                acc
            });
            let b_args: String = (0..arity).fold(String::new(), |mut acc, i| {
                let _ = write!(acc, " b{i}");
                acc
            });
            let mut cmp = "Ordering.eq".to_owned();
            for i in (0..arity).rev() {
                let c = format!("(KayoCmp.kCmp a{i} b{i})");
                if cmp == "Ordering.eq" {
                    cmp = c;
                } else {
                    cmp = format!("(match {c} with | .eq => {cmp} | o => o)");
                }
            }
            if multi_state {
                let _ = writeln!(
                    out,
                    "    | .{}{a_args} => match y with | .{}{b_args} => {cmp} | _ => compare {idx} (__kayo_tag_{mn}State y)",
                    s.name, s.name
                );
            } else {
                let _ = writeln!(
                    out,
                    "    | .{}{a_args} => match y with | .{}{b_args} => {cmp}",
                    s.name, s.name
                );
            }
        }
        let _ = writeln!(
            out,
            "\ninstance : KayoKeyOrd {mn}State where\n  kLt a b := KayoCmp.kCmp a b == .lt\n"
        );
    }

    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
    let _ = writeln!(out, "structure {mn}Cfg where");
    let _ = writeln!(out, "  tapes : {mn}Tapes");
    let _ = writeln!(out, "  state : {mn}State");
    out.push_str("  deriving Repr, BEq\n\n");
    let _ = writeln!(
        out,
        "instance : KayoCmp {mn}Cfg where\n  kCmp a b := match KayoCmp.kCmp a.tapes b.tapes with | .eq => KayoCmp.kCmp a.state b.state | o => o\n"
    );
    let _ = writeln!(
        out,
        "instance : KayoKeyOrd {mn}Cfg where\n  kLt a b := KayoCmp.kCmp a b == .lt\n"
    );

    let _ = writeln!(out, "structure {mn}StepRec where");
    let _ = writeln!(out, "  tapes : {mn}Tapes");
    let _ = writeln!(out, "  state : {mn}State");
    let _ = writeln!(out, "  event : Option {ev_ty}");
    out.push_str("  deriving Repr, BEq\n\n");

    let shown = m.template.as_ref().map_or(mn, |t| &t.name);
    let _ = writeln!(out, "instance : KayoCanon {mn}StepRec where");
    let _ = writeln!(
        out,
        "  kCanon s :=\n    let x := s.tapes\n    s!\"step({shown}, state={{KayoCanon.kCanon s.state}}, tapes=\\{{{{String.intercalate \", \" [{}]}}}}, event={{KayoCanon.kCanon s.event}})\"\n",
        canon_parts.join(", ")
    );
    let _ = writeln!(
        out,
        "instance : KayoCmp {mn}StepRec where\n  kCmp a b := match KayoCmp.kCmp a.tapes b.tapes with | .eq => (match KayoCmp.kCmp a.state b.state with | .eq => KayoCmp.kCmp a.event b.event | o => o) | o => o\n"
    );
    let _ = writeln!(
        out,
        "instance : KayoKeyOrd {mn}StepRec where\n  kLt a b := KayoCmp.kCmp a b == .lt\n"
    );
}

fn emit_state_canon(out: &mut String, m: &CoreMachine) {
    let mn = &m.name;
    let shown = m.template.as_ref().map_or(mn, |t| &t.name);
    let _ = writeln!(out, "instance : KayoCanon {mn}State where");
    out.push_str("  kCanon\n");
    for s in &m.states {
        match &s.kind {
            VariantKind::Unit => {
                let _ = writeln!(out, "    | .{0} => \"ctor({shown}::{0})\"", s.name);
            }
            VariantKind::Tuple(ts) => {
                let vs: Vec<String> = (0..ts.len()).map(|i| format!("v{i}")).collect();
                let parts: Vec<String> =
                    vs.iter().map(|v| format!("KayoCanon.kCanon {v}")).collect();
                let _ = writeln!(
                    out,
                    "    | .{} {} => s!\"ctor({shown}::{}({{String.intercalate \", \" [{}]}}))\"",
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
                    "    | .{} {} => s!\"ctor_struct({shown}::{}\\{{{{String.intercalate \", \" [{}]}}}})\"",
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
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
    for (idx, r) in m.rules.iter().enumerate() {
        let prefix = super::super::rule_arg_prefix(m, r);
        let mut input_params = String::new();
        if let Some((arg, ty)) = &r.input {
            let _ = write!(input_params, " ({prefix}{arg} : {})", lean_type(core, ty));
        }
        for (arg, ty) in &r.extra_inputs {
            let _ = write!(input_params, " ({prefix}{arg} : {})", lean_type(core, ty));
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
    emit_rule_body_with(core, types, m, r, false)
}

/// Definition `{name} hooks cfg args : KayoRule ({M}Cfg × Option Ev × Ret)` of rule `r`, which
/// also returns the value of its trailing `where { …; ret }` expression (`()` without one).
pub(super) fn emit_v2_rule(
    core: &CoreProgram,
    types: &TypeCtx,
    m: &CoreMachine,
    r: &RuleDecl,
    name: &str,
) -> String {
    let mn = &m.name;
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
    let ret_ty = r
        .ret_ty
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
    let prefix = super::super::rule_arg_prefix(m, r);
    let mut input_params = String::new();
    if let Some((arg, ty)) = &r.input {
        let _ = write!(input_params, " ({prefix}{arg} : {})", lean_type(core, ty));
    }
    for (arg, ty) in &r.extra_inputs {
        let _ = write!(input_params, " ({prefix}{arg} : {})", lean_type(core, ty));
    }
    let body = emit_rule_body_with(core, types, m, r, true);
    format!(
        "def {name} (__kayo_hooks : __KayoHooks) (__kayo_cfg : {mn}Cfg){input_params} : KayoRule ({mn}Cfg × Option {ev_ty} × {ret_ty}) :=\n  {body}\n"
    )
}

fn emit_rule_body_with(
    core: &CoreProgram,
    types: &TypeCtx,
    m: &CoreMachine,
    r: &RuleDecl,
    with_ret: bool,
) -> String {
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
    let mut bound = BTreeSet::new();
    let body = if let Some(st) = &r.state_trans {
        let pat = state_pat_to_pat(&m.name, &st.from);
        emit_pat_then(
            &mut ectx,
            "__kayo_cfg.state",
            &pat,
            None,
            &mut bound,
            |ec, b| emit_diffs_chain_lr(ec, m, r, &r.diffs, b, "Option.none", with_ret),
        )
    } else {
        emit_diffs_chain_lr(
            &mut ectx,
            m,
            r,
            &r.diffs,
            &mut bound,
            "Option.none",
            with_ret,
        )
    };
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
    with_ret: bool,
) -> String {
    let prefix = super::super::rule_arg_prefix(m, r);
    let mut body = emit_where_chain_lr(ectx, m, r, &r.where_clauses, ev_var, with_ret);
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
    with_ret: bool,
) -> String {
    let Some((first, rest)) = diffs.split_first() else {
        return emit_rule_params(ectx, m, r, ev_var, with_ret);
    };
    let t_ty = m
        .tapes
        .iter()
        .find(|t| t.name == first.tape)
        .map(|t| t.ty.clone());
    let tv = format!("__kayo_cfg.tapes.{}", lean_ident(&first.tape));
    emit_pat_then(ectx, &tv, &first.pat, t_ty.as_ref(), bound, |ec, b| {
        emit_diffs_chain_lr(ec, m, r, rest, b, ev_var, with_ret)
    })
}

fn emit_where_chain_lr(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    clauses: &[WhereClause],
    ev_var: &str,
    with_ret: bool,
) -> String {
    let Some((first, rest)) = clauses.split_first() else {
        return build_rule_commit(ectx, m, r, ev_var, with_ret);
    };
    match first {
        WhereClause::Requires(cond) => {
            let vc = ectx.fresh("wr");
            let ec = ectx.emit_expr(cond, Some(&TypeExpr::Bool));
            let next = emit_where_chain_lr(ectx, m, r, rest, ev_var, with_ret);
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
                |ec, _| emit_where_chain_lr(ec, m, r, rest, ev_var, with_ret),
            );
            format!("(do let {vv} ← {ev}; {matched})")
        }
        WhereClause::Emit(ev) => {
            let ev_v = ectx.fresh("wev");
            let ee = ectx.emit_expr(ev, m.emits.as_ref());
            let next = emit_where_chain_lr(
                ectx,
                m,
                r,
                rest,
                &format!("(Option.some {ev_v})"),
                with_ret,
            );
            format!("(do let {ev_v} ← {ee}; {next})")
        }
    }
}

fn build_rule_commit(
    ectx: &mut LeanEmitCtx<'_>,
    m: &CoreMachine,
    r: &RuleDecl,
    ev_expr: &str,
    with_ret: bool,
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
    let writes: Vec<_> = r
        .diffs
        .iter()
        .filter_map(|d| {
            let after = d.after.as_ref()?;
            let t = m.tapes.iter().find(|t| t.name == d.tape && !t.readonly)?;
            Some((t, after))
        })
        .collect();
    let mut written: BTreeMap<&str, String> = BTreeMap::new();
    for (i, (t, after)) in writes.iter().enumerate() {
        if writes[i + 1..].iter().any(|(later, _)| later.name == t.name) {
            let ea = ectx.emit_expr(after, Some(&t.ty));
            lets.push(format!("let _ ← {ea}"));
        } else {
            let tv = ectx.fresh("nt");
            let ea = ectx.emit_expr(after, Some(&t.ty));
            lets.push(format!("let {tv} ← {ea}"));
            written.insert(t.name.as_str(), tv);
        }
    }
    let updates: Vec<String> = m
        .tapes
        .iter()
        .filter_map(|t| {
            written
                .get(t.name.as_str())
                .map(|tv| format!("{} := {tv}", lean_ident(&t.name)))
        })
        .collect();
    let next_tapes = if updates.is_empty() {
        "__kayo_cfg.tapes".to_owned()
    } else {
        format!("{{ __kayo_cfg.tapes with {} }}", updates.join(", "))
    };
    let ret_val = match (&r.ret_expr, with_ret) {
        (Some(e), true) => {
            let rv = ectx.fresh("rv");
            let er = ectx.emit_expr(e, r.ret_ty.as_ref());
            lets.push(format!("let {rv} ← {er}"));
            format!(", {rv}")
        }
        (Some(e), false) => {
            let er = ectx.emit_expr(e, r.ret_ty.as_ref());
            lets.push(format!("let _ ← {er}"));
            String::new()
        }
        (None, true) => ", ()".to_owned(),
        (None, false) => String::new(),
    };
    let ret = format!(
        "pure ({{ tapes := {next_tapes}, state := {st_var} }}, {ev_expr}{ret_val})"
    );
    if lets.is_empty() {
        format!("({ret})")
    } else {
        format!("(do {}; {ret})", lets.join("; "))
    }
}

use super::super::collect_pat_vars;

// Emit a single labeled transition relation `<M>Step hooks c lbl out` covering both
// ordered automatic rules (`.auto`) and callable/input rules (`.input_<r> args`),
// along with all three outcomes (`.ok c' ev`, `.refused code`, `.timeout`).
// Deterministic `<M>AutoStep` and `<M>HandledStep` projections derive cleanly from `<M>Step`.
#[expect(
    clippy::too_many_lines,
    reason = "emits labeled Step relation, projections, soundness, completeness, and determinism proofs"
)]
fn emit_machine_step_and_proof(out: &mut String, core: &CoreProgram, m: &CoreMachine) {
    let n = &m.name;
    let ev = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
    let auto_rules = m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| !r.has_input_parens && r.input.is_none())
        .map(|(i, r)| rule_fn_name(r, i))
        .collect::<Vec<_>>();
    let input_rules: Vec<(String, Vec<String>)> = m
        .rules
        .iter()
        .enumerate()
        .filter(|(_, r)| r.has_input_parens || r.input.is_some())
        .map(|(i, r)| {
            let tys = r
                .input
                .iter()
                .chain(&r.extra_inputs)
                .map(|(_, ty)| lean_type(core, ty))
                .collect();
            (rule_fn_name(r, i), tys)
        })
        .collect();

    // Transition label inductive: `.auto` + one constructor per input/callable rule.
    let _ = writeln!(out, "inductive {n}Label where");
    let _ = writeln!(out, "  | auto");
    for (rn, tys) in &input_rules {
        let mut params = String::new();
        for (k, ty) in tys.iter().enumerate() {
            let _ = write!(params, " (arg{k} : {ty})");
        }
        let _ = writeln!(out, "  | input_{rn}{params}");
    }
    let _ = writeln!(out);

    let rule_count = auto_rules.len();
    let _ = writeln!(
        out,
        "inductive {n}AutoFrom (hooks : __KayoHooks) (c : {n}Cfg) : Nat → KayoStepOut {n}Cfg {ev} → Prop where"
    );
    let mut step_from_arms = String::new();
    let mut sound_steps = String::new();
    let mut complete_arms = String::new();
    for (i, rn) in auto_rules.iter().enumerate() {
        let rem = rule_count - i;
        let next_rem = rem - 1;
        let call = format!("{n}_rule_{rn} hooks c");
        let _ = writeln!(
            out,
            "  | rule_{rn} {{out : KayoStepOut {n}Cfg {ev}}} (hit : {call} = KayoStepOut.toRule out) : {n}AutoFrom hooks c {rem} out"
        );
        let _ = writeln!(
            out,
            "  | skip_{rn} {{out : KayoStepOut {n}Cfg {ev}}} (skip : {call} = .propNone) (next : {n}AutoFrom hooks c {next_rem} out) : {n}AutoFrom hooks c {rem} out"
        );
        let _ = writeln!(
            step_from_arms,
            "      | {next_rem} => kayoDispatch ({call}) rest"
        );
        let _ = writeln!(
            sound_steps,
            "  unfold {n}_step_from at h\n  dsimp only at h\n  rcases kayoDispatch_toRule.mp h with hit | ⟨skip, h⟩\n  · exact .rule_{rn} hit\n  refine .skip_{rn} skip ?_"
        );
        let _ = writeln!(
            complete_arms,
            "  | rule_{rn} hit => rw [{n}_step_from]; exact kayoDispatch_toRule.mpr (.inl hit)\n  | skip_{rn} skip _ ih => rw [{n}_step_from]; exact kayoDispatch_toRule.mpr (.inr ⟨skip, ih⟩)"
        );
    }
    let step_from_def = if auto_rules.is_empty() {
        format!(
            "def {n}_step_from (_ : __KayoHooks) (_ : {n}Cfg) : Nat → KayoRule ({n}Cfg × Option {ev})\n  | _ => .propNone\n"
        )
    } else {
        format!(
            "def {n}_step_from (hooks : __KayoHooks) (c : {n}Cfg) : Nat → KayoRule ({n}Cfg × Option {ev})\n  | 0 => .propNone\n  | k + 1 =>\n    let rest := fun _ : Unit => {n}_step_from hooks c k\n    match k with\n{step_from_arms}      | _ => .propNone\n"
        )
    };
    let _ = writeln!(out);

    let _ = writeln!(
        out,
        "inductive {n}Step (hooks : __KayoHooks) : {n}Cfg → {n}Label → KayoStepOut {n}Cfg {ev} → Prop where"
    );
    let _ = writeln!(
        out,
        "  | auto {{c : {n}Cfg}} {{out : KayoStepOut {n}Cfg {ev}}} (h : {n}AutoFrom hooks c {rule_count} out) : {n}Step hooks c .auto out"
    );

    let mut eval_label_arms = format!("  | .auto => {n}_step_fn hooks c\n");
    let mut labeled_sound_arms = format!("  | auto => exact .auto ({n}_auto_from_sound h)\n");
    let mut complete_labeled = format!("  | auto h => exact {n}_auto_from_complete h\n");
    for (rn, tys) in &input_rules {
        let mut params = String::new();
        let mut iargs = String::new();
        for (k, ty) in tys.iter().enumerate() {
            let _ = write!(params, " (arg{k} : {ty})");
            let _ = write!(iargs, " arg{k}");
        }
        let call = format!("{n}_rule_{rn} hooks c{iargs}");
        let _ = writeln!(
            out,
            "  | input_{rn} {{c c' : {n}Cfg}} {{ev : Option {ev}}}{params} (hit : {call} = .ok (c', ev)) : {n}Step hooks c (.input_{rn}{iargs}) (.ok c' ev)"
        );
        let _ = writeln!(
            out,
            "  | input_{rn}_refused {{c : {n}Cfg}} {{code : String}}{params} (hit : {call} = .refused code) : {n}Step hooks c (.input_{rn}{iargs}) (.refused code)"
        );
        let _ = writeln!(
            out,
            "  | input_{rn}_timeout {{c : {n}Cfg}}{params} (hit : {call} = .timeout) : {n}Step hooks c (.input_{rn}{iargs}) .timeout"
        );
        let _ = writeln!(eval_label_arms, "  | .input_{rn}{iargs} => {call}");
        let _ = writeln!(
            labeled_sound_arms,
            "  | input_{rn}{iargs} =>\n    cases out with\n    | ok c' ev => exact .input_{rn}{iargs} h\n    | refused code => exact .input_{rn}_refused{iargs} h\n    | timeout => exact .input_{rn}_timeout{iargs} h"
        );
        let _ = writeln!(complete_labeled, "  | input_{rn}{iargs} hit => exact hit");
        let _ = writeln!(
            complete_labeled,
            "  | input_{rn}_refused{iargs} hit => exact hit"
        );
        let _ = writeln!(
            complete_labeled,
            "  | input_{rn}_timeout{iargs} hit => exact hit"
        );
    }

    let auto_complete_body = if auto_rules.is_empty() {
        "  cases h".to_owned()
    } else {
        format!("  induction h with\n{complete_arms}")
    };

    let _ = writeln!(
        out,
        r"
{step_from_def}
def {n}_step_fn (hooks : __KayoHooks) (c : {n}Cfg) : KayoRule ({n}Cfg × Option {ev}) :=
  {n}_step_from hooks c {rule_count}

def {n}_eval_label (hooks : __KayoHooks) (c : {n}Cfg) : {n}Label → KayoRule ({n}Cfg × Option {ev})
{eval_label_arms}
def {n}AutoStep (hooks : __KayoHooks) (c : {n}Cfg) (ev : Option {ev}) (c' : {n}Cfg) : Prop :=
  {n}Step hooks c .auto (.ok c' ev)

def {n}HandledStep (hooks : __KayoHooks) (c : {n}Cfg) (ev : Option {ev}) (c' : {n}Cfg) : Prop :=
  ∃ lbl, {n}Step hooks c lbl (.ok c' ev)

section
variable {{hooks : __KayoHooks}} {{c c' c₁ c₂ : {n}Cfg}} {{ev ev₁ ev₂ : Option {ev}}} {{code : String}}

theorem {n}_auto_from_sound {{out : KayoStepOut {n}Cfg {ev}}}
    (h : {n}_step_fn hooks c = KayoStepOut.toRule out) : {n}AutoFrom hooks c {rule_count} out := by
  unfold {n}_step_fn at h
{sound_steps}  unfold {n}_step_from at h
  cases out <;> cases h

theorem {n}_auto_from_complete {{k : Nat}} {{out : KayoStepOut {n}Cfg {ev}}}
    (h : {n}AutoFrom hooks c k out) : {n}_step_from hooks c k = KayoStepOut.toRule out := by
{auto_complete_body}

theorem {n}_step_sound (h : {n}_step_fn hooks c = .ok (c', ev)) : {n}AutoStep hooks c ev c' :=
  .auto ({n}_auto_from_sound (out := .ok c' ev) h)

theorem {n}_step_complete (h : {n}AutoStep hooks c ev c') : {n}_step_fn hooks c = .ok (c', ev) := by
  cases h with
  | auto ha => exact {n}_auto_from_complete ha

theorem {n}_step_refused_sound (h : {n}_step_fn hooks c = .refused code) : {n}Step hooks c .auto (.refused code) :=
  .auto ({n}_auto_from_sound (out := .refused code) h)

theorem {n}_step_refused_complete (h : {n}Step hooks c .auto (.refused code)) : {n}_step_fn hooks c = .refused code := by
  cases h with
  | auto ha => exact {n}_auto_from_complete ha

theorem {n}_step_timeout_sound (h : {n}_step_fn hooks c = .timeout) : {n}Step hooks c .auto .timeout :=
  .auto ({n}_auto_from_sound (out := .timeout) h)

theorem {n}_step_timeout_complete (h : {n}Step hooks c .auto .timeout) : {n}_step_fn hooks c = .timeout := by
  cases h with
  | auto ha => exact {n}_auto_from_complete ha

theorem {n}_labeled_step_sound {{lbl : {n}Label}} {{out : KayoStepOut {n}Cfg {ev}}}
    (h : {n}_eval_label hooks c lbl = KayoStepOut.toRule out) : {n}Step hooks c lbl out := by
  cases lbl with
{labeled_sound_arms}
theorem {n}_labeled_step_complete {{lbl : {n}Label}} {{out : KayoStepOut {n}Cfg {ev}}}
    (h : {n}Step hooks c lbl out) :
    {n}_eval_label hooks c lbl = KayoStepOut.toRule out := by
  unfold {n}_eval_label
  cases h with
{complete_labeled}
theorem {n}_step_deterministic (a : {n}AutoStep hooks c ev₁ c₁) (b : {n}AutoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj (({n}_step_complete a).symm.trans ({n}_step_complete b)))

theorem {n}_labeled_deterministic {{lbl : {n}Label}} {{out₁ out₂ : KayoStepOut {n}Cfg {ev}}}
    (a : {n}Step hooks c lbl out₁) (b : {n}Step hooks c lbl out₂) : out₁ = out₂ := by
  have eq := ({n}_labeled_step_complete a).symm.trans ({n}_labeled_step_complete b)
  cases out₁ <;> cases out₂ <;> simp_all [KayoStepOut.toRule]

def {n}StepRel (hooks : __KayoHooks) (c c' : {n}Cfg) : Prop := ∃ ev, {n}AutoStep hooks c ev c'

def {n}HandledStepRel (hooks : __KayoHooks) (c c' : {n}Cfg) : Prop := ∃ ev, {n}HandledStep hooks c ev c'

theorem {n}_deterministic (hooks : __KayoHooks) : Deterministic ({n}StepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact ({n}_step_deterministic h k).1

abbrev {n}Star (hooks : __KayoHooks) := Star ({n}StepRel hooks)
abbrev {n}Preserved (hooks : __KayoHooks) := Preserved ({n}StepRel hooks)
abbrev {n}Progress (hooks : __KayoHooks) := Progress ({n}StepRel hooks)
abbrev {n}HandledStar (hooks : __KayoHooks) := Star ({n}HandledStepRel hooks)
abbrev {n}HandledPreserved (hooks : __KayoHooks) := Preserved ({n}HandledStepRel hooks)
end
"
    );
    emit_readonly_proofs(out, core, m, &auto_rules, &input_rules);
}

#[expect(
    clippy::too_many_lines,
    reason = "emits readonly preservation proofs across auto, input, and labeled transitions"
)]
fn emit_readonly_proofs(
    out: &mut String,
    core: &CoreProgram,
    m: &CoreMachine,
    auto_rules: &[String],
    input_rules: &[(String, Vec<String>)],
) {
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
            let _ = write!(params, " (arg{i} : {})", lean_type(core, ty));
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
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
    let auto_ro_body = if auto_rules.is_empty() {
        "  cases ha".to_owned()
    } else {
        let mut body = String::from("  induction ha with\n");
        for rn in auto_rules {
            let _ = writeln!(
                body,
                r"  | rule_{rn} hit =>
    cases hout
    dsimp only [{n}_rule_{rn}, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl
  | skip_{rn} _ _ ih => exact ih hout"
            );
        }
        body
    };
    let _ = writeln!(
        out,
        r"
theorem {n}_auto_from_readonly (hooks : __KayoHooks) (a b : {n}Cfg) (ev : Option {ev_ty})
    {{k : Nat}} {{out : KayoStepOut {n}Cfg {ev_ty}}} (ha : {n}AutoFrom hooks a k out)
    (hout : out = .ok b ev) : {after} = {before} := by
{auto_ro_body}

theorem {n}_readonly_step (hooks : __KayoHooks) (a b : {n}Cfg) (h : {n}StepRel hooks a b) :
    {after} = {before} := by
  obtain ⟨ev, fired⟩ := h
  cases fired with
  | auto ha => exact {n}_auto_from_readonly hooks a b ev ha rfl

theorem {n}_readonly_labeled_step (hooks : __KayoHooks) (a b : {n}Cfg) (lbl : {n}Label) (ev)
    (fired : {n}Step hooks a lbl (.ok b ev)) : {after} = {before} := by
  cases fired with
  | auto ha => exact {n}_auto_from_readonly hooks a b ev ha rfl"
    );
    for (rn, tys) in input_rules {
        let mut iargs = String::new();
        for k in 0..tys.len() {
            let _ = write!(iargs, " arg{k}");
        }
        let _ = writeln!(
            out,
            "  | input_{rn}{iargs} hit =>\n    exact {n}_{rn}_readonly_input hooks a b{iargs} ev hit"
        );
    }
    let _ = writeln!(
        out,
        r"
theorem {n}_readonly_star (hooks : __KayoHooks) (a b : {n}Cfg) (h : {n}Star hooks a b) :
    {after} = {before} := by
  exact h.preserved (I := fun c => {current} = {before})
    (fun x y step same => ({n}_readonly_step hooks x y step).trans same) rfl

theorem {n}_readonly_handled_star (hooks : __KayoHooks) (a b : {n}Cfg) (h : {n}HandledStar hooks a b) :
    {after} = {before} := by
  exact h.preserved (I := fun c => {current} = {before})
    (fun x y ⟨ev, lbl, step⟩ same => ({n}_readonly_labeled_step hooks x y lbl ev step).trans same) rfl
"
    );
}

fn user_claims_name(core: &CoreProgram, name: &str) -> bool {
    core.structs.iter().any(|s| s.name == name)
        || core.enums.iter().any(|e| e.name == name)
        || core.consts.iter().any(|c| c.name == name)
}

fn emit_machine_input_rule(
    out: &mut String,
    core: &CoreProgram,
    mn: &str,
    ev_ty: &str,
    r: &RuleDecl,
    idx: usize,
) {
    let rn = rule_fn_name(r, idx);
    let rmethod = &r.name;
    let mut param_sigs = String::new();
    let mut param_args = String::new();
    let mut param_names = Vec::new();
    for (pname, pty) in r.input.iter().chain(&r.extra_inputs) {
        let rp = lean_ident(pname);
        let _ = write!(param_sigs, " ({rp} : {})", lean_type(core, pty));
        let _ = write!(param_args, " {rp}");
        param_names.push(pname.as_str());
    }
    let cfg_var = if param_names.contains(&"c") { "__kayo_cfg" } else { "c" };
    let tr_var = if param_names.contains(&"tr") { "__kayo_tr" } else { "tr" };
    let last_var = if param_names.contains(&"last") { "__kayo_last" } else { "last" };
    let cur_var = if param_names.contains(&"cur") { "__kayo_cur" } else { "cur" };
    let _ = writeln!(
        out,
        "def {mn}_input_step_{rmethod} (__kayo_hooks : __KayoHooks) ({cfg_var} : {mn}Cfg){param_sigs} : Outcome (Option ({mn}Cfg × Option {ev_ty})) :=\n  match {mn}_rule_{rn} __kayo_hooks {cfg_var}{param_args} with\n  | .ok res => .ok (Option.some res)\n  | .timeout => .timeout\n  | .refused code => .refused code\n  | .propNone => .ok Option.none\n"
    );
    let _ = writeln!(
        out,
        "def {mn}_input_{rmethod} (__kayo_hooks : __KayoHooks) ({tr_var} : List {mn}StepRec){param_sigs} : Outcome (List {mn}StepRec) := do\n  let {last_var} ← KayoLift.kLift (kayoListLast {tr_var})\n  let {cur_var} : {mn}Cfg := {{ tapes := {last_var}.tapes, state := {last_var}.state }}\n  match (← {mn}_input_step_{rmethod} __kayo_hooks {cur_var}{param_args}) with\n  | Option.some (nxt, ev) => pure ({tr_var} ++ [{{ tapes := nxt.tapes, state := nxt.state, event := ev }}])\n  | Option.none => .refused \"input-rule-not-enabled\"\n"
    );
}

fn emit_machine_runtime(out: &mut String, core: &CoreProgram, m: &CoreMachine) {
    let mn = &m.name;
    let ev_ty = m
        .emits
        .as_ref()
        .map_or_else(|| "Unit".to_owned(), |t| lean_type(core, t));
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
        "def {mn}_step_exec (hooks : __KayoHooks) (c : {mn}Cfg) : Outcome (Option ({mn}Cfg × Option {ev_ty})) :=\n  match {mn}_step_fn hooks c with\n  | .ok r => .ok (Option.some r)\n  | .timeout => .timeout\n  | .refused code => .refused code\n  | .propNone => .ok Option.none\n"
    );

    for (idx, r) in m.rules.iter().enumerate() {
        if r.has_input_parens || r.input.is_some() {
            emit_machine_input_rule(out, core, mn, &ev_ty, r, idx);
        }
    }

    // Multi-step loop + handler + resume
    let _ = writeln!(
        out,
        "def {mn}_run_loop (__kayo_hooks : __KayoHooks) (n : Nat) (tr : List {mn}StepRec) (handler : {mn}Cfg → Outcome (Option ({mn}Cfg × Option {ev_ty}))) : Outcome (List {mn}StepRec) :=\n  kayoRunLoop (fun r => {{ tapes := r.tapes, state := r.state }}) (fun c ev => {{ tapes := c.tapes, state := c.state, event := ev }}) ({mn}_step_exec __kayo_hooks) handler n tr\n"
    );
    let _ = writeln!(
        out,
        "def {mn}_run_with (__kayo_hooks : __KayoHooks) (tapes : {mn}Tapes) (handler : {mn}Cfg → Outcome (Option ({mn}Cfg × Option {ev_ty}))) : Outcome (List {mn}StepRec) :=\n  {mn}_run_loop __kayo_hooks 200000 ({mn}_init_trace tapes) handler\n"
    );
    let _ = writeln!(
        out,
        "def {mn}_resume (__kayo_hooks : __KayoHooks) (tr : List {mn}StepRec) : Outcome (List {mn}StepRec) :=\n  {mn}_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)\n"
    );
    let trace_name = if user_claims_name(core, &format!("{mn}Trace")) {
        format!("__kayo_{mn}Trace")
    } else {
        format!("{mn}Trace")
    };
    let _ = writeln!(
        out,
        r"def {trace_name} (hooks : __KayoHooks) : List {mn}StepRec → Prop :=
  KayoTrace (fun r => {{ tapes := r.tapes, state := r.state }}) (fun r => r.event) ({mn}Step hooks)

def {mn}Run (hooks : __KayoHooks) : List {mn}StepRec → Prop :=
  KayoRun (fun r => r.state = {init_st} ∧ r.event = Option.none)
    (fun r => {{ tapes := r.tapes, state := r.state }}) (fun r => r.event) ({mn}Step hooks)

theorem {mn}_step_exec_sound (hooks : __KayoHooks) (c nxt : {mn}Cfg) (ev : Option {ev_ty})
    (h : {mn}_step_exec hooks c = .ok (Option.some (nxt, ev))) :
    ∃ lbl, {mn}Step hooks c lbl (.ok nxt ev) := by
  unfold {mn}_step_exec at h
  cases h_fn : {mn}_step_fn hooks c with
  | ok pair =>
    rw [h_fn] at h
    have eq := Option.some.inj (Outcome.ok.inj h)
    subst eq
    exact ⟨.auto, {mn}_step_sound h_fn⟩
  | timeout => rw [h_fn] at h; cases h
  | refused _ => rw [h_fn] at h; cases h
  | propNone => rw [h_fn] at h; cases h

theorem {mn}_run_with_sound (hooks : __KayoHooks) (tapes : {mn}Tapes)
    (handler : {mn}Cfg → Outcome (Option ({mn}Cfg × Option {ev_ty})))
    (h_handler : ∀ c nxt ev, handler c = .ok (Option.some (nxt, ev)) → ∃ lbl, {mn}Step hooks c lbl (.ok nxt ev))
    {{tr : List {mn}StepRec}}
    (h_run : {mn}_run_with hooks tapes handler = .ok tr) :
    {mn}Run hooks tr :=
  kayoRunLoop_sound
    (fun _ _ => rfl) (fun _ _ => rfl)
    ({mn}_step_exec_sound hooks) h_handler
    200000 ({mn}_init_trace tapes) tr (KayoRun.single ⟨rfl, rfl⟩) h_run
"
    );
}

fn rule_fn_name(r: &RuleDecl, idx: usize) -> String {
    format!("{}_{idx}", r.name)
}
