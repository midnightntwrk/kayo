//! One-shot read-only handlers with a fuel-bounded caller.

use super::{CoreMachine, CoreProgram, Expr, TypeExpr, WhereClause, lean_ident, lean_type};
use crate::lang::{
    compose::specialization_name,
    core_ir::{Pat, RuleDecl, VarId},
    typed_ir::{machine_of_repr, machine_repr_name},
};

pub(super) fn certificate(core: &CoreProgram, m: &CoreMachine) -> Option<String> {
    let [client_tape, handler_tape, fuel] = m.tapes.as_slice() else {
        return None;
    };
    let [rule] = m.rules.as_slice() else {
        return None;
    };
    if !m.states.is_empty() || rule.has_input_parens || fuel.ty != TypeExpr::U64 {
        return None;
    }
    let instance = |ty: &TypeExpr| {
        let TypeExpr::Named(t, _) = ty else {
            return None;
        };
        let n = machine_of_repr(t)?;
        core.machines
            .iter()
            .find(|c| c.name == n && c.states.is_empty())
    };
    let caller = instance(&client_tape.ty)?;
    let provider = instance(&handler_tape.ty)?;
    let (name, client, server) = (&m.name, &caller.name, &provider.name);
    let server_inst = machine_repr_name(server);
    let cycle = lean_ident(&rule.name);
    let client_field = lean_ident(&client_tape.name);
    let handler_field = lean_ident(&handler_tape.name);
    let fuel_field = lean_ident(&fuel.name);
    let (specialization, idx, invoked, effect, operation, request) =
        invocation(rule, caller, server)?;
    let hook = core.hooks.iter().find(|h| &h.name == effect)?;
    let signature = hook.fns.iter().find(|f| &f.name == operation)?;
    let [param] = signature.params.as_slice() else {
        return None;
    };
    let source = invoked
        .diffs
        .iter()
        .find(|d| matches!(&d.pat,Pat::Bind(v) if v.id==request.id))?;
    let implementation = provider.rules.iter().find(|r| &r.name == operation)?;
    if implementation.diffs.iter().any(|d| d.after.is_some()) {
        return None;
    }
    let request_field = lean_ident(&source.tape);
    let req = lean_type(core, &param.ty);
    let resp = lean_type(core, &signature.ret_ty);
    let hook_field = format!("{}_{operation}", effect.to_ascii_lowercase());
    let method = lean_ident(&invoked.name);
    let op = lean_ident(operation);
    let components = Operation {
        req,
        resp,
        request_field: &request_field,
        hook_field: &hook_field,
        method: &method,
        op: &op,
        idx,
    }
    .components(name, client, server);
    let swap = swap(name, client, server, effect, &op);
    Some(format!(
        r"{components}
def splitCfg (s : {name}Cfg) : ClientState × {server_inst} := ((s.tapes.{client_field}, s.tapes.{fuel_field}), s.tapes.{handler_field})
def pack (s : ClientState × {server_inst}) : {name}Cfg := ⟨⟨s.1.1, s.2, s.1.2⟩, ()⟩

theorem cycle_iff (h : __KayoHooks) (s u : {name}Cfg) :
    {name}StepRel h s u ↔ HandledStep child handler (splitCfg s) (splitCfg u) := by
  rw [show {name}StepRel h s u ↔ ∃ e, {name}_step_fn h s = .ok (u, e) from
    exists_congr fun _ => ⟨{name}_step_complete, {name}_step_sound⟩]
  rcases s with ⟨⟨c,b,f⟩,⟨⟩⟩
  rcases u with ⟨⟨d,a,n⟩,⟨⟩⟩
  have handle : __kayo_fn_{specialization} c b =
      (resume c (read b c.{request_field}), b) := by
    simp [resume, __kayo_fn_{client}__call_{method}, __kayo_hook_{hook_field}, Bind.bind,
      Pure.pure, KayoRes.bind, KayoLift.kLift]
    rfl
  simp only [{name}_step_fn, {name}_step_from, {name}_rule_{cycle}_0, Bind.bind, Pure.pure, KayoLift.kLift,
    handle, kayoDispatch, HandledStep, child, handler, splitCfg, KayoInt.kSub, UInt64.lt_iff_toNat_lt]
  by_cases pos : 0 < f.toNat
  · simp [pos, Nat.ne_of_gt pos]
    constructor
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨_, _, ⟨rfl, rfl, rfl⟩, rfl⟩
    · rintro ⟨q, r, ⟨rfl, rfl, rfl⟩, hit⟩
      change (b, read b _) = (a, r) at hit
      cases hit
      exact ⟨rfl, rfl, rfl⟩
  · simp [pos]

{swap}"
    ))
}

fn swap(name: &str, client: &str, server: &str, effect: &str, op: &str) -> String {
    let server_inst = machine_repr_name(server);
    format!(
        r#"def hostHandler (w : {effect}Hooks) : EffectHandler interface Nat :=
  .host (fun _ => w.{op}) (fun n q => (w.{op} q, n + 1)) (fun _ _ => ⟨rfl, rfl⟩)

def external (w : {effect}Hooks) : HandledMachine child (hostHandler w) :=
  ⟨clientSim, component "Wasm{effect}" (hostHandler w).step
    (fun q r n v => (w.{op} q, n + 1) = (r, v)) (fun _ _ _ _ => Iff.rfl)⟩

def paired (w : {effect}Hooks) (b : {server_inst}) (_ : Nat) := read b = w.{op}

theorem equivalent (w : {effect}Hooks) : HandlerEquiv handler (hostHandler w) (paired w) where
  same := fun _ _ h => h
  forth := by
    intro b n q r u eq hit
    change (b, read b q) = (u, r) at hit
    cases hit
    exact ⟨n + 1, Prod.ext (congrFun eq.symm q) rfl, eq⟩
  back := by
    intro b n q r v eq hit
    change (w.{op} q, n + 1) = (r, v) at hit
    cases hit
    exact ⟨b, Prod.ext rfl (congrFun eq q), eq⟩

theorem effect_swap_equiv (w : {effect}Hooks) (c : ClientState) (b : {server_inst}) (n : Nat)
    (same : ∀ q, read b q = w.{op} q) : SwapEquiv internal (external w) (paired w) c b n :=
  KayoBridge.effect_swap_equiv internal (external w) (equivalent w)
    (internal.injective (component_injective "{client}") (component_injective "{server}"))
    ((external w).injective (component_injective "{client}") (component_injective "Wasm{effect}"))
    c (funext same)

theorem handled_forward_sim (h : __KayoHooks) :
    ForwardSim ({name}StepRel h) (internal.encode ∘ splitCfg) internal.rules :=
  fun {{_ _}} e => KayoBridge.handled_forward_sim internal ((cycle_iff h _ _).mp e)

theorem handled_backward_sim (h : __KayoHooks) :
    BackwardSim ({name}StepRel h) (internal.encode ∘ splitCfg) internal.rules := by
  intro s p e
  obtain ⟨u, eq, hit⟩ := KayoBridge.handled_backward_sim internal (a := splitCfg s) e
  exact ⟨pack u, eq, (cycle_iff h _ _).mpr hit⟩
end Bridge.{name}.EffectCert
"#
    )
}

struct Operation<'a> {
    req: String,
    resp: String,
    request_field: &'a str,
    hook_field: &'a str,
    method: &'a str,
    op: &'a str,
    idx: usize,
}

impl Operation<'_> {
    fn components(&self, name: &str, client: &str, server: &str) -> String {
        let Self {
            req,
            resp,
            request_field,
            hook_field,
            method,
            op,
            idx,
        } = self;
        let (client_inst, server_inst) = (machine_repr_name(client), machine_repr_name(server));
        format!(
            r#"import Bridge.{name}
import KayoBridge.EffectSim
open KayoSpec KayoBridge
namespace Bridge.{name}.EffectCert
set_option autoImplicit false

def interface : EffectSpec where
  Req := {req}
  Resp := {resp}
  View := {req} → {resp}
  EffectLaw := fun read q r next => read q = r ∧ next = read

abbrev ClientState := {client_inst} × UInt64
def resume (c : {client_inst}) (response : {resp}) : {client_inst} :=
  match __kayo_fn_{client}__call_{method} {{ {hook_field} := [(c.{request_field}, response)] }} c with
  | .ok d => d
  | .refused _ => c

theorem resume_ok (c : {client_inst}) (response : {resp}) :
    __kayo_fn_{client}__call_{method} {{ {hook_field} := [(c.{request_field}, response)] }} c = .ok (resume c response) := by
  simp [resume, __kayo_fn_{client}__call_{method}, __kayo_hook_{hook_field}, Bind.bind,
    Pure.pure, KayoRes.bind, KayoLift.kLift]

def child : EffStep interface ClientState := fun s q r u =>
  s.2 > 0 ∧ q = s.1.{request_field} ∧ u = (resume s.1 r, .ofNat (s.2.toNat - 1))

def read (b : {server_inst}) (q : {req}) := (__kayo_fn_{server}__call_{op} b q).2

def handler : EffectHandler interface {server_inst} where
  observe := read
  step := fun b q r u => __kayo_fn_{server}__call_{op} b q = (u, r)
  lawful := by
    intro b q r u hit
    change (b, read b q) = (u, r) at hit
    cases hit
    exact ⟨rfl, rfl⟩

def clientSim : ComponentSim child :=
  component "{client}" child (fun q r s u =>
    s.2 > 0 ∧ q = s.1.{request_field} ∧
    {client}_rule_{method}_{idx} {{ {hook_field} := [(q, r)] }} s.1.toCfg = .ok (u.1.toCfg, none) ∧
    u.2 = .ofNat (s.2.toNat - 1)) (by
      rintro ⟨c, f⟩ q r ⟨d, n⟩
      refine and_congr_right fun _ => and_congr_right fun eq => ?_
      subst q
      change {resp} at r
      simp [{client}_rule_{method}_{idx}, resume, __kayo_fn_{client}__call_{method}, Bind.bind, Pure.pure, KayoRes.bind, KayoLift.kLift,
        __kayo_hook_{hook_field}, {client_inst}.toCfg, Prod.mk.injEq]
      cases d
      simp [eq_comm])

def internal : HandledMachine child handler :=
  ⟨clientSim, component "{server}" handler.step (fun q r b u => (b, read b q) = (u, r))
    (fun _ _ _ _ => Iff.rfl)⟩

"#
        )
    }
}

type Invocation<'a> = (
    &'a str,
    usize,
    &'a RuleDecl,
    &'a String,
    &'a String,
    &'a VarId,
);

fn invocation<'a>(
    rule: &'a RuleDecl,
    caller: &'a CoreMachine,
    server: &str,
) -> Option<Invocation<'a>> {
    let client = &caller.name;
    rule.where_clauses.iter().find_map(|clause| {
        let WhereClause::Let(
            _,
            Expr::Call {
                callee: function, ..
            },
        ) = clause
        else {
            return None;
        };
        caller.rules.iter().enumerate().find_map(|(idx, invoked)| {
            invoked.where_clauses.iter().find_map(|clause| {
                let WhereClause::Let(
                    _,
                    Expr::QualCall {
                        ns,
                        op,
                        args: Some(args),
                        ..
                    },
                ) = clause
                else {
                    return None;
                };
                let [Expr::Var(request, _)] = args.as_slice() else {
                    return None;
                };
                let specialization =
                    specialization_name(client, &invoked.name, &[(ns.clone(), server.to_owned())]);
                (function == &specialization).then_some((
                    function.as_str(),
                    idx,
                    invoked,
                    ns,
                    op,
                    request,
                ))
            })
        })
    })
}
