module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem desugar_attrs_pipes_zero (attrs : (List KAttr)) (cs : NatScope) :
    __kayo_fn_desugar_attrs_pipes_fuel 0 attrs cs = .timeout := rfl

theorem desugar_attrs_pipes_raw_succ (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    runFuel kayo_desugar_attrs_pipes_step (__k + 1) (.call_desugar_attrs_pipes attrs cs) =
      tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (KayoProg.run (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes

theorem desugar_attrs_pipes_succ (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    __kayo_fn_desugar_attrs_pipes_fuel (__k + 1) attrs cs = KayoProg.run (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) := by
  unfold __kayo_fn_desugar_attrs_pipes_fuel
  rw [desugar_attrs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_attrs_pipes attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) <;> rfl

theorem desugar_attrs_pipes_dispatch (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs cs) = tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (__kayo_fn_desugar_attrs_pipes_fuel __k attrs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_attrs_pipes_raw_succ, desugar_attrs_pipes_succ]

theorem desugar_attrs_pipes_return_tag (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) (__out : kayo_desugar_attrs_pipesOut)
    (__h : runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs cs) = .ok __out) :
    ∃ __v : (Except String (List KAttr)), __out = .ret_desugar_attrs_pipes __v ∧ __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs = .ok __v := by
  rw [desugar_attrs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_attrs_pipes_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_attrs_pipes (ε := ε) attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) =
      match __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_attrs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_attrs_pipes_dispatch]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs <;> rfl

theorem desugar_attrs_pipes_request_run (__k : Nat) (attrs : (List KAttr)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_attrs_pipes (ε := Empty) attrs cs) (runFuel kayo_desugar_attrs_pipes_step __k) = __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs := by
  unfold KayoProg.run
  rw [desugar_attrs_pipes_request_eval]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs cs <;> rfl


theorem resolve_header_zero (g : KGenericParams) (cs : NatScope) :
    __kayo_fn_resolve_header_fuel 0 g cs = .timeout := rfl

theorem resolve_header_raw_succ (__k : Nat) (g : KGenericParams) (cs : NatScope) :
    runFuel kayo_resolve_header_step (__k + 1) (.call_resolve_header g cs) =
      tagOutcome kayo_resolve_headerOut.ret_resolve_header (KayoProg.run (__kayo_body_resolve_header g cs) (runFuel kayo_resolve_header_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_header g cs) (runFuel kayo_resolve_header_step __k) kayo_resolve_headerOut.ret_resolve_header

theorem resolve_header_succ (__k : Nat) (g : KGenericParams) (cs : NatScope) :
    __kayo_fn_resolve_header_fuel (__k + 1) g cs = KayoProg.run (__kayo_body_resolve_header g cs) (runFuel kayo_resolve_header_step __k) := by
  unfold __kayo_fn_resolve_header_fuel
  rw [resolve_header_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_header g cs) (runFuel kayo_resolve_header_step __k) <;> rfl

theorem resolve_header_dispatch (__k : Nat) (g : KGenericParams) (cs : NatScope) :
    runFuel kayo_resolve_header_step __k (.call_resolve_header g cs) = tagOutcome kayo_resolve_headerOut.ret_resolve_header (__kayo_fn_resolve_header_fuel __k g cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_header_raw_succ, resolve_header_succ]

theorem resolve_header_return_tag (__k : Nat) (g : KGenericParams) (cs : NatScope) (__out : kayo_resolve_headerOut)
    (__h : runFuel kayo_resolve_header_step __k (.call_resolve_header g cs) = .ok __out) :
    ∃ __v : (Except String KGenericParams), __out = .ret_resolve_header __v ∧ __kayo_fn_resolve_header_fuel __k g cs = .ok __v := by
  rw [resolve_header_dispatch] at __h
  cases __r : __kayo_fn_resolve_header_fuel __k g cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_header_request_eval {ε : Type} (__k : Nat) (g : KGenericParams) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_header (ε := ε) g cs) (runFuel kayo_resolve_header_step __k) =
      match __kayo_fn_resolve_header_fuel __k g cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_header KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_header_dispatch]
  cases __kayo_fn_resolve_header_fuel __k g cs <;> rfl

theorem resolve_header_request_run (__k : Nat) (g : KGenericParams) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_header (ε := Empty) g cs) (runFuel kayo_resolve_header_step __k) = __kayo_fn_resolve_header_fuel __k g cs := by
  unfold KayoProg.run
  rw [resolve_header_request_eval]
  cases __kayo_fn_resolve_header_fuel __k g cs <;> rfl


theorem desugar_law_body_pipes_zero (body : KLawBody) (cs : NatScope) :
    __kayo_fn_desugar_law_body_pipes_fuel 0 body cs = .timeout := rfl

theorem desugar_law_body_pipes_raw_succ (__k : Nat) (body : KLawBody) (cs : NatScope) :
    runFuel kayo_desugar_law_body_pipes_step (__k + 1) (.call_desugar_law_body_pipes body cs) =
      tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (KayoProg.run (__kayo_body_desugar_law_body_pipes body cs) (runFuel kayo_desugar_law_body_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_law_body_pipes body cs) (runFuel kayo_desugar_law_body_pipes_step __k) kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes

theorem desugar_law_body_pipes_succ (__k : Nat) (body : KLawBody) (cs : NatScope) :
    __kayo_fn_desugar_law_body_pipes_fuel (__k + 1) body cs = KayoProg.run (__kayo_body_desugar_law_body_pipes body cs) (runFuel kayo_desugar_law_body_pipes_step __k) := by
  unfold __kayo_fn_desugar_law_body_pipes_fuel
  rw [desugar_law_body_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_law_body_pipes body cs) (runFuel kayo_desugar_law_body_pipes_step __k) <;> rfl

theorem desugar_law_body_pipes_dispatch (__k : Nat) (body : KLawBody) (cs : NatScope) :
    runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body cs) = tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (__kayo_fn_desugar_law_body_pipes_fuel __k body cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_law_body_pipes_raw_succ, desugar_law_body_pipes_succ]

theorem desugar_law_body_pipes_return_tag (__k : Nat) (body : KLawBody) (cs : NatScope) (__out : kayo_desugar_law_body_pipesOut)
    (__h : runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body cs) = .ok __out) :
    ∃ __v : (Except String KLawBody), __out = .ret_desugar_law_body_pipes __v ∧ __kayo_fn_desugar_law_body_pipes_fuel __k body cs = .ok __v := by
  rw [desugar_law_body_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_law_body_pipes_fuel __k body cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_law_body_pipes_request_eval {ε : Type} (__k : Nat) (body : KLawBody) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_law_body_pipes (ε := ε) body cs) (runFuel kayo_desugar_law_body_pipes_step __k) =
      match __kayo_fn_desugar_law_body_pipes_fuel __k body cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_law_body_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_law_body_pipes_dispatch]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body cs <;> rfl

theorem desugar_law_body_pipes_request_run (__k : Nat) (body : KLawBody) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_law_body_pipes (ε := Empty) body cs) (runFuel kayo_desugar_law_body_pipes_step __k) = __kayo_fn_desugar_law_body_pipes_fuel __k body cs := by
  unfold KayoProg.run
  rw [desugar_law_body_pipes_request_eval]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body cs <;> rfl


end KayoSpec
