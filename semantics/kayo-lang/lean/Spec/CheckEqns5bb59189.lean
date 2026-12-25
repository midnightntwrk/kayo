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

theorem v2_bind_zero (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_v2_bind_fuel 0 names args acc = .timeout := rfl

theorem v2_bind_raw_succ (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_v2_bind_step (__k + 1) (.call_v2_bind names args acc) =
      tagOutcome kayo_v2_bindOut.ret_v2_bind (KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) kayo_v2_bindOut.ret_v2_bind

theorem v2_bind_succ (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_v2_bind_fuel (__k + 1) names args acc = KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) := by
  unfold __kayo_fn_v2_bind_fuel
  rw [v2_bind_raw_succ]
  cases KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) <;> rfl

theorem v2_bind_dispatch (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_v2_bind_step __k (.call_v2_bind names args acc) = tagOutcome kayo_v2_bindOut.ret_v2_bind (__kayo_fn_v2_bind_fuel __k names args acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_bind_raw_succ, v2_bind_succ]

theorem v2_bind_return_tag (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) (__out : kayo_v2_bindOut)
    (__h : runFuel kayo_v2_bind_step __k (.call_v2_bind names args acc) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_v2_bind __v ∧ __kayo_fn_v2_bind_fuel __k names args acc = .ok __v := by
  rw [v2_bind_dispatch] at __h
  cases __r : __kayo_fn_v2_bind_fuel __k names args acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_bind_request_eval {ε : Type} (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_v2_bind (ε := ε) names args acc) (runFuel kayo_v2_bind_step __k) =
      match __kayo_fn_v2_bind_fuel __k names args acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_bind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_bind_dispatch]
  cases __kayo_fn_v2_bind_fuel __k names args acc <;> rfl

theorem v2_bind_request_run (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_v2_bind (ε := Empty) names args acc) (runFuel kayo_v2_bind_step __k) = __kayo_fn_v2_bind_fuel __k names args acc := by
  unfold KayoProg.run
  rw [v2_bind_request_eval]
  cases __kayo_fn_v2_bind_fuel __k names args acc <;> rfl


theorem resolve_head_zero (t : KType) (cs : NatScope) :
    __kayo_fn_resolve_head_fuel 0 t cs = .timeout := rfl

theorem resolve_head_raw_succ (__k : Nat) (t : KType) (cs : NatScope) :
    runFuel kayo_resolve_head_step (__k + 1) (.call_resolve_head t cs) =
      tagOutcome kayo_resolve_headOut.ret_resolve_head (KayoProg.run (__kayo_body_resolve_head t cs) (runFuel kayo_resolve_head_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_head t cs) (runFuel kayo_resolve_head_step __k) kayo_resolve_headOut.ret_resolve_head

theorem resolve_head_succ (__k : Nat) (t : KType) (cs : NatScope) :
    __kayo_fn_resolve_head_fuel (__k + 1) t cs = KayoProg.run (__kayo_body_resolve_head t cs) (runFuel kayo_resolve_head_step __k) := by
  unfold __kayo_fn_resolve_head_fuel
  rw [resolve_head_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_head t cs) (runFuel kayo_resolve_head_step __k) <;> rfl

theorem resolve_head_dispatch (__k : Nat) (t : KType) (cs : NatScope) :
    runFuel kayo_resolve_head_step __k (.call_resolve_head t cs) = tagOutcome kayo_resolve_headOut.ret_resolve_head (__kayo_fn_resolve_head_fuel __k t cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_head_raw_succ, resolve_head_succ]

theorem resolve_head_return_tag (__k : Nat) (t : KType) (cs : NatScope) (__out : kayo_resolve_headOut)
    (__h : runFuel kayo_resolve_head_step __k (.call_resolve_head t cs) = .ok __out) :
    ∃ __v : (Except String KType), __out = .ret_resolve_head __v ∧ __kayo_fn_resolve_head_fuel __k t cs = .ok __v := by
  rw [resolve_head_dispatch] at __h
  cases __r : __kayo_fn_resolve_head_fuel __k t cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_head_request_eval {ε : Type} (__k : Nat) (t : KType) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_head (ε := ε) t cs) (runFuel kayo_resolve_head_step __k) =
      match __kayo_fn_resolve_head_fuel __k t cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_head KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_head_dispatch]
  cases __kayo_fn_resolve_head_fuel __k t cs <;> rfl

theorem resolve_head_request_run (__k : Nat) (t : KType) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_head (ε := Empty) t cs) (runFuel kayo_resolve_head_step __k) = __kayo_fn_resolve_head_fuel __k t cs := by
  unfold KayoProg.run
  rw [resolve_head_request_eval]
  cases __kayo_fn_resolve_head_fuel __k t cs <;> rfl


end KayoSpec
