module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_calls_only_zero (p : KorePattern) :
    __kayo_fn_gk_calls_only_fuel 0 p = .timeout := rfl

theorem gk_calls_only_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_calls_only_step (__k + 1) (.call_gk_calls_only p) =
      tagOutcome kayo_gk_calls_onlyOut.ret_gk_calls_only (KayoProg.run (__kayo_body_gk_calls_only p) (runFuel kayo_gk_calls_only_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_calls_only p) (runFuel kayo_gk_calls_only_step __k) kayo_gk_calls_onlyOut.ret_gk_calls_only

theorem gk_calls_only_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_gk_calls_only_fuel (__k + 1) p = KayoProg.run (__kayo_body_gk_calls_only p) (runFuel kayo_gk_calls_only_step __k) := by
  unfold __kayo_fn_gk_calls_only_fuel
  rw [gk_calls_only_raw_succ]
  cases KayoProg.run (__kayo_body_gk_calls_only p) (runFuel kayo_gk_calls_only_step __k) <;> rfl

theorem gk_calls_only_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_calls_only_step __k (.call_gk_calls_only p) = tagOutcome kayo_gk_calls_onlyOut.ret_gk_calls_only (__kayo_fn_gk_calls_only_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_calls_only_raw_succ, gk_calls_only_succ]

theorem gk_calls_only_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_gk_calls_onlyOut)
    (__h : runFuel kayo_gk_calls_only_step __k (.call_gk_calls_only p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_calls_only __v ∧ __kayo_fn_gk_calls_only_fuel __k p = .ok __v := by
  rw [gk_calls_only_dispatch] at __h
  cases __r : __kayo_fn_gk_calls_only_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_calls_only_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_calls_only (ε := ε) p) (runFuel kayo_gk_calls_only_step __k) =
      match __kayo_fn_gk_calls_only_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_calls_only KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_calls_only_dispatch]
  cases __kayo_fn_gk_calls_only_fuel __k p <;> rfl

theorem gk_calls_only_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_calls_only (ε := Empty) p) (runFuel kayo_gk_calls_only_step __k) = __kayo_fn_gk_calls_only_fuel __k p := by
  unfold KayoProg.run
  rw [gk_calls_only_request_eval]
  cases __kayo_fn_gk_calls_only_fuel __k p <;> rfl


theorem gk_built_zero (cx : GkCx) (p : KorePattern) :
    __kayo_fn_gk_built_fuel 0 cx p = .timeout := rfl

theorem gk_built_raw_succ (__k : Nat) (cx : GkCx) (p : KorePattern) :
    runFuel kayo_gk_built_step (__k + 1) (.call_gk_built cx p) =
      tagOutcome kayo_gk_builtOut.ret_gk_built (KayoProg.run (__kayo_body_gk_built cx p) (runFuel kayo_gk_built_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_built cx p) (runFuel kayo_gk_built_step __k) kayo_gk_builtOut.ret_gk_built

theorem gk_built_succ (__k : Nat) (cx : GkCx) (p : KorePattern) :
    __kayo_fn_gk_built_fuel (__k + 1) cx p = KayoProg.run (__kayo_body_gk_built cx p) (runFuel kayo_gk_built_step __k) := by
  unfold __kayo_fn_gk_built_fuel
  rw [gk_built_raw_succ]
  cases KayoProg.run (__kayo_body_gk_built cx p) (runFuel kayo_gk_built_step __k) <;> rfl

theorem gk_built_dispatch (__k : Nat) (cx : GkCx) (p : KorePattern) :
    runFuel kayo_gk_built_step __k (.call_gk_built cx p) = tagOutcome kayo_gk_builtOut.ret_gk_built (__kayo_fn_gk_built_fuel __k cx p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_built_raw_succ, gk_built_succ]

theorem gk_built_return_tag (__k : Nat) (cx : GkCx) (p : KorePattern) (__out : kayo_gk_builtOut)
    (__h : runFuel kayo_gk_built_step __k (.call_gk_built cx p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_built __v ∧ __kayo_fn_gk_built_fuel __k cx p = .ok __v := by
  rw [gk_built_dispatch] at __h
  cases __r : __kayo_fn_gk_built_fuel __k cx p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_built_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_built (ε := ε) cx p) (runFuel kayo_gk_built_step __k) =
      match __kayo_fn_gk_built_fuel __k cx p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_built KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_built_dispatch]
  cases __kayo_fn_gk_built_fuel __k cx p <;> rfl

theorem gk_built_request_run (__k : Nat) (cx : GkCx) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_built (ε := Empty) cx p) (runFuel kayo_gk_built_step __k) = __kayo_fn_gk_built_fuel __k cx p := by
  unfold KayoProg.run
  rw [gk_built_request_eval]
  cases __kayo_fn_gk_built_fuel __k cx p <;> rfl


theorem gk_parts_zero (acc : (KayoSet KorePattern)) (p : KorePattern) :
    __kayo_fn_gk_parts_fuel 0 acc p = .timeout := rfl

theorem gk_parts_raw_succ (__k : Nat) (acc : (KayoSet KorePattern)) (p : KorePattern) :
    runFuel kayo_gk_parts_step (__k + 1) (.call_gk_parts acc p) =
      tagOutcome kayo_gk_partsOut.ret_gk_parts (KayoProg.run (__kayo_body_gk_parts acc p) (runFuel kayo_gk_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_parts acc p) (runFuel kayo_gk_parts_step __k) kayo_gk_partsOut.ret_gk_parts

theorem gk_parts_succ (__k : Nat) (acc : (KayoSet KorePattern)) (p : KorePattern) :
    __kayo_fn_gk_parts_fuel (__k + 1) acc p = KayoProg.run (__kayo_body_gk_parts acc p) (runFuel kayo_gk_parts_step __k) := by
  unfold __kayo_fn_gk_parts_fuel
  rw [gk_parts_raw_succ]
  cases KayoProg.run (__kayo_body_gk_parts acc p) (runFuel kayo_gk_parts_step __k) <;> rfl

theorem gk_parts_dispatch (__k : Nat) (acc : (KayoSet KorePattern)) (p : KorePattern) :
    runFuel kayo_gk_parts_step __k (.call_gk_parts acc p) = tagOutcome kayo_gk_partsOut.ret_gk_parts (__kayo_fn_gk_parts_fuel __k acc p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_parts_raw_succ, gk_parts_succ]

theorem gk_parts_return_tag (__k : Nat) (acc : (KayoSet KorePattern)) (p : KorePattern) (__out : kayo_gk_partsOut)
    (__h : runFuel kayo_gk_parts_step __k (.call_gk_parts acc p) = .ok __out) :
    ∃ __v : (KayoSet KorePattern), __out = .ret_gk_parts __v ∧ __kayo_fn_gk_parts_fuel __k acc p = .ok __v := by
  rw [gk_parts_dispatch] at __h
  cases __r : __kayo_fn_gk_parts_fuel __k acc p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_parts_request_eval {ε : Type} (__k : Nat) (acc : (KayoSet KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_parts (ε := ε) acc p) (runFuel kayo_gk_parts_step __k) =
      match __kayo_fn_gk_parts_fuel __k acc p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_parts_dispatch]
  cases __kayo_fn_gk_parts_fuel __k acc p <;> rfl

theorem gk_parts_request_run (__k : Nat) (acc : (KayoSet KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_parts (ε := Empty) acc p) (runFuel kayo_gk_parts_step __k) = __kayo_fn_gk_parts_fuel __k acc p := by
  unfold KayoProg.run
  rw [gk_parts_request_eval]
  cases __kayo_fn_gk_parts_fuel __k acc p <;> rfl


end KayoSpec
