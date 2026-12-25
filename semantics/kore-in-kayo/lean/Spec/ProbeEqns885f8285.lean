module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem writes_infinity_zero (p : KorePattern) :
    __kayo_fn_writes_infinity_fuel 0 p = .timeout := rfl

theorem writes_infinity_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_writes_infinity_step (__k + 1) (.call_writes_infinity p) =
      tagOutcome kayo_writes_infinityOut.ret_writes_infinity (KayoProg.run (__kayo_body_writes_infinity p) (runFuel kayo_writes_infinity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_writes_infinity p) (runFuel kayo_writes_infinity_step __k) kayo_writes_infinityOut.ret_writes_infinity

theorem writes_infinity_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_writes_infinity_fuel (__k + 1) p = KayoProg.run (__kayo_body_writes_infinity p) (runFuel kayo_writes_infinity_step __k) := by
  unfold __kayo_fn_writes_infinity_fuel
  rw [writes_infinity_raw_succ]
  cases KayoProg.run (__kayo_body_writes_infinity p) (runFuel kayo_writes_infinity_step __k) <;> rfl

theorem writes_infinity_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_writes_infinity_step __k (.call_writes_infinity p) = tagOutcome kayo_writes_infinityOut.ret_writes_infinity (__kayo_fn_writes_infinity_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [writes_infinity_raw_succ, writes_infinity_succ]

theorem writes_infinity_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_writes_infinityOut)
    (__h : runFuel kayo_writes_infinity_step __k (.call_writes_infinity p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_writes_infinity __v ∧ __kayo_fn_writes_infinity_fuel __k p = .ok __v := by
  rw [writes_infinity_dispatch] at __h
  cases __r : __kayo_fn_writes_infinity_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem writes_infinity_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_writes_infinity (ε := ε) p) (runFuel kayo_writes_infinity_step __k) =
      match __kayo_fn_writes_infinity_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_writes_infinity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, writes_infinity_dispatch]
  cases __kayo_fn_writes_infinity_fuel __k p <;> rfl

theorem writes_infinity_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_writes_infinity (ε := Empty) p) (runFuel kayo_writes_infinity_step __k) = __kayo_fn_writes_infinity_fuel __k p := by
  unfold KayoProg.run
  rw [writes_infinity_request_eval]
  cases __kayo_fn_writes_infinity_fuel __k p <;> rfl


theorem has_dv_zero (p : KorePattern) :
    __kayo_fn_has_dv_fuel 0 p = .timeout := rfl

theorem has_dv_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_dv_step (__k + 1) (.call_has_dv p) =
      tagOutcome kayo_has_dvOut.ret_has_dv (KayoProg.run (__kayo_body_has_dv p) (runFuel kayo_has_dv_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_dv p) (runFuel kayo_has_dv_step __k) kayo_has_dvOut.ret_has_dv

theorem has_dv_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_has_dv_fuel (__k + 1) p = KayoProg.run (__kayo_body_has_dv p) (runFuel kayo_has_dv_step __k) := by
  unfold __kayo_fn_has_dv_fuel
  rw [has_dv_raw_succ]
  cases KayoProg.run (__kayo_body_has_dv p) (runFuel kayo_has_dv_step __k) <;> rfl

theorem has_dv_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_dv_step __k (.call_has_dv p) = tagOutcome kayo_has_dvOut.ret_has_dv (__kayo_fn_has_dv_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_dv_raw_succ, has_dv_succ]

theorem has_dv_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_has_dvOut)
    (__h : runFuel kayo_has_dv_step __k (.call_has_dv p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_dv __v ∧ __kayo_fn_has_dv_fuel __k p = .ok __v := by
  rw [has_dv_dispatch] at __h
  cases __r : __kayo_fn_has_dv_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_dv_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_has_dv (ε := ε) p) (runFuel kayo_has_dv_step __k) =
      match __kayo_fn_has_dv_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_dv KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_dv_dispatch]
  cases __kayo_fn_has_dv_fuel __k p <;> rfl

theorem has_dv_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_has_dv (ε := Empty) p) (runFuel kayo_has_dv_step __k) = __kayo_fn_has_dv_fuel __k p := by
  unfold KayoProg.run
  rw [has_dv_request_eval]
  cases __kayo_fn_has_dv_fuel __k p <;> rfl


end KayoSpec
