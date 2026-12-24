module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem can_hold_zero (apart : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_can_hold_fuel 0 apart p = .timeout := rfl

theorem can_hold_raw_succ (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_can_hold_step (__k + 1) (.call_can_hold apart p) =
      tagOutcome kayo_can_holdOut.ret_can_hold (KayoProg.run (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k) kayo_can_holdOut.ret_can_hold

theorem can_hold_succ (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_can_hold_fuel (__k + 1) apart p = KayoProg.run (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k) := by
  unfold __kayo_fn_can_hold_fuel
  rw [can_hold_raw_succ]
  cases KayoProg.run (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k) <;> rfl

theorem can_hold_dispatch (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_can_hold_step __k (.call_can_hold apart p) = tagOutcome kayo_can_holdOut.ret_can_hold (__kayo_fn_can_hold_fuel __k apart p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [can_hold_raw_succ, can_hold_succ]

theorem can_hold_return_tag (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) (__out : kayo_can_holdOut)
    (__h : runFuel kayo_can_hold_step __k (.call_can_hold apart p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_can_hold __v ∧ __kayo_fn_can_hold_fuel __k apart p = .ok __v := by
  rw [can_hold_dispatch] at __h
  cases __r : __kayo_fn_can_hold_fuel __k apart p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem can_hold_request_eval {ε : Type} (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_can_hold (ε := ε) apart p) (runFuel kayo_can_hold_step __k) =
      match __kayo_fn_can_hold_fuel __k apart p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_can_hold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, can_hold_dispatch]
  cases __kayo_fn_can_hold_fuel __k apart p <;> rfl

theorem can_hold_request_run (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_can_hold (ε := Empty) apart p) (runFuel kayo_can_hold_step __k) = __kayo_fn_can_hold_fuel __k apart p := by
  unfold KayoProg.run
  rw [can_hold_request_eval]
  cases __kayo_fn_can_hold_fuel __k apart p <;> rfl


theorem takes_zero_zero (p : KorePattern) :
    __kayo_fn_takes_zero_fuel 0 p = .timeout := rfl

theorem takes_zero_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_takes_zero_step (__k + 1) (.call_takes_zero p) =
      tagOutcome kayo_takes_zeroOut.ret_takes_zero (KayoProg.run (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k) kayo_takes_zeroOut.ret_takes_zero

theorem takes_zero_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_takes_zero_fuel (__k + 1) p = KayoProg.run (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k) := by
  unfold __kayo_fn_takes_zero_fuel
  rw [takes_zero_raw_succ]
  cases KayoProg.run (__kayo_body_takes_zero p) (runFuel kayo_takes_zero_step __k) <;> rfl

theorem takes_zero_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_takes_zero_step __k (.call_takes_zero p) = tagOutcome kayo_takes_zeroOut.ret_takes_zero (__kayo_fn_takes_zero_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [takes_zero_raw_succ, takes_zero_succ]

theorem takes_zero_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_takes_zeroOut)
    (__h : runFuel kayo_takes_zero_step __k (.call_takes_zero p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_takes_zero __v ∧ __kayo_fn_takes_zero_fuel __k p = .ok __v := by
  rw [takes_zero_dispatch] at __h
  cases __r : __kayo_fn_takes_zero_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem takes_zero_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_takes_zero (ε := ε) p) (runFuel kayo_takes_zero_step __k) =
      match __kayo_fn_takes_zero_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_takes_zero KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, takes_zero_dispatch]
  cases __kayo_fn_takes_zero_fuel __k p <;> rfl

theorem takes_zero_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_takes_zero (ε := Empty) p) (runFuel kayo_takes_zero_step __k) = __kayo_fn_takes_zero_fuel __k p := by
  unfold KayoProg.run
  rw [takes_zero_request_eval]
  cases __kayo_fn_takes_zero_fuel __k p <;> rfl


end KayoSpec
