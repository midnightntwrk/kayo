module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_odd_rhs_zero (p : KorePattern) :
    __kayo_fn_rf_odd_rhs_fuel 0 p = .timeout := rfl

theorem rf_odd_rhs_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_odd_rhs_step (__k + 1) (.call_rf_odd_rhs p) =
      tagOutcome kayo_rf_odd_rhsOut.ret_rf_odd_rhs (KayoProg.run (__kayo_body_rf_odd_rhs p) (runFuel kayo_rf_odd_rhs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_odd_rhs p) (runFuel kayo_rf_odd_rhs_step __k) kayo_rf_odd_rhsOut.ret_rf_odd_rhs

theorem rf_odd_rhs_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_odd_rhs_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_odd_rhs p) (runFuel kayo_rf_odd_rhs_step __k) := by
  unfold __kayo_fn_rf_odd_rhs_fuel
  rw [rf_odd_rhs_raw_succ]
  cases KayoProg.run (__kayo_body_rf_odd_rhs p) (runFuel kayo_rf_odd_rhs_step __k) <;> rfl

theorem rf_odd_rhs_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_odd_rhs_step __k (.call_rf_odd_rhs p) = tagOutcome kayo_rf_odd_rhsOut.ret_rf_odd_rhs (__kayo_fn_rf_odd_rhs_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_odd_rhs_raw_succ, rf_odd_rhs_succ]

theorem rf_odd_rhs_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_odd_rhsOut)
    (__h : runFuel kayo_rf_odd_rhs_step __k (.call_rf_odd_rhs p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_odd_rhs __v ∧ __kayo_fn_rf_odd_rhs_fuel __k p = .ok __v := by
  rw [rf_odd_rhs_dispatch] at __h
  cases __r : __kayo_fn_rf_odd_rhs_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_odd_rhs_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_odd_rhs (ε := ε) p) (runFuel kayo_rf_odd_rhs_step __k) =
      match __kayo_fn_rf_odd_rhs_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_odd_rhs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_odd_rhs_dispatch]
  cases __kayo_fn_rf_odd_rhs_fuel __k p <;> rfl

theorem rf_odd_rhs_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_odd_rhs (ε := Empty) p) (runFuel kayo_rf_odd_rhs_step __k) = __kayo_fn_rf_odd_rhs_fuel __k p := by
  unfold KayoProg.run
  rw [rf_odd_rhs_request_eval]
  cases __kayo_fn_rf_odd_rhs_fuel __k p <;> rfl


theorem rigid_leaves_zero (p : KorePattern) :
    __kayo_fn_rigid_leaves_fuel 0 p = .timeout := rfl

theorem rigid_leaves_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rigid_leaves_step (__k + 1) (.call_rigid_leaves p) =
      tagOutcome kayo_rigid_leavesOut.ret_rigid_leaves (KayoProg.run (__kayo_body_rigid_leaves p) (runFuel kayo_rigid_leaves_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rigid_leaves p) (runFuel kayo_rigid_leaves_step __k) kayo_rigid_leavesOut.ret_rigid_leaves

theorem rigid_leaves_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rigid_leaves_fuel (__k + 1) p = KayoProg.run (__kayo_body_rigid_leaves p) (runFuel kayo_rigid_leaves_step __k) := by
  unfold __kayo_fn_rigid_leaves_fuel
  rw [rigid_leaves_raw_succ]
  cases KayoProg.run (__kayo_body_rigid_leaves p) (runFuel kayo_rigid_leaves_step __k) <;> rfl

theorem rigid_leaves_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rigid_leaves_step __k (.call_rigid_leaves p) = tagOutcome kayo_rigid_leavesOut.ret_rigid_leaves (__kayo_fn_rigid_leaves_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rigid_leaves_raw_succ, rigid_leaves_succ]

theorem rigid_leaves_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rigid_leavesOut)
    (__h : runFuel kayo_rigid_leaves_step __k (.call_rigid_leaves p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_rigid_leaves __v ∧ __kayo_fn_rigid_leaves_fuel __k p = .ok __v := by
  rw [rigid_leaves_dispatch] at __h
  cases __r : __kayo_fn_rigid_leaves_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rigid_leaves_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rigid_leaves (ε := ε) p) (runFuel kayo_rigid_leaves_step __k) =
      match __kayo_fn_rigid_leaves_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rigid_leaves KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rigid_leaves_dispatch]
  cases __kayo_fn_rigid_leaves_fuel __k p <;> rfl

theorem rigid_leaves_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rigid_leaves (ε := Empty) p) (runFuel kayo_rigid_leaves_step __k) = __kayo_fn_rigid_leaves_fuel __k p := by
  unfold KayoProg.run
  rw [rigid_leaves_request_eval]
  cases __kayo_fn_rigid_leaves_fuel __k p <;> rfl


theorem rf_singleton_zero (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_singleton_fuel 0 kb p = .timeout := rfl

theorem rf_singleton_raw_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_singleton_step (__k + 1) (.call_rf_singleton kb p) =
      tagOutcome kayo_rf_singletonOut.ret_rf_singleton (KayoProg.run (__kayo_body_rf_singleton kb p) (runFuel kayo_rf_singleton_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_singleton kb p) (runFuel kayo_rf_singleton_step __k) kayo_rf_singletonOut.ret_rf_singleton

theorem rf_singleton_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_singleton_fuel (__k + 1) kb p = KayoProg.run (__kayo_body_rf_singleton kb p) (runFuel kayo_rf_singleton_step __k) := by
  unfold __kayo_fn_rf_singleton_fuel
  rw [rf_singleton_raw_succ]
  cases KayoProg.run (__kayo_body_rf_singleton kb p) (runFuel kayo_rf_singleton_step __k) <;> rfl

theorem rf_singleton_dispatch (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_singleton_step __k (.call_rf_singleton kb p) = tagOutcome kayo_rf_singletonOut.ret_rf_singleton (__kayo_fn_rf_singleton_fuel __k kb p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_singleton_raw_succ, rf_singleton_succ]

theorem rf_singleton_return_tag (__k : Nat) (kb : RfKb) (p : KorePattern) (__out : kayo_rf_singletonOut)
    (__h : runFuel kayo_rf_singleton_step __k (.call_rf_singleton kb p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_singleton __v ∧ __kayo_fn_rf_singleton_fuel __k kb p = .ok __v := by
  rw [rf_singleton_dispatch] at __h
  cases __r : __kayo_fn_rf_singleton_fuel __k kb p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_singleton_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_singleton (ε := ε) kb p) (runFuel kayo_rf_singleton_step __k) =
      match __kayo_fn_rf_singleton_fuel __k kb p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_singleton KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_singleton_dispatch]
  cases __kayo_fn_rf_singleton_fuel __k kb p <;> rfl

theorem rf_singleton_request_run (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_singleton (ε := Empty) kb p) (runFuel kayo_rf_singleton_step __k) = __kayo_fn_rf_singleton_fuel __k kb p := by
  unfold KayoProg.run
  rw [rf_singleton_request_eval]
  cases __kayo_fn_rf_singleton_fuel __k kb p <;> rfl


end KayoSpec
