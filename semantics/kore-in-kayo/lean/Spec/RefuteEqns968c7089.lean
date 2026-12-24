module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_lapse_risky_zero (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_lapse_risky_fuel 0 kb p = .timeout := rfl

theorem rf_lapse_risky_raw_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_lapse_risky_step (__k + 1) (.call_rf_lapse_risky kb p) =
      tagOutcome kayo_rf_lapse_riskyOut.ret_rf_lapse_risky (KayoProg.run (__kayo_body_rf_lapse_risky kb p) (runFuel kayo_rf_lapse_risky_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_lapse_risky kb p) (runFuel kayo_rf_lapse_risky_step __k) kayo_rf_lapse_riskyOut.ret_rf_lapse_risky

theorem rf_lapse_risky_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_lapse_risky_fuel (__k + 1) kb p = KayoProg.run (__kayo_body_rf_lapse_risky kb p) (runFuel kayo_rf_lapse_risky_step __k) := by
  unfold __kayo_fn_rf_lapse_risky_fuel
  rw [rf_lapse_risky_raw_succ]
  cases KayoProg.run (__kayo_body_rf_lapse_risky kb p) (runFuel kayo_rf_lapse_risky_step __k) <;> rfl

theorem rf_lapse_risky_dispatch (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_lapse_risky_step __k (.call_rf_lapse_risky kb p) = tagOutcome kayo_rf_lapse_riskyOut.ret_rf_lapse_risky (__kayo_fn_rf_lapse_risky_fuel __k kb p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_lapse_risky_raw_succ, rf_lapse_risky_succ]

theorem rf_lapse_risky_return_tag (__k : Nat) (kb : RfKb) (p : KorePattern) (__out : kayo_rf_lapse_riskyOut)
    (__h : runFuel kayo_rf_lapse_risky_step __k (.call_rf_lapse_risky kb p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_lapse_risky __v ∧ __kayo_fn_rf_lapse_risky_fuel __k kb p = .ok __v := by
  rw [rf_lapse_risky_dispatch] at __h
  cases __r : __kayo_fn_rf_lapse_risky_fuel __k kb p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_lapse_risky_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_lapse_risky (ε := ε) kb p) (runFuel kayo_rf_lapse_risky_step __k) =
      match __kayo_fn_rf_lapse_risky_fuel __k kb p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_lapse_risky KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_lapse_risky_dispatch]
  cases __kayo_fn_rf_lapse_risky_fuel __k kb p <;> rfl

theorem rf_lapse_risky_request_run (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_lapse_risky (ε := Empty) kb p) (runFuel kayo_rf_lapse_risky_step __k) = __kayo_fn_rf_lapse_risky_fuel __k kb p := by
  unfold KayoProg.run
  rw [rf_lapse_risky_request_eval]
  cases __kayo_fn_rf_lapse_risky_fuel __k kb p <;> rfl


theorem rf_void_zero (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_void_fuel 0 kb p = .timeout := rfl

theorem rf_void_raw_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_void_step (__k + 1) (.call_rf_void kb p) =
      tagOutcome kayo_rf_voidOut.ret_rf_void (KayoProg.run (__kayo_body_rf_void kb p) (runFuel kayo_rf_void_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_void kb p) (runFuel kayo_rf_void_step __k) kayo_rf_voidOut.ret_rf_void

theorem rf_void_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_void_fuel (__k + 1) kb p = KayoProg.run (__kayo_body_rf_void kb p) (runFuel kayo_rf_void_step __k) := by
  unfold __kayo_fn_rf_void_fuel
  rw [rf_void_raw_succ]
  cases KayoProg.run (__kayo_body_rf_void kb p) (runFuel kayo_rf_void_step __k) <;> rfl

theorem rf_void_dispatch (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_void_step __k (.call_rf_void kb p) = tagOutcome kayo_rf_voidOut.ret_rf_void (__kayo_fn_rf_void_fuel __k kb p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_void_raw_succ, rf_void_succ]

theorem rf_void_return_tag (__k : Nat) (kb : RfKb) (p : KorePattern) (__out : kayo_rf_voidOut)
    (__h : runFuel kayo_rf_void_step __k (.call_rf_void kb p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_void __v ∧ __kayo_fn_rf_void_fuel __k kb p = .ok __v := by
  rw [rf_void_dispatch] at __h
  cases __r : __kayo_fn_rf_void_fuel __k kb p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_void_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_void (ε := ε) kb p) (runFuel kayo_rf_void_step __k) =
      match __kayo_fn_rf_void_fuel __k kb p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_void KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_void_dispatch]
  cases __kayo_fn_rf_void_fuel __k kb p <;> rfl

theorem rf_void_request_run (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_void (ε := Empty) kb p) (runFuel kayo_rf_void_step __k) = __kayo_fn_rf_void_fuel __k kb p := by
  unfold KayoProg.run
  rw [rf_void_request_eval]
  cases __kayo_fn_rf_void_fuel __k kb p <;> rfl


theorem rf_free_zero (bound : (List String)) (p : KorePattern) :
    __kayo_fn_rf_free_fuel 0 bound p = .timeout := rfl

theorem rf_free_raw_succ (__k : Nat) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_rf_free_step (__k + 1) (.call_rf_free bound p) =
      tagOutcome kayo_rf_freeOut.ret_rf_free (KayoProg.run (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k) kayo_rf_freeOut.ret_rf_free

theorem rf_free_succ (__k : Nat) (bound : (List String)) (p : KorePattern) :
    __kayo_fn_rf_free_fuel (__k + 1) bound p = KayoProg.run (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k) := by
  unfold __kayo_fn_rf_free_fuel
  rw [rf_free_raw_succ]
  cases KayoProg.run (__kayo_body_rf_free bound p) (runFuel kayo_rf_free_step __k) <;> rfl

theorem rf_free_dispatch (__k : Nat) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_rf_free_step __k (.call_rf_free bound p) = tagOutcome kayo_rf_freeOut.ret_rf_free (__kayo_fn_rf_free_fuel __k bound p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_free_raw_succ, rf_free_succ]

theorem rf_free_return_tag (__k : Nat) (bound : (List String)) (p : KorePattern) (__out : kayo_rf_freeOut)
    (__h : runFuel kayo_rf_free_step __k (.call_rf_free bound p) = .ok __out) :
    ∃ __v : (Option (List (String × KoreSort))), __out = .ret_rf_free __v ∧ __kayo_fn_rf_free_fuel __k bound p = .ok __v := by
  rw [rf_free_dispatch] at __h
  cases __r : __kayo_fn_rf_free_fuel __k bound p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_free_request_eval {ε : Type} (__k : Nat) (bound : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_free (ε := ε) bound p) (runFuel kayo_rf_free_step __k) =
      match __kayo_fn_rf_free_fuel __k bound p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_free KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_free_dispatch]
  cases __kayo_fn_rf_free_fuel __k bound p <;> rfl

theorem rf_free_request_run (__k : Nat) (bound : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_free (ε := Empty) bound p) (runFuel kayo_rf_free_step __k) = __kayo_fn_rf_free_fuel __k bound p := by
  unfold KayoProg.run
  rw [rf_free_request_eval]
  cases __kayo_fn_rf_free_fuel __k bound p <;> rfl


end KayoSpec
