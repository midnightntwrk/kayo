module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_spread_in_zero (s : KoreSort) (q : KorePattern) (p : KorePattern) :
    __kayo_fn_rf_spread_in_fuel 0 s q p = .timeout := rfl

theorem rf_spread_in_raw_succ (__k : Nat) (s : KoreSort) (q : KorePattern) (p : KorePattern) :
    runFuel kayo_rf_spread_in_step (__k + 1) (.call_rf_spread_in s q p) =
      tagOutcome kayo_rf_spread_inOut.ret_rf_spread_in (KayoProg.run (__kayo_body_rf_spread_in s q p) (runFuel kayo_rf_spread_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_spread_in s q p) (runFuel kayo_rf_spread_in_step __k) kayo_rf_spread_inOut.ret_rf_spread_in

theorem rf_spread_in_succ (__k : Nat) (s : KoreSort) (q : KorePattern) (p : KorePattern) :
    __kayo_fn_rf_spread_in_fuel (__k + 1) s q p = KayoProg.run (__kayo_body_rf_spread_in s q p) (runFuel kayo_rf_spread_in_step __k) := by
  unfold __kayo_fn_rf_spread_in_fuel
  rw [rf_spread_in_raw_succ]
  cases KayoProg.run (__kayo_body_rf_spread_in s q p) (runFuel kayo_rf_spread_in_step __k) <;> rfl

theorem rf_spread_in_dispatch (__k : Nat) (s : KoreSort) (q : KorePattern) (p : KorePattern) :
    runFuel kayo_rf_spread_in_step __k (.call_rf_spread_in s q p) = tagOutcome kayo_rf_spread_inOut.ret_rf_spread_in (__kayo_fn_rf_spread_in_fuel __k s q p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_spread_in_raw_succ, rf_spread_in_succ]

theorem rf_spread_in_return_tag (__k : Nat) (s : KoreSort) (q : KorePattern) (p : KorePattern) (__out : kayo_rf_spread_inOut)
    (__h : runFuel kayo_rf_spread_in_step __k (.call_rf_spread_in s q p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_rf_spread_in __v ∧ __kayo_fn_rf_spread_in_fuel __k s q p = .ok __v := by
  rw [rf_spread_in_dispatch] at __h
  cases __r : __kayo_fn_rf_spread_in_fuel __k s q p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_spread_in_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (q : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_spread_in (ε := ε) s q p) (runFuel kayo_rf_spread_in_step __k) =
      match __kayo_fn_rf_spread_in_fuel __k s q p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_spread_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_spread_in_dispatch]
  cases __kayo_fn_rf_spread_in_fuel __k s q p <;> rfl

theorem rf_spread_in_request_run (__k : Nat) (s : KoreSort) (q : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_spread_in (ε := Empty) s q p) (runFuel kayo_rf_spread_in_step __k) = __kayo_fn_rf_spread_in_fuel __k s q p := by
  unfold KayoProg.run
  rw [rf_spread_in_request_eval]
  cases __kayo_fn_rf_spread_in_fuel __k s q p <;> rfl


theorem rf_applications_zero (p : KorePattern) :
    __kayo_fn_rf_applications_fuel 0 p = .timeout := rfl

theorem rf_applications_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_applications_step (__k + 1) (.call_rf_applications p) =
      tagOutcome kayo_rf_applicationsOut.ret_rf_applications (KayoProg.run (__kayo_body_rf_applications p) (runFuel kayo_rf_applications_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_applications p) (runFuel kayo_rf_applications_step __k) kayo_rf_applicationsOut.ret_rf_applications

theorem rf_applications_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_applications_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_applications p) (runFuel kayo_rf_applications_step __k) := by
  unfold __kayo_fn_rf_applications_fuel
  rw [rf_applications_raw_succ]
  cases KayoProg.run (__kayo_body_rf_applications p) (runFuel kayo_rf_applications_step __k) <;> rfl

theorem rf_applications_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_applications_step __k (.call_rf_applications p) = tagOutcome kayo_rf_applicationsOut.ret_rf_applications (__kayo_fn_rf_applications_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_applications_raw_succ, rf_applications_succ]

theorem rf_applications_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_applicationsOut)
    (__h : runFuel kayo_rf_applications_step __k (.call_rf_applications p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_rf_applications __v ∧ __kayo_fn_rf_applications_fuel __k p = .ok __v := by
  rw [rf_applications_dispatch] at __h
  cases __r : __kayo_fn_rf_applications_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_applications_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_applications (ε := ε) p) (runFuel kayo_rf_applications_step __k) =
      match __kayo_fn_rf_applications_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_applications KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_applications_dispatch]
  cases __kayo_fn_rf_applications_fuel __k p <;> rfl

theorem rf_applications_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_applications (ε := Empty) p) (runFuel kayo_rf_applications_step __k) = __kayo_fn_rf_applications_fuel __k p := by
  unfold KayoProg.run
  rw [rf_applications_request_eval]
  cases __kayo_fn_rf_applications_fuel __k p <;> rfl


theorem rf_norm_zero (th : Theory) (kb : RfKb) (eqns : (KayoMap String (List Eqn))) (depth : Int) (p : KorePattern) :
    __kayo_fn_rf_norm_fuel 0 th kb eqns depth p = .timeout := rfl

theorem rf_norm_raw_succ (__k : Nat) (th : Theory) (kb : RfKb) (eqns : (KayoMap String (List Eqn))) (depth : Int) (p : KorePattern) :
    runFuel kayo_rf_norm_step (__k + 1) (.call_rf_norm th kb eqns depth p) =
      tagOutcome kayo_rf_normOut.ret_rf_norm (KayoProg.run (__kayo_body_rf_norm th kb eqns depth p) (runFuel kayo_rf_norm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_norm th kb eqns depth p) (runFuel kayo_rf_norm_step __k) kayo_rf_normOut.ret_rf_norm

theorem rf_norm_succ (__k : Nat) (th : Theory) (kb : RfKb) (eqns : (KayoMap String (List Eqn))) (depth : Int) (p : KorePattern) :
    __kayo_fn_rf_norm_fuel (__k + 1) th kb eqns depth p = KayoProg.run (__kayo_body_rf_norm th kb eqns depth p) (runFuel kayo_rf_norm_step __k) := by
  unfold __kayo_fn_rf_norm_fuel
  rw [rf_norm_raw_succ]
  cases KayoProg.run (__kayo_body_rf_norm th kb eqns depth p) (runFuel kayo_rf_norm_step __k) <;> rfl

theorem rf_norm_dispatch (__k : Nat) (th : Theory) (kb : RfKb) (eqns : (KayoMap String (List Eqn))) (depth : Int) (p : KorePattern) :
    runFuel kayo_rf_norm_step __k (.call_rf_norm th kb eqns depth p) = tagOutcome kayo_rf_normOut.ret_rf_norm (__kayo_fn_rf_norm_fuel __k th kb eqns depth p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_norm_raw_succ, rf_norm_succ]

theorem rf_norm_return_tag (__k : Nat) (th : Theory) (kb : RfKb) (eqns : (KayoMap String (List Eqn))) (depth : Int) (p : KorePattern) (__out : kayo_rf_normOut)
    (__h : runFuel kayo_rf_norm_step __k (.call_rf_norm th kb eqns depth p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_rf_norm __v ∧ __kayo_fn_rf_norm_fuel __k th kb eqns depth p = .ok __v := by
  rw [rf_norm_dispatch] at __h
  cases __r : __kayo_fn_rf_norm_fuel __k th kb eqns depth p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_norm_request_eval {ε : Type} (__k : Nat) (th : Theory) (kb : RfKb) (eqns : (KayoMap String (List Eqn))) (depth : Int) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_norm (ε := ε) th kb eqns depth p) (runFuel kayo_rf_norm_step __k) =
      match __kayo_fn_rf_norm_fuel __k th kb eqns depth p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_norm KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_norm_dispatch]
  cases __kayo_fn_rf_norm_fuel __k th kb eqns depth p <;> rfl

theorem rf_norm_request_run (__k : Nat) (th : Theory) (kb : RfKb) (eqns : (KayoMap String (List Eqn))) (depth : Int) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_norm (ε := Empty) th kb eqns depth p) (runFuel kayo_rf_norm_step __k) = __kayo_fn_rf_norm_fuel __k th kb eqns depth p := by
  unfold KayoProg.run
  rw [rf_norm_request_eval]
  cases __kayo_fn_rf_norm_fuel __k th kb eqns depth p <;> rfl


end KayoSpec
