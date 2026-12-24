module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem occurs_zero (t : KorePattern) (p : KorePattern) :
    __kayo_fn_occurs_fuel 0 t p = .timeout := rfl

theorem occurs_raw_succ (__k : Nat) (t : KorePattern) (p : KorePattern) :
    runFuel kayo_occurs_step (__k + 1) (.call_occurs t p) =
      tagOutcome kayo_occursOut.ret_occurs (KayoProg.run (__kayo_body_occurs t p) (runFuel kayo_occurs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_occurs t p) (runFuel kayo_occurs_step __k) kayo_occursOut.ret_occurs

theorem occurs_succ (__k : Nat) (t : KorePattern) (p : KorePattern) :
    __kayo_fn_occurs_fuel (__k + 1) t p = KayoProg.run (__kayo_body_occurs t p) (runFuel kayo_occurs_step __k) := by
  unfold __kayo_fn_occurs_fuel
  rw [occurs_raw_succ]
  cases KayoProg.run (__kayo_body_occurs t p) (runFuel kayo_occurs_step __k) <;> rfl

theorem occurs_dispatch (__k : Nat) (t : KorePattern) (p : KorePattern) :
    runFuel kayo_occurs_step __k (.call_occurs t p) = tagOutcome kayo_occursOut.ret_occurs (__kayo_fn_occurs_fuel __k t p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [occurs_raw_succ, occurs_succ]

theorem occurs_return_tag (__k : Nat) (t : KorePattern) (p : KorePattern) (__out : kayo_occursOut)
    (__h : runFuel kayo_occurs_step __k (.call_occurs t p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_occurs __v ∧ __kayo_fn_occurs_fuel __k t p = .ok __v := by
  rw [occurs_dispatch] at __h
  cases __r : __kayo_fn_occurs_fuel __k t p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem occurs_request_eval {ε : Type} (__k : Nat) (t : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_occurs (ε := ε) t p) (runFuel kayo_occurs_step __k) =
      match __kayo_fn_occurs_fuel __k t p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_occurs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, occurs_dispatch]
  cases __kayo_fn_occurs_fuel __k t p <;> rfl

theorem occurs_request_run (__k : Nat) (t : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_occurs (ε := Empty) t p) (runFuel kayo_occurs_step __k) = __kayo_fn_occurs_fuel __k t p := by
  unfold KayoProg.run
  rw [occurs_request_eval]
  cases __kayo_fn_occurs_fuel __k t p <;> rfl


theorem unit_settled_zero (units : (KayoMap String String)) (p : KorePattern) :
    __kayo_fn_unit_settled_fuel 0 units p = .timeout := rfl

theorem unit_settled_raw_succ (__k : Nat) (units : (KayoMap String String)) (p : KorePattern) :
    runFuel kayo_unit_settled_step (__k + 1) (.call_unit_settled units p) =
      tagOutcome kayo_unit_settledOut.ret_unit_settled (KayoProg.run (__kayo_body_unit_settled units p) (runFuel kayo_unit_settled_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unit_settled units p) (runFuel kayo_unit_settled_step __k) kayo_unit_settledOut.ret_unit_settled

theorem unit_settled_succ (__k : Nat) (units : (KayoMap String String)) (p : KorePattern) :
    __kayo_fn_unit_settled_fuel (__k + 1) units p = KayoProg.run (__kayo_body_unit_settled units p) (runFuel kayo_unit_settled_step __k) := by
  unfold __kayo_fn_unit_settled_fuel
  rw [unit_settled_raw_succ]
  cases KayoProg.run (__kayo_body_unit_settled units p) (runFuel kayo_unit_settled_step __k) <;> rfl

theorem unit_settled_dispatch (__k : Nat) (units : (KayoMap String String)) (p : KorePattern) :
    runFuel kayo_unit_settled_step __k (.call_unit_settled units p) = tagOutcome kayo_unit_settledOut.ret_unit_settled (__kayo_fn_unit_settled_fuel __k units p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unit_settled_raw_succ, unit_settled_succ]

theorem unit_settled_return_tag (__k : Nat) (units : (KayoMap String String)) (p : KorePattern) (__out : kayo_unit_settledOut)
    (__h : runFuel kayo_unit_settled_step __k (.call_unit_settled units p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_unit_settled __v ∧ __kayo_fn_unit_settled_fuel __k units p = .ok __v := by
  rw [unit_settled_dispatch] at __h
  cases __r : __kayo_fn_unit_settled_fuel __k units p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unit_settled_request_eval {ε : Type} (__k : Nat) (units : (KayoMap String String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unit_settled (ε := ε) units p) (runFuel kayo_unit_settled_step __k) =
      match __kayo_fn_unit_settled_fuel __k units p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unit_settled KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unit_settled_dispatch]
  cases __kayo_fn_unit_settled_fuel __k units p <;> rfl

theorem unit_settled_request_run (__k : Nat) (units : (KayoMap String String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_unit_settled (ε := Empty) units p) (runFuel kayo_unit_settled_step __k) = __kayo_fn_unit_settled_fuel __k units p := by
  unfold KayoProg.run
  rw [unit_settled_request_eval]
  cases __kayo_fn_unit_settled_fuel __k units p <;> rfl


end KayoSpec
