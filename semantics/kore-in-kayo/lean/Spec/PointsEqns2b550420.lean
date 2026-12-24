module
public import Spec.Points

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem call_count_zero (f : String) (p : KorePattern) :
    __kayo_fn_call_count_fuel 0 f p = .timeout := rfl

theorem call_count_raw_succ (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_call_count_step (__k + 1) (.call_call_count f p) =
      tagOutcome kayo_call_countOut.ret_call_count (KayoProg.run (__kayo_body_call_count f p) (runFuel kayo_call_count_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_call_count f p) (runFuel kayo_call_count_step __k) kayo_call_countOut.ret_call_count

theorem call_count_succ (__k : Nat) (f : String) (p : KorePattern) :
    __kayo_fn_call_count_fuel (__k + 1) f p = KayoProg.run (__kayo_body_call_count f p) (runFuel kayo_call_count_step __k) := by
  unfold __kayo_fn_call_count_fuel
  rw [call_count_raw_succ]
  cases KayoProg.run (__kayo_body_call_count f p) (runFuel kayo_call_count_step __k) <;> rfl

theorem call_count_dispatch (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_call_count_step __k (.call_call_count f p) = tagOutcome kayo_call_countOut.ret_call_count (__kayo_fn_call_count_fuel __k f p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [call_count_raw_succ, call_count_succ]

theorem call_count_return_tag (__k : Nat) (f : String) (p : KorePattern) (__out : kayo_call_countOut)
    (__h : runFuel kayo_call_count_step __k (.call_call_count f p) = .ok __out) :
    ∃ __v : Int, __out = .ret_call_count __v ∧ __kayo_fn_call_count_fuel __k f p = .ok __v := by
  rw [call_count_dispatch] at __h
  cases __r : __kayo_fn_call_count_fuel __k f p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem call_count_request_eval {ε : Type} (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_call_count (ε := ε) f p) (runFuel kayo_call_count_step __k) =
      match __kayo_fn_call_count_fuel __k f p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_call_count KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, call_count_dispatch]
  cases __kayo_fn_call_count_fuel __k f p <;> rfl

theorem call_count_request_run (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_call_count (ε := Empty) f p) (runFuel kayo_call_count_step __k) = __kayo_fn_call_count_fuel __k f p := by
  unfold KayoProg.run
  rw [call_count_request_eval]
  cases __kayo_fn_call_count_fuel __k f p <;> rfl


theorem premise_defined_zero (fs : (List String)) (p : KorePattern) :
    __kayo_fn_premise_defined_fuel 0 fs p = .timeout := rfl

theorem premise_defined_raw_succ (__k : Nat) (fs : (List String)) (p : KorePattern) :
    runFuel kayo_premise_defined_step (__k + 1) (.call_premise_defined fs p) =
      tagOutcome kayo_premise_definedOut.ret_premise_defined (KayoProg.run (__kayo_body_premise_defined fs p) (runFuel kayo_premise_defined_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_premise_defined fs p) (runFuel kayo_premise_defined_step __k) kayo_premise_definedOut.ret_premise_defined

theorem premise_defined_succ (__k : Nat) (fs : (List String)) (p : KorePattern) :
    __kayo_fn_premise_defined_fuel (__k + 1) fs p = KayoProg.run (__kayo_body_premise_defined fs p) (runFuel kayo_premise_defined_step __k) := by
  unfold __kayo_fn_premise_defined_fuel
  rw [premise_defined_raw_succ]
  cases KayoProg.run (__kayo_body_premise_defined fs p) (runFuel kayo_premise_defined_step __k) <;> rfl

theorem premise_defined_dispatch (__k : Nat) (fs : (List String)) (p : KorePattern) :
    runFuel kayo_premise_defined_step __k (.call_premise_defined fs p) = tagOutcome kayo_premise_definedOut.ret_premise_defined (__kayo_fn_premise_defined_fuel __k fs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [premise_defined_raw_succ, premise_defined_succ]

theorem premise_defined_return_tag (__k : Nat) (fs : (List String)) (p : KorePattern) (__out : kayo_premise_definedOut)
    (__h : runFuel kayo_premise_defined_step __k (.call_premise_defined fs p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_premise_defined __v ∧ __kayo_fn_premise_defined_fuel __k fs p = .ok __v := by
  rw [premise_defined_dispatch] at __h
  cases __r : __kayo_fn_premise_defined_fuel __k fs p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem premise_defined_request_eval {ε : Type} (__k : Nat) (fs : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_premise_defined (ε := ε) fs p) (runFuel kayo_premise_defined_step __k) =
      match __kayo_fn_premise_defined_fuel __k fs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_premise_defined KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, premise_defined_dispatch]
  cases __kayo_fn_premise_defined_fuel __k fs p <;> rfl

theorem premise_defined_request_run (__k : Nat) (fs : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_premise_defined (ε := Empty) fs p) (runFuel kayo_premise_defined_step __k) = __kayo_fn_premise_defined_fuel __k fs p := by
  unfold KayoProg.run
  rw [premise_defined_request_eval]
  cases __kayo_fn_premise_defined_fuel __k fs p <;> rfl


end KayoSpec
