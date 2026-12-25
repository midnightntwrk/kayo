module
public import Spec.Families

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem defined_side_zero (vs : (List KorePattern)) (one : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_defined_side_fuel 0 vs one p = .timeout := rfl

theorem defined_side_raw_succ (__k : Nat) (vs : (List KorePattern)) (one : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_defined_side_step (__k + 1) (.call_defined_side vs one p) =
      tagOutcome kayo_defined_sideOut.ret_defined_side (KayoProg.run (__kayo_body_defined_side vs one p) (runFuel kayo_defined_side_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_defined_side vs one p) (runFuel kayo_defined_side_step __k) kayo_defined_sideOut.ret_defined_side

theorem defined_side_succ (__k : Nat) (vs : (List KorePattern)) (one : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_defined_side_fuel (__k + 1) vs one p = KayoProg.run (__kayo_body_defined_side vs one p) (runFuel kayo_defined_side_step __k) := by
  unfold __kayo_fn_defined_side_fuel
  rw [defined_side_raw_succ]
  cases KayoProg.run (__kayo_body_defined_side vs one p) (runFuel kayo_defined_side_step __k) <;> rfl

theorem defined_side_dispatch (__k : Nat) (vs : (List KorePattern)) (one : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_defined_side_step __k (.call_defined_side vs one p) = tagOutcome kayo_defined_sideOut.ret_defined_side (__kayo_fn_defined_side_fuel __k vs one p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [defined_side_raw_succ, defined_side_succ]

theorem defined_side_return_tag (__k : Nat) (vs : (List KorePattern)) (one : (KayoSet String)) (p : KorePattern) (__out : kayo_defined_sideOut)
    (__h : runFuel kayo_defined_side_step __k (.call_defined_side vs one p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_defined_side __v ∧ __kayo_fn_defined_side_fuel __k vs one p = .ok __v := by
  rw [defined_side_dispatch] at __h
  cases __r : __kayo_fn_defined_side_fuel __k vs one p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem defined_side_request_eval {ε : Type} (__k : Nat) (vs : (List KorePattern)) (one : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_defined_side (ε := ε) vs one p) (runFuel kayo_defined_side_step __k) =
      match __kayo_fn_defined_side_fuel __k vs one p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_defined_side KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, defined_side_dispatch]
  cases __kayo_fn_defined_side_fuel __k vs one p <;> rfl

theorem defined_side_request_run (__k : Nat) (vs : (List KorePattern)) (one : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_defined_side (ε := Empty) vs one p) (runFuel kayo_defined_side_step __k) = __kayo_fn_defined_side_fuel __k vs one p := by
  unfold KayoProg.run
  rw [defined_side_request_eval]
  cases __kayo_fn_defined_side_fuel __k vs one p <;> rfl


theorem commute_up_zero (axioms : (List (String × String))) (syms : (KayoMap String SymInfo)) (own : (KayoSet String)) (f : String) (seen : (List String)) :
    __kayo_fn_commute_up_fuel 0 axioms syms own f seen = .timeout := rfl

theorem commute_up_raw_succ (__k : Nat) (axioms : (List (String × String))) (syms : (KayoMap String SymInfo)) (own : (KayoSet String)) (f : String) (seen : (List String)) :
    runFuel kayo_commute_up_step (__k + 1) (.call_commute_up axioms syms own f seen) =
      tagOutcome kayo_commute_upOut.ret_commute_up (KayoProg.run (__kayo_body_commute_up axioms syms own f seen) (runFuel kayo_commute_up_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_commute_up axioms syms own f seen) (runFuel kayo_commute_up_step __k) kayo_commute_upOut.ret_commute_up

theorem commute_up_succ (__k : Nat) (axioms : (List (String × String))) (syms : (KayoMap String SymInfo)) (own : (KayoSet String)) (f : String) (seen : (List String)) :
    __kayo_fn_commute_up_fuel (__k + 1) axioms syms own f seen = KayoProg.run (__kayo_body_commute_up axioms syms own f seen) (runFuel kayo_commute_up_step __k) := by
  unfold __kayo_fn_commute_up_fuel
  rw [commute_up_raw_succ]
  cases KayoProg.run (__kayo_body_commute_up axioms syms own f seen) (runFuel kayo_commute_up_step __k) <;> rfl

theorem commute_up_dispatch (__k : Nat) (axioms : (List (String × String))) (syms : (KayoMap String SymInfo)) (own : (KayoSet String)) (f : String) (seen : (List String)) :
    runFuel kayo_commute_up_step __k (.call_commute_up axioms syms own f seen) = tagOutcome kayo_commute_upOut.ret_commute_up (__kayo_fn_commute_up_fuel __k axioms syms own f seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [commute_up_raw_succ, commute_up_succ]

theorem commute_up_return_tag (__k : Nat) (axioms : (List (String × String))) (syms : (KayoMap String SymInfo)) (own : (KayoSet String)) (f : String) (seen : (List String)) (__out : kayo_commute_upOut)
    (__h : runFuel kayo_commute_up_step __k (.call_commute_up axioms syms own f seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_commute_up __v ∧ __kayo_fn_commute_up_fuel __k axioms syms own f seen = .ok __v := by
  rw [commute_up_dispatch] at __h
  cases __r : __kayo_fn_commute_up_fuel __k axioms syms own f seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem commute_up_request_eval {ε : Type} (__k : Nat) (axioms : (List (String × String))) (syms : (KayoMap String SymInfo)) (own : (KayoSet String)) (f : String) (seen : (List String)) :
    KayoProg.eval (__kayo_req_commute_up (ε := ε) axioms syms own f seen) (runFuel kayo_commute_up_step __k) =
      match __kayo_fn_commute_up_fuel __k axioms syms own f seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_commute_up KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, commute_up_dispatch]
  cases __kayo_fn_commute_up_fuel __k axioms syms own f seen <;> rfl

theorem commute_up_request_run (__k : Nat) (axioms : (List (String × String))) (syms : (KayoMap String SymInfo)) (own : (KayoSet String)) (f : String) (seen : (List String)) :
    KayoProg.run (__kayo_req_commute_up (ε := Empty) axioms syms own f seen) (runFuel kayo_commute_up_step __k) = __kayo_fn_commute_up_fuel __k axioms syms own f seen := by
  unfold KayoProg.run
  rw [commute_up_request_eval]
  cases __kayo_fn_commute_up_fuel __k axioms syms own f seen <;> rfl


theorem family_of_zero (pairs : (List (String × String))) (todo : (List String)) (seen : (List String)) :
    __kayo_fn_family_of_fuel 0 pairs todo seen = .timeout := rfl

theorem family_of_raw_succ (__k : Nat) (pairs : (List (String × String))) (todo : (List String)) (seen : (List String)) :
    runFuel kayo_family_of_step (__k + 1) (.call_family_of pairs todo seen) =
      tagOutcome kayo_family_ofOut.ret_family_of (KayoProg.run (__kayo_body_family_of pairs todo seen) (runFuel kayo_family_of_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_family_of pairs todo seen) (runFuel kayo_family_of_step __k) kayo_family_ofOut.ret_family_of

theorem family_of_succ (__k : Nat) (pairs : (List (String × String))) (todo : (List String)) (seen : (List String)) :
    __kayo_fn_family_of_fuel (__k + 1) pairs todo seen = KayoProg.run (__kayo_body_family_of pairs todo seen) (runFuel kayo_family_of_step __k) := by
  unfold __kayo_fn_family_of_fuel
  rw [family_of_raw_succ]
  cases KayoProg.run (__kayo_body_family_of pairs todo seen) (runFuel kayo_family_of_step __k) <;> rfl

theorem family_of_dispatch (__k : Nat) (pairs : (List (String × String))) (todo : (List String)) (seen : (List String)) :
    runFuel kayo_family_of_step __k (.call_family_of pairs todo seen) = tagOutcome kayo_family_ofOut.ret_family_of (__kayo_fn_family_of_fuel __k pairs todo seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [family_of_raw_succ, family_of_succ]

theorem family_of_return_tag (__k : Nat) (pairs : (List (String × String))) (todo : (List String)) (seen : (List String)) (__out : kayo_family_ofOut)
    (__h : runFuel kayo_family_of_step __k (.call_family_of pairs todo seen) = .ok __out) :
    ∃ __v : (List String), __out = .ret_family_of __v ∧ __kayo_fn_family_of_fuel __k pairs todo seen = .ok __v := by
  rw [family_of_dispatch] at __h
  cases __r : __kayo_fn_family_of_fuel __k pairs todo seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem family_of_request_eval {ε : Type} (__k : Nat) (pairs : (List (String × String))) (todo : (List String)) (seen : (List String)) :
    KayoProg.eval (__kayo_req_family_of (ε := ε) pairs todo seen) (runFuel kayo_family_of_step __k) =
      match __kayo_fn_family_of_fuel __k pairs todo seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_family_of KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, family_of_dispatch]
  cases __kayo_fn_family_of_fuel __k pairs todo seen <;> rfl

theorem family_of_request_run (__k : Nat) (pairs : (List (String × String))) (todo : (List String)) (seen : (List String)) :
    KayoProg.run (__kayo_req_family_of (ε := Empty) pairs todo seen) (runFuel kayo_family_of_step __k) = __kayo_fn_family_of_fuel __k pairs todo seen := by
  unfold KayoProg.run
  rw [family_of_request_eval]
  cases __kayo_fn_family_of_fuel __k pairs todo seen <;> rfl


end KayoSpec
