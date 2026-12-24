module
public import Spec.Families

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem profile_meet_zero (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_profile_meet_fuel 0 edges xs ys = .timeout := rfl

theorem profile_meet_raw_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_profile_meet_step (__k + 1) (.call_profile_meet edges xs ys) =
      tagOutcome kayo_profile_meetOut.ret_profile_meet (KayoProg.run (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k) kayo_profile_meetOut.ret_profile_meet

theorem profile_meet_succ (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_profile_meet_fuel (__k + 1) edges xs ys = KayoProg.run (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k) := by
  unfold __kayo_fn_profile_meet_fuel
  rw [profile_meet_raw_succ]
  cases KayoProg.run (__kayo_body_profile_meet edges xs ys) (runFuel kayo_profile_meet_step __k) <;> rfl

theorem profile_meet_dispatch (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_profile_meet_step __k (.call_profile_meet edges xs ys) = tagOutcome kayo_profile_meetOut.ret_profile_meet (__kayo_fn_profile_meet_fuel __k edges xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [profile_meet_raw_succ, profile_meet_succ]

theorem profile_meet_return_tag (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) (__out : kayo_profile_meetOut)
    (__h : runFuel kayo_profile_meet_step __k (.call_profile_meet edges xs ys) = .ok __out) :
    ∃ __v : Meet, __out = .ret_profile_meet __v ∧ __kayo_fn_profile_meet_fuel __k edges xs ys = .ok __v := by
  rw [profile_meet_dispatch] at __h
  cases __r : __kayo_fn_profile_meet_fuel __k edges xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem profile_meet_request_eval {ε : Type} (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.eval (__kayo_req_profile_meet (ε := ε) edges xs ys) (runFuel kayo_profile_meet_step __k) =
      match __kayo_fn_profile_meet_fuel __k edges xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_profile_meet KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, profile_meet_dispatch]
  cases __kayo_fn_profile_meet_fuel __k edges xs ys <;> rfl

theorem profile_meet_request_run (__k : Nat) (edges : (List (KoreSort × KoreSort))) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.run (__kayo_req_profile_meet (ε := Empty) edges xs ys) (runFuel kayo_profile_meet_step __k) = __kayo_fn_profile_meet_fuel __k edges xs ys := by
  unfold KayoProg.run
  rw [profile_meet_request_eval]
  cases __kayo_fn_profile_meet_fuel __k edges xs ys <;> rfl


theorem disjuncts_zero (p : KorePattern) :
    __kayo_fn_disjuncts_fuel 0 p = .timeout := rfl

theorem disjuncts_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_disjuncts_step (__k + 1) (.call_disjuncts p) =
      tagOutcome kayo_disjunctsOut.ret_disjuncts (KayoProg.run (__kayo_body_disjuncts p) (runFuel kayo_disjuncts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_disjuncts p) (runFuel kayo_disjuncts_step __k) kayo_disjunctsOut.ret_disjuncts

theorem disjuncts_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_disjuncts_fuel (__k + 1) p = KayoProg.run (__kayo_body_disjuncts p) (runFuel kayo_disjuncts_step __k) := by
  unfold __kayo_fn_disjuncts_fuel
  rw [disjuncts_raw_succ]
  cases KayoProg.run (__kayo_body_disjuncts p) (runFuel kayo_disjuncts_step __k) <;> rfl

theorem disjuncts_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_disjuncts_step __k (.call_disjuncts p) = tagOutcome kayo_disjunctsOut.ret_disjuncts (__kayo_fn_disjuncts_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [disjuncts_raw_succ, disjuncts_succ]

theorem disjuncts_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_disjunctsOut)
    (__h : runFuel kayo_disjuncts_step __k (.call_disjuncts p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_disjuncts __v ∧ __kayo_fn_disjuncts_fuel __k p = .ok __v := by
  rw [disjuncts_dispatch] at __h
  cases __r : __kayo_fn_disjuncts_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem disjuncts_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_disjuncts (ε := ε) p) (runFuel kayo_disjuncts_step __k) =
      match __kayo_fn_disjuncts_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_disjuncts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, disjuncts_dispatch]
  cases __kayo_fn_disjuncts_fuel __k p <;> rfl

theorem disjuncts_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_disjuncts (ε := Empty) p) (runFuel kayo_disjuncts_step __k) = __kayo_fn_disjuncts_fuel __k p := by
  unfold KayoProg.run
  rw [disjuncts_request_eval]
  cases __kayo_fn_disjuncts_fuel __k p <;> rfl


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
