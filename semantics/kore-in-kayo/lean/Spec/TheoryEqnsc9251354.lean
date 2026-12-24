module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem with_names_zero (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) :
    __kayo_fn_with_names_fuel 0 ints names p = .timeout := rfl

theorem with_names_raw_succ (__k : Nat) (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) :
    runFuel kayo_with_names_step (__k + 1) (.call_with_names ints names p) =
      tagOutcome kayo_with_namesOut.ret_with_names (KayoProg.run (__kayo_body_with_names ints names p) (runFuel kayo_with_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_with_names ints names p) (runFuel kayo_with_names_step __k) kayo_with_namesOut.ret_with_names

theorem with_names_succ (__k : Nat) (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) :
    __kayo_fn_with_names_fuel (__k + 1) ints names p = KayoProg.run (__kayo_body_with_names ints names p) (runFuel kayo_with_names_step __k) := by
  unfold __kayo_fn_with_names_fuel
  rw [with_names_raw_succ]
  cases KayoProg.run (__kayo_body_with_names ints names p) (runFuel kayo_with_names_step __k) <;> rfl

theorem with_names_dispatch (__k : Nat) (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) :
    runFuel kayo_with_names_step __k (.call_with_names ints names p) = tagOutcome kayo_with_namesOut.ret_with_names (__kayo_fn_with_names_fuel __k ints names p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [with_names_raw_succ, with_names_succ]

theorem with_names_return_tag (__k : Nat) (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) (__out : kayo_with_namesOut)
    (__h : runFuel kayo_with_names_step __k (.call_with_names ints names p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_with_names __v ∧ __kayo_fn_with_names_fuel __k ints names p = .ok __v := by
  rw [with_names_dispatch] at __h
  cases __r : __kayo_fn_with_names_fuel __k ints names p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem with_names_request_eval {ε : Type} (__k : Nat) (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) :
    KayoProg.eval (__kayo_req_with_names (ε := ε) ints names p) (runFuel kayo_with_names_step __k) =
      match __kayo_fn_with_names_fuel __k ints names p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_with_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, with_names_dispatch]
  cases __kayo_fn_with_names_fuel __k ints names p <;> rfl

theorem with_names_request_run (__k : Nat) (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) :
    KayoProg.run (__kayo_req_with_names (ε := Empty) ints names p) (runFuel kayo_with_names_step __k) = __kayo_fn_with_names_fuel __k ints names p := by
  unfold KayoProg.run
  rw [with_names_request_eval]
  cases __kayo_fn_with_names_fuel __k ints names p <;> rfl


theorem subst_sort_pat_zero (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_subst_sort_pat_fuel 0 ps xs p = .timeout := rfl

theorem subst_sort_pat_raw_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_subst_sort_pat_step (__k + 1) (.call_subst_sort_pat ps xs p) =
      tagOutcome kayo_subst_sort_patOut.ret_subst_sort_pat (KayoProg.run (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k) kayo_subst_sort_patOut.ret_subst_sort_pat

theorem subst_sort_pat_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_subst_sort_pat_fuel (__k + 1) ps xs p = KayoProg.run (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k) := by
  unfold __kayo_fn_subst_sort_pat_fuel
  rw [subst_sort_pat_raw_succ]
  cases KayoProg.run (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k) <;> rfl

theorem subst_sort_pat_dispatch (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_subst_sort_pat_step __k (.call_subst_sort_pat ps xs p) = tagOutcome kayo_subst_sort_patOut.ret_subst_sort_pat (__kayo_fn_subst_sort_pat_fuel __k ps xs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [subst_sort_pat_raw_succ, subst_sort_pat_succ]

theorem subst_sort_pat_return_tag (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) (__out : kayo_subst_sort_patOut)
    (__h : runFuel kayo_subst_sort_pat_step __k (.call_subst_sort_pat ps xs p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_subst_sort_pat __v ∧ __kayo_fn_subst_sort_pat_fuel __k ps xs p = .ok __v := by
  rw [subst_sort_pat_dispatch] at __h
  cases __r : __kayo_fn_subst_sort_pat_fuel __k ps xs p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem subst_sort_pat_request_eval {ε : Type} (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_subst_sort_pat (ε := ε) ps xs p) (runFuel kayo_subst_sort_pat_step __k) =
      match __kayo_fn_subst_sort_pat_fuel __k ps xs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_subst_sort_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, subst_sort_pat_dispatch]
  cases __kayo_fn_subst_sort_pat_fuel __k ps xs p <;> rfl

theorem subst_sort_pat_request_run (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    KayoProg.run (__kayo_req_subst_sort_pat (ε := Empty) ps xs p) (runFuel kayo_subst_sort_pat_step __k) = __kayo_fn_subst_sort_pat_fuel __k ps xs p := by
  unfold KayoProg.run
  rw [subst_sort_pat_request_eval]
  cases __kayo_fn_subst_sort_pat_fuel __k ps xs p <;> rfl


theorem same_spellings_zero (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_same_spellings_fuel 0 xs ys = .timeout := rfl

theorem same_spellings_raw_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_same_spellings_step (__k + 1) (.call_same_spellings xs ys) =
      tagOutcome kayo_same_spellingsOut.ret_same_spellings (KayoProg.run (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spellings_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spellings_step __k) kayo_same_spellingsOut.ret_same_spellings

theorem same_spellings_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_same_spellings_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spellings_step __k) := by
  unfold __kayo_fn_same_spellings_fuel
  rw [same_spellings_raw_succ]
  cases KayoProg.run (__kayo_body_same_spellings xs ys) (runFuel kayo_same_spellings_step __k) <;> rfl

theorem same_spellings_dispatch (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_same_spellings_step __k (.call_same_spellings xs ys) = tagOutcome kayo_same_spellingsOut.ret_same_spellings (__kayo_fn_same_spellings_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [same_spellings_raw_succ, same_spellings_succ]

theorem same_spellings_return_tag (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_same_spellingsOut)
    (__h : runFuel kayo_same_spellings_step __k (.call_same_spellings xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_same_spellings __v ∧ __kayo_fn_same_spellings_fuel __k xs ys = .ok __v := by
  rw [same_spellings_dispatch] at __h
  cases __r : __kayo_fn_same_spellings_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem same_spellings_request_eval {ε : Type} (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_same_spellings (ε := ε) xs ys) (runFuel kayo_same_spellings_step __k) =
      match __kayo_fn_same_spellings_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_same_spellings KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, same_spellings_dispatch]
  cases __kayo_fn_same_spellings_fuel __k xs ys <;> rfl

theorem same_spellings_request_run (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_same_spellings (ε := Empty) xs ys) (runFuel kayo_same_spellings_step __k) = __kayo_fn_same_spellings_fuel __k xs ys := by
  unfold KayoProg.run
  rw [same_spellings_request_eval]
  cases __kayo_fn_same_spellings_fuel __k xs ys <;> rfl


theorem same_spelling_zero (a : KorePattern) (b : KorePattern) :
    __kayo_fn_same_spelling_fuel 0 a b = .timeout := rfl

theorem same_spelling_raw_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_same_spellings_step (__k + 1) (.call_same_spelling a b) =
      tagOutcome kayo_same_spellingsOut.ret_same_spelling (KayoProg.run (__kayo_body_same_spelling a b) (runFuel kayo_same_spellings_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_same_spelling a b) (runFuel kayo_same_spellings_step __k) kayo_same_spellingsOut.ret_same_spelling

theorem same_spelling_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_same_spelling_fuel (__k + 1) a b = KayoProg.run (__kayo_body_same_spelling a b) (runFuel kayo_same_spellings_step __k) := by
  unfold __kayo_fn_same_spelling_fuel
  rw [same_spelling_raw_succ]
  cases KayoProg.run (__kayo_body_same_spelling a b) (runFuel kayo_same_spellings_step __k) <;> rfl

theorem same_spelling_dispatch (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_same_spellings_step __k (.call_same_spelling a b) = tagOutcome kayo_same_spellingsOut.ret_same_spelling (__kayo_fn_same_spelling_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [same_spelling_raw_succ, same_spelling_succ]

theorem same_spelling_return_tag (__k : Nat) (a : KorePattern) (b : KorePattern) (__out : kayo_same_spellingsOut)
    (__h : runFuel kayo_same_spellings_step __k (.call_same_spelling a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_same_spelling __v ∧ __kayo_fn_same_spelling_fuel __k a b = .ok __v := by
  rw [same_spelling_dispatch] at __h
  cases __r : __kayo_fn_same_spelling_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem same_spelling_request_eval {ε : Type} (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_same_spelling (ε := ε) a b) (runFuel kayo_same_spellings_step __k) =
      match __kayo_fn_same_spelling_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_same_spelling KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, same_spelling_dispatch]
  cases __kayo_fn_same_spelling_fuel __k a b <;> rfl

theorem same_spelling_request_run (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_same_spelling (ε := Empty) a b) (runFuel kayo_same_spellings_step __k) = __kayo_fn_same_spelling_fuel __k a b := by
  unfold KayoProg.run
  rw [same_spelling_request_eval]
  cases __kayo_fn_same_spelling_fuel __k a b <;> rfl


end KayoSpec
