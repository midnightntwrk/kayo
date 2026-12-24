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


theorem distinct_elems_zero (ps : (List KorePattern)) (seen : (List KorePattern)) :
    __kayo_fn_distinct_elems_fuel 0 ps seen = .timeout := rfl

theorem distinct_elems_raw_succ (__k : Nat) (ps : (List KorePattern)) (seen : (List KorePattern)) :
    runFuel kayo_distinct_elems_step (__k + 1) (.call_distinct_elems ps seen) =
      tagOutcome kayo_distinct_elemsOut.ret_distinct_elems (KayoProg.run (__kayo_body_distinct_elems ps seen) (runFuel kayo_distinct_elems_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_distinct_elems ps seen) (runFuel kayo_distinct_elems_step __k) kayo_distinct_elemsOut.ret_distinct_elems

theorem distinct_elems_succ (__k : Nat) (ps : (List KorePattern)) (seen : (List KorePattern)) :
    __kayo_fn_distinct_elems_fuel (__k + 1) ps seen = KayoProg.run (__kayo_body_distinct_elems ps seen) (runFuel kayo_distinct_elems_step __k) := by
  unfold __kayo_fn_distinct_elems_fuel
  rw [distinct_elems_raw_succ]
  cases KayoProg.run (__kayo_body_distinct_elems ps seen) (runFuel kayo_distinct_elems_step __k) <;> rfl

theorem distinct_elems_dispatch (__k : Nat) (ps : (List KorePattern)) (seen : (List KorePattern)) :
    runFuel kayo_distinct_elems_step __k (.call_distinct_elems ps seen) = tagOutcome kayo_distinct_elemsOut.ret_distinct_elems (__kayo_fn_distinct_elems_fuel __k ps seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [distinct_elems_raw_succ, distinct_elems_succ]

theorem distinct_elems_return_tag (__k : Nat) (ps : (List KorePattern)) (seen : (List KorePattern)) (__out : kayo_distinct_elemsOut)
    (__h : runFuel kayo_distinct_elems_step __k (.call_distinct_elems ps seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_distinct_elems __v ∧ __kayo_fn_distinct_elems_fuel __k ps seen = .ok __v := by
  rw [distinct_elems_dispatch] at __h
  cases __r : __kayo_fn_distinct_elems_fuel __k ps seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem distinct_elems_request_eval {ε : Type} (__k : Nat) (ps : (List KorePattern)) (seen : (List KorePattern)) :
    KayoProg.eval (__kayo_req_distinct_elems (ε := ε) ps seen) (runFuel kayo_distinct_elems_step __k) =
      match __kayo_fn_distinct_elems_fuel __k ps seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_distinct_elems KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, distinct_elems_dispatch]
  cases __kayo_fn_distinct_elems_fuel __k ps seen <;> rfl

theorem distinct_elems_request_run (__k : Nat) (ps : (List KorePattern)) (seen : (List KorePattern)) :
    KayoProg.run (__kayo_req_distinct_elems (ε := Empty) ps seen) (runFuel kayo_distinct_elems_step __k) = __kayo_fn_distinct_elems_fuel __k ps seen := by
  unfold KayoProg.run
  rw [distinct_elems_request_eval]
  cases __kayo_fn_distinct_elems_fuel __k ps seen <;> rfl


theorem binder_body_zero (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    __kayo_fn_binder_body_fuel 0 env n t x = .timeout := rfl

theorem binder_body_raw_succ (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    runFuel kayo_binder_body_step (__k + 1) (.call_binder_body env n t x) =
      tagOutcome kayo_binder_bodyOut.ret_binder_body (KayoProg.run (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k) kayo_binder_bodyOut.ret_binder_body

theorem binder_body_succ (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    __kayo_fn_binder_body_fuel (__k + 1) env n t x = KayoProg.run (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k) := by
  unfold __kayo_fn_binder_body_fuel
  rw [binder_body_raw_succ]
  cases KayoProg.run (__kayo_body_binder_body env n t x) (runFuel kayo_binder_body_step __k) <;> rfl

theorem binder_body_dispatch (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    runFuel kayo_binder_body_step __k (.call_binder_body env n t x) = tagOutcome kayo_binder_bodyOut.ret_binder_body (__kayo_fn_binder_body_fuel __k env n t x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [binder_body_raw_succ, binder_body_succ]

theorem binder_body_return_tag (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) (__out : kayo_binder_bodyOut)
    (__h : runFuel kayo_binder_body_step __k (.call_binder_body env n t x) = .ok __out) :
    ∃ __v : (String × KorePattern), __out = .ret_binder_body __v ∧ __kayo_fn_binder_body_fuel __k env n t x = .ok __v := by
  rw [binder_body_dispatch] at __h
  cases __r : __kayo_fn_binder_body_fuel __k env n t x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem binder_body_request_eval {ε : Type} (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    KayoProg.eval (__kayo_req_binder_body (ε := ε) env n t x) (runFuel kayo_binder_body_step __k) =
      match __kayo_fn_binder_body_fuel __k env n t x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_binder_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, binder_body_dispatch]
  cases __kayo_fn_binder_body_fuel __k env n t x <;> rfl

theorem binder_body_request_run (__k : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    KayoProg.run (__kayo_req_binder_body (ε := Empty) env n t x) (runFuel kayo_binder_body_step __k) = __kayo_fn_binder_body_fuel __k env n t x := by
  unfold KayoProg.run
  rw [binder_body_request_eval]
  cases __kayo_fn_binder_body_fuel __k env n t x <;> rfl


theorem replace_vars_zero (env : (KayoMap String KorePattern)) (p : KorePattern) :
    __kayo_fn_replace_vars_fuel 0 env p = .timeout := rfl

theorem replace_vars_raw_succ (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    runFuel kayo_binder_body_step (__k + 1) (.call_replace_vars env p) =
      tagOutcome kayo_binder_bodyOut.ret_replace_vars (KayoProg.run (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k) kayo_binder_bodyOut.ret_replace_vars

theorem replace_vars_succ (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    __kayo_fn_replace_vars_fuel (__k + 1) env p = KayoProg.run (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k) := by
  unfold __kayo_fn_replace_vars_fuel
  rw [replace_vars_raw_succ]
  cases KayoProg.run (__kayo_body_replace_vars env p) (runFuel kayo_binder_body_step __k) <;> rfl

theorem replace_vars_dispatch (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    runFuel kayo_binder_body_step __k (.call_replace_vars env p) = tagOutcome kayo_binder_bodyOut.ret_replace_vars (__kayo_fn_replace_vars_fuel __k env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replace_vars_raw_succ, replace_vars_succ]

theorem replace_vars_return_tag (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) (__out : kayo_binder_bodyOut)
    (__h : runFuel kayo_binder_body_step __k (.call_replace_vars env p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_replace_vars __v ∧ __kayo_fn_replace_vars_fuel __k env p = .ok __v := by
  rw [replace_vars_dispatch] at __h
  cases __r : __kayo_fn_replace_vars_fuel __k env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replace_vars_request_eval {ε : Type} (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_replace_vars (ε := ε) env p) (runFuel kayo_binder_body_step __k) =
      match __kayo_fn_replace_vars_fuel __k env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replace_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replace_vars_dispatch]
  cases __kayo_fn_replace_vars_fuel __k env p <;> rfl

theorem replace_vars_request_run (__k : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_replace_vars (ε := Empty) env p) (runFuel kayo_binder_body_step __k) = __kayo_fn_replace_vars_fuel __k env p := by
  unfold KayoProg.run
  rw [replace_vars_request_eval]
  cases __kayo_fn_replace_vars_fuel __k env p <;> rfl


end KayoSpec
