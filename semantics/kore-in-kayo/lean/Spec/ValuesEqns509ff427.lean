module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem sorts_cmp_zero (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_sorts_cmp_fuel 0 xs ys = .timeout := rfl

theorem sorts_cmp_raw_succ (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_sorts_cmp_step (__k + 1) (.call_sorts_cmp xs ys) =
      tagOutcome kayo_sorts_cmpOut.ret_sorts_cmp (KayoProg.run (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sorts_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sorts_cmp_step __k) kayo_sorts_cmpOut.ret_sorts_cmp

theorem sorts_cmp_succ (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_sorts_cmp_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sorts_cmp_step __k) := by
  unfold __kayo_fn_sorts_cmp_fuel
  rw [sorts_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sorts_cmp_step __k) <;> rfl

theorem sorts_cmp_dispatch (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_sorts_cmp_step __k (.call_sorts_cmp xs ys) = tagOutcome kayo_sorts_cmpOut.ret_sorts_cmp (__kayo_fn_sorts_cmp_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sorts_cmp_raw_succ, sorts_cmp_succ]

theorem sorts_cmp_return_tag (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) (__out : kayo_sorts_cmpOut)
    (__h : runFuel kayo_sorts_cmp_step __k (.call_sorts_cmp xs ys) = .ok __out) :
    ∃ __v : Int, __out = .ret_sorts_cmp __v ∧ __kayo_fn_sorts_cmp_fuel __k xs ys = .ok __v := by
  rw [sorts_cmp_dispatch] at __h
  cases __r : __kayo_fn_sorts_cmp_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sorts_cmp_request_eval {ε : Type} (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.eval (__kayo_req_sorts_cmp (ε := ε) xs ys) (runFuel kayo_sorts_cmp_step __k) =
      match __kayo_fn_sorts_cmp_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sorts_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sorts_cmp_dispatch]
  cases __kayo_fn_sorts_cmp_fuel __k xs ys <;> rfl

theorem sorts_cmp_request_run (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.run (__kayo_req_sorts_cmp (ε := Empty) xs ys) (runFuel kayo_sorts_cmp_step __k) = __kayo_fn_sorts_cmp_fuel __k xs ys := by
  unfold KayoProg.run
  rw [sorts_cmp_request_eval]
  cases __kayo_fn_sorts_cmp_fuel __k xs ys <;> rfl


theorem sort_cmp_zero (a : KoreSort) (b : KoreSort) :
    __kayo_fn_sort_cmp_fuel 0 a b = .timeout := rfl

theorem sort_cmp_raw_succ (__k : Nat) (a : KoreSort) (b : KoreSort) :
    runFuel kayo_sorts_cmp_step (__k + 1) (.call_sort_cmp a b) =
      tagOutcome kayo_sorts_cmpOut.ret_sort_cmp (KayoProg.run (__kayo_body_sort_cmp a b) (runFuel kayo_sorts_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sort_cmp a b) (runFuel kayo_sorts_cmp_step __k) kayo_sorts_cmpOut.ret_sort_cmp

theorem sort_cmp_succ (__k : Nat) (a : KoreSort) (b : KoreSort) :
    __kayo_fn_sort_cmp_fuel (__k + 1) a b = KayoProg.run (__kayo_body_sort_cmp a b) (runFuel kayo_sorts_cmp_step __k) := by
  unfold __kayo_fn_sort_cmp_fuel
  rw [sort_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_sort_cmp a b) (runFuel kayo_sorts_cmp_step __k) <;> rfl

theorem sort_cmp_dispatch (__k : Nat) (a : KoreSort) (b : KoreSort) :
    runFuel kayo_sorts_cmp_step __k (.call_sort_cmp a b) = tagOutcome kayo_sorts_cmpOut.ret_sort_cmp (__kayo_fn_sort_cmp_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sort_cmp_raw_succ, sort_cmp_succ]

theorem sort_cmp_return_tag (__k : Nat) (a : KoreSort) (b : KoreSort) (__out : kayo_sorts_cmpOut)
    (__h : runFuel kayo_sorts_cmp_step __k (.call_sort_cmp a b) = .ok __out) :
    ∃ __v : Int, __out = .ret_sort_cmp __v ∧ __kayo_fn_sort_cmp_fuel __k a b = .ok __v := by
  rw [sort_cmp_dispatch] at __h
  cases __r : __kayo_fn_sort_cmp_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sort_cmp_request_eval {ε : Type} (__k : Nat) (a : KoreSort) (b : KoreSort) :
    KayoProg.eval (__kayo_req_sort_cmp (ε := ε) a b) (runFuel kayo_sorts_cmp_step __k) =
      match __kayo_fn_sort_cmp_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sort_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sort_cmp_dispatch]
  cases __kayo_fn_sort_cmp_fuel __k a b <;> rfl

theorem sort_cmp_request_run (__k : Nat) (a : KoreSort) (b : KoreSort) :
    KayoProg.run (__kayo_req_sort_cmp (ε := Empty) a b) (runFuel kayo_sorts_cmp_step __k) = __kayo_fn_sort_cmp_fuel __k a b := by
  unfold KayoProg.run
  rw [sort_cmp_request_eval]
  cases __kayo_fn_sort_cmp_fuel __k a b <;> rfl


theorem kids_cmp_zero (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_kids_cmp_fuel 0 xs ys = .timeout := rfl

theorem kids_cmp_raw_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_kids_cmp_step (__k + 1) (.call_kids_cmp xs ys) =
      tagOutcome kayo_kids_cmpOut.ret_kids_cmp (KayoProg.run (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k) kayo_kids_cmpOut.ret_kids_cmp

theorem kids_cmp_succ (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    __kayo_fn_kids_cmp_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k) := by
  unfold __kayo_fn_kids_cmp_fuel
  rw [kids_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_kids_cmp xs ys) (runFuel kayo_kids_cmp_step __k) <;> rfl

theorem kids_cmp_dispatch (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    runFuel kayo_kids_cmp_step __k (.call_kids_cmp xs ys) = tagOutcome kayo_kids_cmpOut.ret_kids_cmp (__kayo_fn_kids_cmp_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [kids_cmp_raw_succ, kids_cmp_succ]

theorem kids_cmp_return_tag (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) (__out : kayo_kids_cmpOut)
    (__h : runFuel kayo_kids_cmp_step __k (.call_kids_cmp xs ys) = .ok __out) :
    ∃ __v : Int, __out = .ret_kids_cmp __v ∧ __kayo_fn_kids_cmp_fuel __k xs ys = .ok __v := by
  rw [kids_cmp_dispatch] at __h
  cases __r : __kayo_fn_kids_cmp_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem kids_cmp_request_eval {ε : Type} (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.eval (__kayo_req_kids_cmp (ε := ε) xs ys) (runFuel kayo_kids_cmp_step __k) =
      match __kayo_fn_kids_cmp_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_kids_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, kids_cmp_dispatch]
  cases __kayo_fn_kids_cmp_fuel __k xs ys <;> rfl

theorem kids_cmp_request_run (__k : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    KayoProg.run (__kayo_req_kids_cmp (ε := Empty) xs ys) (runFuel kayo_kids_cmp_step __k) = __kayo_fn_kids_cmp_fuel __k xs ys := by
  unfold KayoProg.run
  rw [kids_cmp_request_eval]
  cases __kayo_fn_kids_cmp_fuel __k xs ys <;> rfl


theorem pat_cmp_zero (a : KorePattern) (b : KorePattern) :
    __kayo_fn_pat_cmp_fuel 0 a b = .timeout := rfl

theorem pat_cmp_raw_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_kids_cmp_step (__k + 1) (.call_pat_cmp a b) =
      tagOutcome kayo_kids_cmpOut.ret_pat_cmp (KayoProg.run (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k) kayo_kids_cmpOut.ret_pat_cmp

theorem pat_cmp_succ (__k : Nat) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_pat_cmp_fuel (__k + 1) a b = KayoProg.run (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k) := by
  unfold __kayo_fn_pat_cmp_fuel
  rw [pat_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_pat_cmp a b) (runFuel kayo_kids_cmp_step __k) <;> rfl

theorem pat_cmp_dispatch (__k : Nat) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_kids_cmp_step __k (.call_pat_cmp a b) = tagOutcome kayo_kids_cmpOut.ret_pat_cmp (__kayo_fn_pat_cmp_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_cmp_raw_succ, pat_cmp_succ]

theorem pat_cmp_return_tag (__k : Nat) (a : KorePattern) (b : KorePattern) (__out : kayo_kids_cmpOut)
    (__h : runFuel kayo_kids_cmp_step __k (.call_pat_cmp a b) = .ok __out) :
    ∃ __v : Int, __out = .ret_pat_cmp __v ∧ __kayo_fn_pat_cmp_fuel __k a b = .ok __v := by
  rw [pat_cmp_dispatch] at __h
  cases __r : __kayo_fn_pat_cmp_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_cmp_request_eval {ε : Type} (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_pat_cmp (ε := ε) a b) (runFuel kayo_kids_cmp_step __k) =
      match __kayo_fn_pat_cmp_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_cmp_dispatch]
  cases __kayo_fn_pat_cmp_fuel __k a b <;> rfl

theorem pat_cmp_request_run (__k : Nat) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_pat_cmp (ε := Empty) a b) (runFuel kayo_kids_cmp_step __k) = __kayo_fn_pat_cmp_fuel __k a b := by
  unfold KayoProg.run
  rw [pat_cmp_request_eval]
  cases __kayo_fn_pat_cmp_fuel __k a b <;> rfl


end KayoSpec
