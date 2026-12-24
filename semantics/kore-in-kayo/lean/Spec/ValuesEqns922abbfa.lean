module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem is_value_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_is_value_fuel 0 th p = .timeout := rfl

theorem is_value_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_is_value_step (__k + 1) (.call_is_value th p) =
      tagOutcome kayo_is_valueOut.ret_is_value (KayoProg.run (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k) kayo_is_valueOut.ret_is_value

theorem is_value_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_is_value_fuel (__k + 1) th p = KayoProg.run (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k) := by
  unfold __kayo_fn_is_value_fuel
  rw [is_value_raw_succ]
  cases KayoProg.run (__kayo_body_is_value th p) (runFuel kayo_is_value_step __k) <;> rfl

theorem is_value_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_is_value_step __k (.call_is_value th p) = tagOutcome kayo_is_valueOut.ret_is_value (__kayo_fn_is_value_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [is_value_raw_succ, is_value_succ]

theorem is_value_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_is_valueOut)
    (__h : runFuel kayo_is_value_step __k (.call_is_value th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_is_value __v ∧ __kayo_fn_is_value_fuel __k th p = .ok __v := by
  rw [is_value_dispatch] at __h
  cases __r : __kayo_fn_is_value_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem is_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_is_value (ε := ε) th p) (runFuel kayo_is_value_step __k) =
      match __kayo_fn_is_value_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_is_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, is_value_dispatch]
  cases __kayo_fn_is_value_fuel __k th p <;> rfl

theorem is_value_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_is_value (ε := Empty) th p) (runFuel kayo_is_value_step __k) = __kayo_fn_is_value_fuel __k th p := by
  unfold KayoProg.run
  rw [is_value_request_eval]
  cases __kayo_fn_is_value_fuel __k th p <;> rfl


theorem sort_cmp_zero (a : KoreSort) (b : KoreSort) :
    __kayo_fn_sort_cmp_fuel 0 a b = .timeout := rfl

theorem sort_cmp_raw_succ (__k : Nat) (a : KoreSort) (b : KoreSort) :
    runFuel kayo_sort_cmp_step (__k + 1) (.call_sort_cmp a b) =
      tagOutcome kayo_sort_cmpOut.ret_sort_cmp (KayoProg.run (__kayo_body_sort_cmp a b) (runFuel kayo_sort_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sort_cmp a b) (runFuel kayo_sort_cmp_step __k) kayo_sort_cmpOut.ret_sort_cmp

theorem sort_cmp_succ (__k : Nat) (a : KoreSort) (b : KoreSort) :
    __kayo_fn_sort_cmp_fuel (__k + 1) a b = KayoProg.run (__kayo_body_sort_cmp a b) (runFuel kayo_sort_cmp_step __k) := by
  unfold __kayo_fn_sort_cmp_fuel
  rw [sort_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_sort_cmp a b) (runFuel kayo_sort_cmp_step __k) <;> rfl

theorem sort_cmp_dispatch (__k : Nat) (a : KoreSort) (b : KoreSort) :
    runFuel kayo_sort_cmp_step __k (.call_sort_cmp a b) = tagOutcome kayo_sort_cmpOut.ret_sort_cmp (__kayo_fn_sort_cmp_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sort_cmp_raw_succ, sort_cmp_succ]

theorem sort_cmp_return_tag (__k : Nat) (a : KoreSort) (b : KoreSort) (__out : kayo_sort_cmpOut)
    (__h : runFuel kayo_sort_cmp_step __k (.call_sort_cmp a b) = .ok __out) :
    ∃ __v : Int, __out = .ret_sort_cmp __v ∧ __kayo_fn_sort_cmp_fuel __k a b = .ok __v := by
  rw [sort_cmp_dispatch] at __h
  cases __r : __kayo_fn_sort_cmp_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sort_cmp_request_eval {ε : Type} (__k : Nat) (a : KoreSort) (b : KoreSort) :
    KayoProg.eval (__kayo_req_sort_cmp (ε := ε) a b) (runFuel kayo_sort_cmp_step __k) =
      match __kayo_fn_sort_cmp_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sort_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sort_cmp_dispatch]
  cases __kayo_fn_sort_cmp_fuel __k a b <;> rfl

theorem sort_cmp_request_run (__k : Nat) (a : KoreSort) (b : KoreSort) :
    KayoProg.run (__kayo_req_sort_cmp (ε := Empty) a b) (runFuel kayo_sort_cmp_step __k) = __kayo_fn_sort_cmp_fuel __k a b := by
  unfold KayoProg.run
  rw [sort_cmp_request_eval]
  cases __kayo_fn_sort_cmp_fuel __k a b <;> rfl


theorem sorts_cmp_zero (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_sorts_cmp_fuel 0 xs ys = .timeout := rfl

theorem sorts_cmp_raw_succ (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_sort_cmp_step (__k + 1) (.call_sorts_cmp xs ys) =
      tagOutcome kayo_sort_cmpOut.ret_sorts_cmp (KayoProg.run (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sort_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sort_cmp_step __k) kayo_sort_cmpOut.ret_sorts_cmp

theorem sorts_cmp_succ (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    __kayo_fn_sorts_cmp_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sort_cmp_step __k) := by
  unfold __kayo_fn_sorts_cmp_fuel
  rw [sorts_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_sorts_cmp xs ys) (runFuel kayo_sort_cmp_step __k) <;> rfl

theorem sorts_cmp_dispatch (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    runFuel kayo_sort_cmp_step __k (.call_sorts_cmp xs ys) = tagOutcome kayo_sort_cmpOut.ret_sorts_cmp (__kayo_fn_sorts_cmp_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sorts_cmp_raw_succ, sorts_cmp_succ]

theorem sorts_cmp_return_tag (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) (__out : kayo_sort_cmpOut)
    (__h : runFuel kayo_sort_cmp_step __k (.call_sorts_cmp xs ys) = .ok __out) :
    ∃ __v : Int, __out = .ret_sorts_cmp __v ∧ __kayo_fn_sorts_cmp_fuel __k xs ys = .ok __v := by
  rw [sorts_cmp_dispatch] at __h
  cases __r : __kayo_fn_sorts_cmp_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sorts_cmp_request_eval {ε : Type} (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.eval (__kayo_req_sorts_cmp (ε := ε) xs ys) (runFuel kayo_sort_cmp_step __k) =
      match __kayo_fn_sorts_cmp_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sorts_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sorts_cmp_dispatch]
  cases __kayo_fn_sorts_cmp_fuel __k xs ys <;> rfl

theorem sorts_cmp_request_run (__k : Nat) (xs : (List KoreSort)) (ys : (List KoreSort)) :
    KayoProg.run (__kayo_req_sorts_cmp (ε := Empty) xs ys) (runFuel kayo_sort_cmp_step __k) = __kayo_fn_sorts_cmp_fuel __k xs ys := by
  unfold KayoProg.run
  rw [sorts_cmp_request_eval]
  cases __kayo_fn_sorts_cmp_fuel __k xs ys <;> rfl


theorem codes_cmp_zero (a : (List Int)) (b : (List Int)) :
    __kayo_fn_codes_cmp_fuel 0 a b = .timeout := rfl

theorem codes_cmp_raw_succ (__k : Nat) (a : (List Int)) (b : (List Int)) :
    runFuel kayo_codes_cmp_step (__k + 1) (.call_codes_cmp a b) =
      tagOutcome kayo_codes_cmpOut.ret_codes_cmp (KayoProg.run (__kayo_body_codes_cmp a b) (runFuel kayo_codes_cmp_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_codes_cmp a b) (runFuel kayo_codes_cmp_step __k) kayo_codes_cmpOut.ret_codes_cmp

theorem codes_cmp_succ (__k : Nat) (a : (List Int)) (b : (List Int)) :
    __kayo_fn_codes_cmp_fuel (__k + 1) a b = KayoProg.run (__kayo_body_codes_cmp a b) (runFuel kayo_codes_cmp_step __k) := by
  unfold __kayo_fn_codes_cmp_fuel
  rw [codes_cmp_raw_succ]
  cases KayoProg.run (__kayo_body_codes_cmp a b) (runFuel kayo_codes_cmp_step __k) <;> rfl

theorem codes_cmp_dispatch (__k : Nat) (a : (List Int)) (b : (List Int)) :
    runFuel kayo_codes_cmp_step __k (.call_codes_cmp a b) = tagOutcome kayo_codes_cmpOut.ret_codes_cmp (__kayo_fn_codes_cmp_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [codes_cmp_raw_succ, codes_cmp_succ]

theorem codes_cmp_return_tag (__k : Nat) (a : (List Int)) (b : (List Int)) (__out : kayo_codes_cmpOut)
    (__h : runFuel kayo_codes_cmp_step __k (.call_codes_cmp a b) = .ok __out) :
    ∃ __v : Int, __out = .ret_codes_cmp __v ∧ __kayo_fn_codes_cmp_fuel __k a b = .ok __v := by
  rw [codes_cmp_dispatch] at __h
  cases __r : __kayo_fn_codes_cmp_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem codes_cmp_request_eval {ε : Type} (__k : Nat) (a : (List Int)) (b : (List Int)) :
    KayoProg.eval (__kayo_req_codes_cmp (ε := ε) a b) (runFuel kayo_codes_cmp_step __k) =
      match __kayo_fn_codes_cmp_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_codes_cmp KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, codes_cmp_dispatch]
  cases __kayo_fn_codes_cmp_fuel __k a b <;> rfl

theorem codes_cmp_request_run (__k : Nat) (a : (List Int)) (b : (List Int)) :
    KayoProg.run (__kayo_req_codes_cmp (ε := Empty) a b) (runFuel kayo_codes_cmp_step __k) = __kayo_fn_codes_cmp_fuel __k a b := by
  unfold KayoProg.run
  rw [codes_cmp_request_eval]
  cases __kayo_fn_codes_cmp_fuel __k a b <;> rfl


theorem coll_items_zero (c : Coll) (p : KorePattern) :
    __kayo_fn_coll_items_fuel 0 c p = .timeout := rfl

theorem coll_items_raw_succ (__k : Nat) (c : Coll) (p : KorePattern) :
    runFuel kayo_coll_items_step (__k + 1) (.call_coll_items c p) =
      tagOutcome kayo_coll_itemsOut.ret_coll_items (KayoProg.run (__kayo_body_coll_items c p) (runFuel kayo_coll_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coll_items c p) (runFuel kayo_coll_items_step __k) kayo_coll_itemsOut.ret_coll_items

theorem coll_items_succ (__k : Nat) (c : Coll) (p : KorePattern) :
    __kayo_fn_coll_items_fuel (__k + 1) c p = KayoProg.run (__kayo_body_coll_items c p) (runFuel kayo_coll_items_step __k) := by
  unfold __kayo_fn_coll_items_fuel
  rw [coll_items_raw_succ]
  cases KayoProg.run (__kayo_body_coll_items c p) (runFuel kayo_coll_items_step __k) <;> rfl

theorem coll_items_dispatch (__k : Nat) (c : Coll) (p : KorePattern) :
    runFuel kayo_coll_items_step __k (.call_coll_items c p) = tagOutcome kayo_coll_itemsOut.ret_coll_items (__kayo_fn_coll_items_fuel __k c p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coll_items_raw_succ, coll_items_succ]

theorem coll_items_return_tag (__k : Nat) (c : Coll) (p : KorePattern) (__out : kayo_coll_itemsOut)
    (__h : runFuel kayo_coll_items_step __k (.call_coll_items c p) = .ok __out) :
    ∃ __v : (Option (List KorePattern)), __out = .ret_coll_items __v ∧ __kayo_fn_coll_items_fuel __k c p = .ok __v := by
  rw [coll_items_dispatch] at __h
  cases __r : __kayo_fn_coll_items_fuel __k c p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coll_items_request_eval {ε : Type} (__k : Nat) (c : Coll) (p : KorePattern) :
    KayoProg.eval (__kayo_req_coll_items (ε := ε) c p) (runFuel kayo_coll_items_step __k) =
      match __kayo_fn_coll_items_fuel __k c p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coll_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coll_items_dispatch]
  cases __kayo_fn_coll_items_fuel __k c p <;> rfl

theorem coll_items_request_run (__k : Nat) (c : Coll) (p : KorePattern) :
    KayoProg.run (__kayo_req_coll_items (ε := Empty) c p) (runFuel kayo_coll_items_step __k) = __kayo_fn_coll_items_fuel __k c p := by
  unfold KayoProg.run
  rw [coll_items_request_eval]
  cases __kayo_fn_coll_items_fuel __k c p <;> rfl


end KayoSpec
