module
public import Spec.Signature

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lookup_sort_zero (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    __kayo_fn_lookup_sort_fuel 0 ps xs n fallback = .timeout := rfl

theorem lookup_sort_raw_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    runFuel kayo_lookup_sort_step (__k + 1) (.call_lookup_sort ps xs n fallback) =
      tagOutcome kayo_lookup_sortOut.ret_lookup_sort (KayoProg.run (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k) kayo_lookup_sortOut.ret_lookup_sort

theorem lookup_sort_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    __kayo_fn_lookup_sort_fuel (__k + 1) ps xs n fallback = KayoProg.run (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k) := by
  unfold __kayo_fn_lookup_sort_fuel
  rw [lookup_sort_raw_succ]
  cases KayoProg.run (__kayo_body_lookup_sort ps xs n fallback) (runFuel kayo_lookup_sort_step __k) <;> rfl

theorem lookup_sort_dispatch (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    runFuel kayo_lookup_sort_step __k (.call_lookup_sort ps xs n fallback) = tagOutcome kayo_lookup_sortOut.ret_lookup_sort (__kayo_fn_lookup_sort_fuel __k ps xs n fallback) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lookup_sort_raw_succ, lookup_sort_succ]

theorem lookup_sort_return_tag (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) (__out : kayo_lookup_sortOut)
    (__h : runFuel kayo_lookup_sort_step __k (.call_lookup_sort ps xs n fallback) = .ok __out) :
    ∃ __v : KoreSort, __out = .ret_lookup_sort __v ∧ __kayo_fn_lookup_sort_fuel __k ps xs n fallback = .ok __v := by
  rw [lookup_sort_dispatch] at __h
  cases __r : __kayo_fn_lookup_sort_fuel __k ps xs n fallback <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lookup_sort_request_eval {ε : Type} (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    KayoProg.eval (__kayo_req_lookup_sort (ε := ε) ps xs n fallback) (runFuel kayo_lookup_sort_step __k) =
      match __kayo_fn_lookup_sort_fuel __k ps xs n fallback with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lookup_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lookup_sort_dispatch]
  cases __kayo_fn_lookup_sort_fuel __k ps xs n fallback <;> rfl

theorem lookup_sort_request_run (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (n : String) (fallback : KoreSort) :
    KayoProg.run (__kayo_req_lookup_sort (ε := Empty) ps xs n fallback) (runFuel kayo_lookup_sort_step __k) = __kayo_fn_lookup_sort_fuel __k ps xs n fallback := by
  unfold KayoProg.run
  rw [lookup_sort_request_eval]
  cases __kayo_fn_lookup_sort_fuel __k ps xs n fallback <;> rfl


theorem subst_sort_zero (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    __kayo_fn_subst_sort_fuel 0 ps xs s = .timeout := rfl

theorem subst_sort_raw_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    runFuel kayo_subst_sort_step (__k + 1) (.call_subst_sort ps xs s) =
      tagOutcome kayo_subst_sortOut.ret_subst_sort (KayoProg.run (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k) kayo_subst_sortOut.ret_subst_sort

theorem subst_sort_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    __kayo_fn_subst_sort_fuel (__k + 1) ps xs s = KayoProg.run (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k) := by
  unfold __kayo_fn_subst_sort_fuel
  rw [subst_sort_raw_succ]
  cases KayoProg.run (__kayo_body_subst_sort ps xs s) (runFuel kayo_subst_sort_step __k) <;> rfl

theorem subst_sort_dispatch (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    runFuel kayo_subst_sort_step __k (.call_subst_sort ps xs s) = tagOutcome kayo_subst_sortOut.ret_subst_sort (__kayo_fn_subst_sort_fuel __k ps xs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [subst_sort_raw_succ, subst_sort_succ]

theorem subst_sort_return_tag (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) (__out : kayo_subst_sortOut)
    (__h : runFuel kayo_subst_sort_step __k (.call_subst_sort ps xs s) = .ok __out) :
    ∃ __v : KoreSort, __out = .ret_subst_sort __v ∧ __kayo_fn_subst_sort_fuel __k ps xs s = .ok __v := by
  rw [subst_sort_dispatch] at __h
  cases __r : __kayo_fn_subst_sort_fuel __k ps xs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem subst_sort_request_eval {ε : Type} (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_subst_sort (ε := ε) ps xs s) (runFuel kayo_subst_sort_step __k) =
      match __kayo_fn_subst_sort_fuel __k ps xs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_subst_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, subst_sort_dispatch]
  cases __kayo_fn_subst_sort_fuel __k ps xs s <;> rfl

theorem subst_sort_request_run (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (s : KoreSort) :
    KayoProg.run (__kayo_req_subst_sort (ε := Empty) ps xs s) (runFuel kayo_subst_sort_step __k) = __kayo_fn_subst_sort_fuel __k ps xs s := by
  unfold KayoProg.run
  rw [subst_sort_request_eval]
  cases __kayo_fn_subst_sort_fuel __k ps xs s <;> rfl


theorem sort_ok_zero (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) :
    __kayo_fn_sort_ok_fuel 0 sorts params s = .timeout := rfl

theorem sort_ok_raw_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) :
    runFuel kayo_sort_ok_step (__k + 1) (.call_sort_ok sorts params s) =
      tagOutcome kayo_sort_okOut.ret_sort_ok (KayoProg.run (__kayo_body_sort_ok sorts params s) (runFuel kayo_sort_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sort_ok sorts params s) (runFuel kayo_sort_ok_step __k) kayo_sort_okOut.ret_sort_ok

theorem sort_ok_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) :
    __kayo_fn_sort_ok_fuel (__k + 1) sorts params s = KayoProg.run (__kayo_body_sort_ok sorts params s) (runFuel kayo_sort_ok_step __k) := by
  unfold __kayo_fn_sort_ok_fuel
  rw [sort_ok_raw_succ]
  cases KayoProg.run (__kayo_body_sort_ok sorts params s) (runFuel kayo_sort_ok_step __k) <;> rfl

theorem sort_ok_dispatch (__k : Nat) (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) :
    runFuel kayo_sort_ok_step __k (.call_sort_ok sorts params s) = tagOutcome kayo_sort_okOut.ret_sort_ok (__kayo_fn_sort_ok_fuel __k sorts params s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sort_ok_raw_succ, sort_ok_succ]

theorem sort_ok_return_tag (__k : Nat) (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) (__out : kayo_sort_okOut)
    (__h : runFuel kayo_sort_ok_step __k (.call_sort_ok sorts params s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_sort_ok __v ∧ __kayo_fn_sort_ok_fuel __k sorts params s = .ok __v := by
  rw [sort_ok_dispatch] at __h
  cases __r : __kayo_fn_sort_ok_fuel __k sorts params s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sort_ok_request_eval {ε : Type} (__k : Nat) (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_sort_ok (ε := ε) sorts params s) (runFuel kayo_sort_ok_step __k) =
      match __kayo_fn_sort_ok_fuel __k sorts params s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sort_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sort_ok_dispatch]
  cases __kayo_fn_sort_ok_fuel __k sorts params s <;> rfl

theorem sort_ok_request_run (__k : Nat) (sorts : (KayoMap String SortInfo)) (params : (List String)) (s : KoreSort) :
    KayoProg.run (__kayo_req_sort_ok (ε := Empty) sorts params s) (runFuel kayo_sort_ok_step __k) = __kayo_fn_sort_ok_fuel __k sorts params s := by
  unfold KayoProg.run
  rw [sort_ok_request_eval]
  cases __kayo_fn_sort_ok_fuel __k sorts params s <;> rfl


end KayoSpec
