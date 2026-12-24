module
public import Spec.Signature

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem sort_declared_zero (sorts : (KayoMap String SortInfo)) (s : KoreSort) :
    __kayo_fn_sort_declared_fuel 0 sorts s = .timeout := rfl

theorem sort_declared_raw_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (s : KoreSort) :
    runFuel kayo_sort_declared_step (__k + 1) (.call_sort_declared sorts s) =
      tagOutcome kayo_sort_declaredOut.ret_sort_declared (KayoProg.run (__kayo_body_sort_declared sorts s) (runFuel kayo_sort_declared_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sort_declared sorts s) (runFuel kayo_sort_declared_step __k) kayo_sort_declaredOut.ret_sort_declared

theorem sort_declared_succ (__k : Nat) (sorts : (KayoMap String SortInfo)) (s : KoreSort) :
    __kayo_fn_sort_declared_fuel (__k + 1) sorts s = KayoProg.run (__kayo_body_sort_declared sorts s) (runFuel kayo_sort_declared_step __k) := by
  unfold __kayo_fn_sort_declared_fuel
  rw [sort_declared_raw_succ]
  cases KayoProg.run (__kayo_body_sort_declared sorts s) (runFuel kayo_sort_declared_step __k) <;> rfl

theorem sort_declared_dispatch (__k : Nat) (sorts : (KayoMap String SortInfo)) (s : KoreSort) :
    runFuel kayo_sort_declared_step __k (.call_sort_declared sorts s) = tagOutcome kayo_sort_declaredOut.ret_sort_declared (__kayo_fn_sort_declared_fuel __k sorts s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sort_declared_raw_succ, sort_declared_succ]

theorem sort_declared_return_tag (__k : Nat) (sorts : (KayoMap String SortInfo)) (s : KoreSort) (__out : kayo_sort_declaredOut)
    (__h : runFuel kayo_sort_declared_step __k (.call_sort_declared sorts s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_sort_declared __v ∧ __kayo_fn_sort_declared_fuel __k sorts s = .ok __v := by
  rw [sort_declared_dispatch] at __h
  cases __r : __kayo_fn_sort_declared_fuel __k sorts s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sort_declared_request_eval {ε : Type} (__k : Nat) (sorts : (KayoMap String SortInfo)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_sort_declared (ε := ε) sorts s) (runFuel kayo_sort_declared_step __k) =
      match __kayo_fn_sort_declared_fuel __k sorts s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sort_declared KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sort_declared_dispatch]
  cases __kayo_fn_sort_declared_fuel __k sorts s <;> rfl

theorem sort_declared_request_run (__k : Nat) (sorts : (KayoMap String SortInfo)) (s : KoreSort) :
    KayoProg.run (__kayo_req_sort_declared (ε := Empty) sorts s) (runFuel kayo_sort_declared_step __k) = __kayo_fn_sort_declared_fuel __k sorts s := by
  unfold KayoProg.run
  rw [sort_declared_request_eval]
  cases __kayo_fn_sort_declared_fuel __k sorts s <;> rfl


theorem all_digits_from_zero (s : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_all_digits_from 0 s i __prev = .timeout := rfl

theorem all_digits_from_raw_succ (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_all_digits_from_step (__k + 1) (.call_all_digits_from s i __prev) =
      tagOutcome kayo_all_digits_fromOut.ret_all_digits_from (KayoProg.run (__kayo_body_all_digits_from s i __prev) (runFuel kayo_all_digits_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_all_digits_from s i __prev) (runFuel kayo_all_digits_from_step __k) kayo_all_digits_fromOut.ret_all_digits_from

theorem all_digits_from_succ (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_all_digits_from (__k + 1) s i __prev = KayoProg.run (__kayo_body_all_digits_from s i __prev) (runFuel kayo_all_digits_from_step __k) := by
  unfold __kayo_worker_all_digits_from
  rw [all_digits_from_raw_succ]
  cases KayoProg.run (__kayo_body_all_digits_from s i __prev) (runFuel kayo_all_digits_from_step __k) <;> rfl

theorem all_digits_from_dispatch (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_all_digits_from_step __k (.call_all_digits_from s i __prev) = tagOutcome kayo_all_digits_fromOut.ret_all_digits_from (__kayo_worker_all_digits_from __k s i __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [all_digits_from_raw_succ, all_digits_from_succ]

theorem all_digits_from_return_tag (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) (__out : kayo_all_digits_fromOut)
    (__h : runFuel kayo_all_digits_from_step __k (.call_all_digits_from s i __prev) = .ok __out) :
    ∃ __v : Bool, __out = .ret_all_digits_from __v ∧ __kayo_worker_all_digits_from __k s i __prev = .ok __v := by
  rw [all_digits_from_dispatch] at __h
  cases __r : __kayo_worker_all_digits_from __k s i __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem all_digits_from_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_all_digits_from (ε := ε) s i __prev) (runFuel kayo_all_digits_from_step __k) =
      match __kayo_worker_all_digits_from __k s i __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_all_digits_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, all_digits_from_dispatch]
  cases __kayo_worker_all_digits_from __k s i __prev <;> rfl

theorem all_digits_from_request_run (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.run (__kayo_req_all_digits_from (ε := Empty) s i __prev) (runFuel kayo_all_digits_from_step __k) = __kayo_worker_all_digits_from __k s i __prev := by
  unfold KayoProg.run
  rw [all_digits_from_request_eval]
  cases __kayo_worker_all_digits_from __k s i __prev <;> rfl


end KayoSpec
