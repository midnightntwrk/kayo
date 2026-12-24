module
public import Spec.Pretty

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem canonical_body_zero (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) :
    __kayo_worker_canonical_body 0 s i stop acc __prev = .timeout := rfl

theorem canonical_body_raw_succ (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) :
    runFuel kayo_canonical_body_step (__k + 1) (.call_canonical_body s i stop acc __prev) =
      tagOutcome kayo_canonical_bodyOut.ret_canonical_body (KayoProg.run (__kayo_body_canonical_body s i stop acc __prev) (runFuel kayo_canonical_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_canonical_body s i stop acc __prev) (runFuel kayo_canonical_body_step __k) kayo_canonical_bodyOut.ret_canonical_body

theorem canonical_body_succ (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) :
    __kayo_worker_canonical_body (__k + 1) s i stop acc __prev = KayoProg.run (__kayo_body_canonical_body s i stop acc __prev) (runFuel kayo_canonical_body_step __k) := by
  unfold __kayo_worker_canonical_body
  rw [canonical_body_raw_succ]
  cases KayoProg.run (__kayo_body_canonical_body s i stop acc __prev) (runFuel kayo_canonical_body_step __k) <;> rfl

theorem canonical_body_dispatch (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) :
    runFuel kayo_canonical_body_step __k (.call_canonical_body s i stop acc __prev) = tagOutcome kayo_canonical_bodyOut.ret_canonical_body (__kayo_worker_canonical_body __k s i stop acc __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [canonical_body_raw_succ, canonical_body_succ]

theorem canonical_body_return_tag (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) (__out : kayo_canonical_bodyOut)
    (__h : runFuel kayo_canonical_body_step __k (.call_canonical_body s i stop acc __prev) = .ok __out) :
    ∃ __v : String, __out = .ret_canonical_body __v ∧ __kayo_worker_canonical_body __k s i stop acc __prev = .ok __v := by
  rw [canonical_body_dispatch] at __h
  cases __r : __kayo_worker_canonical_body __k s i stop acc __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem canonical_body_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_canonical_body (ε := ε) s i stop acc __prev) (runFuel kayo_canonical_body_step __k) =
      match __kayo_worker_canonical_body __k s i stop acc __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_canonical_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, canonical_body_dispatch]
  cases __kayo_worker_canonical_body __k s i stop acc __prev <;> rfl

theorem canonical_body_request_run (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) :
    KayoProg.run (__kayo_req_canonical_body (ε := Empty) s i stop acc __prev) (runFuel kayo_canonical_body_step __k) = __kayo_worker_canonical_body __k s i stop acc __prev := by
  unfold KayoProg.run
  rw [canonical_body_request_eval]
  cases __kayo_worker_canonical_body __k s i stop acc __prev <;> rfl


theorem print_sort_zero (s : KoreSort) :
    __kayo_fn_print_sort_fuel 0 s = .timeout := rfl

theorem print_sort_raw_succ (__k : Nat) (s : KoreSort) :
    runFuel kayo_print_sort_step (__k + 1) (.call_print_sort s) =
      tagOutcome kayo_print_sortOut.ret_print_sort (KayoProg.run (__kayo_body_print_sort s) (runFuel kayo_print_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_print_sort s) (runFuel kayo_print_sort_step __k) kayo_print_sortOut.ret_print_sort

theorem print_sort_succ (__k : Nat) (s : KoreSort) :
    __kayo_fn_print_sort_fuel (__k + 1) s = KayoProg.run (__kayo_body_print_sort s) (runFuel kayo_print_sort_step __k) := by
  unfold __kayo_fn_print_sort_fuel
  rw [print_sort_raw_succ]
  cases KayoProg.run (__kayo_body_print_sort s) (runFuel kayo_print_sort_step __k) <;> rfl

theorem print_sort_dispatch (__k : Nat) (s : KoreSort) :
    runFuel kayo_print_sort_step __k (.call_print_sort s) = tagOutcome kayo_print_sortOut.ret_print_sort (__kayo_fn_print_sort_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [print_sort_raw_succ, print_sort_succ]

theorem print_sort_return_tag (__k : Nat) (s : KoreSort) (__out : kayo_print_sortOut)
    (__h : runFuel kayo_print_sort_step __k (.call_print_sort s) = .ok __out) :
    ∃ __v : String, __out = .ret_print_sort __v ∧ __kayo_fn_print_sort_fuel __k s = .ok __v := by
  rw [print_sort_dispatch] at __h
  cases __r : __kayo_fn_print_sort_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem print_sort_request_eval {ε : Type} (__k : Nat) (s : KoreSort) :
    KayoProg.eval (__kayo_req_print_sort (ε := ε) s) (runFuel kayo_print_sort_step __k) =
      match __kayo_fn_print_sort_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_print_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, print_sort_dispatch]
  cases __kayo_fn_print_sort_fuel __k s <;> rfl

theorem print_sort_request_run (__k : Nat) (s : KoreSort) :
    KayoProg.run (__kayo_req_print_sort (ε := Empty) s) (runFuel kayo_print_sort_step __k) = __kayo_fn_print_sort_fuel __k s := by
  unfold KayoProg.run
  rw [print_sort_request_eval]
  cases __kayo_fn_print_sort_fuel __k s <;> rfl


end KayoSpec
