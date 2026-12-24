module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem str_lt_from_zero (a : String) (b : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_str_lt_from 0 a b i __prev = .timeout := rfl

theorem str_lt_from_raw_succ (__k : Nat) (a : String) (b : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_str_lt_from_step (__k + 1) (.call_str_lt_from a b i __prev) =
      tagOutcome kayo_str_lt_fromOut.ret_str_lt_from (KayoProg.run (__kayo_body_str_lt_from a b i __prev) (runFuel kayo_str_lt_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_str_lt_from a b i __prev) (runFuel kayo_str_lt_from_step __k) kayo_str_lt_fromOut.ret_str_lt_from

theorem str_lt_from_succ (__k : Nat) (a : String) (b : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_str_lt_from (__k + 1) a b i __prev = KayoProg.run (__kayo_body_str_lt_from a b i __prev) (runFuel kayo_str_lt_from_step __k) := by
  unfold __kayo_worker_str_lt_from
  rw [str_lt_from_raw_succ]
  cases KayoProg.run (__kayo_body_str_lt_from a b i __prev) (runFuel kayo_str_lt_from_step __k) <;> rfl

theorem str_lt_from_dispatch (__k : Nat) (a : String) (b : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_str_lt_from_step __k (.call_str_lt_from a b i __prev) = tagOutcome kayo_str_lt_fromOut.ret_str_lt_from (__kayo_worker_str_lt_from __k a b i __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [str_lt_from_raw_succ, str_lt_from_succ]

theorem str_lt_from_return_tag (__k : Nat) (a : String) (b : String) (i : UInt64) (__prev : Option Int) (__out : kayo_str_lt_fromOut)
    (__h : runFuel kayo_str_lt_from_step __k (.call_str_lt_from a b i __prev) = .ok __out) :
    ∃ __v : Bool, __out = .ret_str_lt_from __v ∧ __kayo_worker_str_lt_from __k a b i __prev = .ok __v := by
  rw [str_lt_from_dispatch] at __h
  cases __r : __kayo_worker_str_lt_from __k a b i __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem str_lt_from_request_eval {ε : Type} (__k : Nat) (a : String) (b : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_str_lt_from (ε := ε) a b i __prev) (runFuel kayo_str_lt_from_step __k) =
      match __kayo_worker_str_lt_from __k a b i __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_str_lt_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, str_lt_from_dispatch]
  cases __kayo_worker_str_lt_from __k a b i __prev <;> rfl

theorem str_lt_from_request_run (__k : Nat) (a : String) (b : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.run (__kayo_req_str_lt_from (ε := Empty) a b i __prev) (runFuel kayo_str_lt_from_step __k) = __kayo_worker_str_lt_from __k a b i __prev := by
  unfold KayoProg.run
  rw [str_lt_from_request_eval]
  cases __kayo_worker_str_lt_from __k a b i __prev <;> rfl


end KayoSpec
