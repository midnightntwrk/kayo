module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem alnum_from_zero (s : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_alnum_from 0 s i __prev = .timeout := rfl

theorem alnum_from_raw_succ (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_alnum_from_step (__k + 1) (.call_alnum_from s i __prev) =
      tagOutcome kayo_alnum_fromOut.ret_alnum_from (KayoProg.run (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k) kayo_alnum_fromOut.ret_alnum_from

theorem alnum_from_succ (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_alnum_from (__k + 1) s i __prev = KayoProg.run (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k) := by
  unfold __kayo_worker_alnum_from
  rw [alnum_from_raw_succ]
  cases KayoProg.run (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k) <;> rfl

theorem alnum_from_dispatch (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_alnum_from_step __k (.call_alnum_from s i __prev) = tagOutcome kayo_alnum_fromOut.ret_alnum_from (__kayo_worker_alnum_from __k s i __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [alnum_from_raw_succ, alnum_from_succ]

theorem alnum_from_return_tag (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) (__out : kayo_alnum_fromOut)
    (__h : runFuel kayo_alnum_from_step __k (.call_alnum_from s i __prev) = .ok __out) :
    ∃ __v : Bool, __out = .ret_alnum_from __v ∧ __kayo_worker_alnum_from __k s i __prev = .ok __v := by
  rw [alnum_from_dispatch] at __h
  cases __r : __kayo_worker_alnum_from __k s i __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem alnum_from_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_alnum_from (ε := ε) s i __prev) (runFuel kayo_alnum_from_step __k) =
      match __kayo_worker_alnum_from __k s i __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_alnum_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, alnum_from_dispatch]
  cases __kayo_worker_alnum_from __k s i __prev <;> rfl

theorem alnum_from_request_run (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.run (__kayo_req_alnum_from (ε := Empty) s i __prev) (runFuel kayo_alnum_from_step __k) = __kayo_worker_alnum_from __k s i __prev := by
  unfold KayoProg.run
  rw [alnum_from_request_eval]
  cases __kayo_worker_alnum_from __k s i __prev <;> rfl


end KayoSpec
