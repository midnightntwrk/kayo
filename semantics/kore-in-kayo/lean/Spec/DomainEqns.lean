module
public import Spec.Domain
public import Spec.SignatureEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem replace_byte_from_zero (s : String) (i : UInt64) (acc : String) («from» : UInt8) («to» : String) (__prev : Option Int) :
    __kayo_worker_replace_byte_from 0 s i acc «from» «to» __prev = .timeout := rfl

theorem replace_byte_from_raw_succ (__k : Nat) (s : String) (i : UInt64) (acc : String) («from» : UInt8) («to» : String) (__prev : Option Int) :
    runFuel kayo_replace_byte_from_step (__k + 1) (.call_replace_byte_from s i acc «from» «to» __prev) =
      tagOutcome kayo_replace_byte_fromOut.ret_replace_byte_from (KayoProg.run (__kayo_body_replace_byte_from s i acc «from» «to» __prev) (runFuel kayo_replace_byte_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replace_byte_from s i acc «from» «to» __prev) (runFuel kayo_replace_byte_from_step __k) kayo_replace_byte_fromOut.ret_replace_byte_from

theorem replace_byte_from_succ (__k : Nat) (s : String) (i : UInt64) (acc : String) («from» : UInt8) («to» : String) (__prev : Option Int) :
    __kayo_worker_replace_byte_from (__k + 1) s i acc «from» «to» __prev = KayoProg.run (__kayo_body_replace_byte_from s i acc «from» «to» __prev) (runFuel kayo_replace_byte_from_step __k) := by
  unfold __kayo_worker_replace_byte_from
  rw [replace_byte_from_raw_succ]
  cases KayoProg.run (__kayo_body_replace_byte_from s i acc «from» «to» __prev) (runFuel kayo_replace_byte_from_step __k) <;> rfl

theorem replace_byte_from_dispatch (__k : Nat) (s : String) (i : UInt64) (acc : String) («from» : UInt8) («to» : String) (__prev : Option Int) :
    runFuel kayo_replace_byte_from_step __k (.call_replace_byte_from s i acc «from» «to» __prev) = tagOutcome kayo_replace_byte_fromOut.ret_replace_byte_from (__kayo_worker_replace_byte_from __k s i acc «from» «to» __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replace_byte_from_raw_succ, replace_byte_from_succ]

theorem replace_byte_from_return_tag (__k : Nat) (s : String) (i : UInt64) (acc : String) («from» : UInt8) («to» : String) (__prev : Option Int) (__out : kayo_replace_byte_fromOut)
    (__h : runFuel kayo_replace_byte_from_step __k (.call_replace_byte_from s i acc «from» «to» __prev) = .ok __out) :
    ∃ __v : String, __out = .ret_replace_byte_from __v ∧ __kayo_worker_replace_byte_from __k s i acc «from» «to» __prev = .ok __v := by
  rw [replace_byte_from_dispatch] at __h
  cases __r : __kayo_worker_replace_byte_from __k s i acc «from» «to» __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replace_byte_from_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (acc : String) («from» : UInt8) («to» : String) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_replace_byte_from (ε := ε) s i acc «from» «to» __prev) (runFuel kayo_replace_byte_from_step __k) =
      match __kayo_worker_replace_byte_from __k s i acc «from» «to» __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replace_byte_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replace_byte_from_dispatch]
  cases __kayo_worker_replace_byte_from __k s i acc «from» «to» __prev <;> rfl

theorem replace_byte_from_request_run (__k : Nat) (s : String) (i : UInt64) (acc : String) («from» : UInt8) («to» : String) (__prev : Option Int) :
    KayoProg.run (__kayo_req_replace_byte_from (ε := Empty) s i acc «from» «to» __prev) (runFuel kayo_replace_byte_from_step __k) = __kayo_worker_replace_byte_from __k s i acc «from» «to» __prev := by
  unfold KayoProg.run
  rw [replace_byte_from_request_eval]
  cases __kayo_worker_replace_byte_from __k s i acc «from» «to» __prev <;> rfl


theorem split_from_zero (s : String) (sep : UInt8) (i : UInt64) (start : UInt64) (acc : (List String)) (__prev : Option Int) :
    __kayo_worker_split_from 0 s sep i start acc __prev = .timeout := rfl

theorem split_from_raw_succ (__k : Nat) (s : String) (sep : UInt8) (i : UInt64) (start : UInt64) (acc : (List String)) (__prev : Option Int) :
    runFuel kayo_split_from_step (__k + 1) (.call_split_from s sep i start acc __prev) =
      tagOutcome kayo_split_fromOut.ret_split_from (KayoProg.run (__kayo_body_split_from s sep i start acc __prev) (runFuel kayo_split_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_split_from s sep i start acc __prev) (runFuel kayo_split_from_step __k) kayo_split_fromOut.ret_split_from

theorem split_from_succ (__k : Nat) (s : String) (sep : UInt8) (i : UInt64) (start : UInt64) (acc : (List String)) (__prev : Option Int) :
    __kayo_worker_split_from (__k + 1) s sep i start acc __prev = KayoProg.run (__kayo_body_split_from s sep i start acc __prev) (runFuel kayo_split_from_step __k) := by
  unfold __kayo_worker_split_from
  rw [split_from_raw_succ]
  cases KayoProg.run (__kayo_body_split_from s sep i start acc __prev) (runFuel kayo_split_from_step __k) <;> rfl

theorem split_from_dispatch (__k : Nat) (s : String) (sep : UInt8) (i : UInt64) (start : UInt64) (acc : (List String)) (__prev : Option Int) :
    runFuel kayo_split_from_step __k (.call_split_from s sep i start acc __prev) = tagOutcome kayo_split_fromOut.ret_split_from (__kayo_worker_split_from __k s sep i start acc __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [split_from_raw_succ, split_from_succ]

theorem split_from_return_tag (__k : Nat) (s : String) (sep : UInt8) (i : UInt64) (start : UInt64) (acc : (List String)) (__prev : Option Int) (__out : kayo_split_fromOut)
    (__h : runFuel kayo_split_from_step __k (.call_split_from s sep i start acc __prev) = .ok __out) :
    ∃ __v : (List String), __out = .ret_split_from __v ∧ __kayo_worker_split_from __k s sep i start acc __prev = .ok __v := by
  rw [split_from_dispatch] at __h
  cases __r : __kayo_worker_split_from __k s sep i start acc __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem split_from_request_eval {ε : Type} (__k : Nat) (s : String) (sep : UInt8) (i : UInt64) (start : UInt64) (acc : (List String)) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_split_from (ε := ε) s sep i start acc __prev) (runFuel kayo_split_from_step __k) =
      match __kayo_worker_split_from __k s sep i start acc __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_split_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, split_from_dispatch]
  cases __kayo_worker_split_from __k s sep i start acc __prev <;> rfl

theorem split_from_request_run (__k : Nat) (s : String) (sep : UInt8) (i : UInt64) (start : UInt64) (acc : (List String)) (__prev : Option Int) :
    KayoProg.run (__kayo_req_split_from (ε := Empty) s sep i start acc __prev) (runFuel kayo_split_from_step __k) = __kayo_worker_split_from __k s sep i start acc __prev := by
  unfold KayoProg.run
  rw [split_from_request_eval]
  cases __kayo_worker_split_from __k s sep i start acc __prev <;> rfl


end KayoSpec
