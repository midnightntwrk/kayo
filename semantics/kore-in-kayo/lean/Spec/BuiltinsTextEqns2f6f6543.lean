module
public import Spec.BuiltinsText

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem find_from_zero (s : (List Int)) (t : (List Int)) (i : Int) :
    __kayo_fn_find_from_fuel 0 s t i = .timeout := rfl

theorem find_from_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    runFuel kayo_find_from_step (__k + 1) (.call_find_from s t i) =
      tagOutcome kayo_find_fromOut.ret_find_from (KayoProg.run (__kayo_body_find_from s t i) (runFuel kayo_find_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_find_from s t i) (runFuel kayo_find_from_step __k) kayo_find_fromOut.ret_find_from

theorem find_from_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    __kayo_fn_find_from_fuel (__k + 1) s t i = KayoProg.run (__kayo_body_find_from s t i) (runFuel kayo_find_from_step __k) := by
  unfold __kayo_fn_find_from_fuel
  rw [find_from_raw_succ]
  cases KayoProg.run (__kayo_body_find_from s t i) (runFuel kayo_find_from_step __k) <;> rfl

theorem find_from_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    runFuel kayo_find_from_step __k (.call_find_from s t i) = tagOutcome kayo_find_fromOut.ret_find_from (__kayo_fn_find_from_fuel __k s t i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [find_from_raw_succ, find_from_succ]

theorem find_from_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) (__out : kayo_find_fromOut)
    (__h : runFuel kayo_find_from_step __k (.call_find_from s t i) = .ok __out) :
    ∃ __v : Int, __out = .ret_find_from __v ∧ __kayo_fn_find_from_fuel __k s t i = .ok __v := by
  rw [find_from_dispatch] at __h
  cases __r : __kayo_fn_find_from_fuel __k s t i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem find_from_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_find_from (ε := ε) s t i) (runFuel kayo_find_from_step __k) =
      match __kayo_fn_find_from_fuel __k s t i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_find_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, find_from_dispatch]
  cases __kayo_fn_find_from_fuel __k s t i <;> rfl

theorem find_from_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_find_from (ε := Empty) s t i) (runFuel kayo_find_from_step __k) = __kayo_fn_find_from_fuel __k s t i := by
  unfold KayoProg.run
  rw [find_from_request_eval]
  cases __kayo_fn_find_from_fuel __k s t i <;> rfl


theorem last_up_to_zero (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) :
    __kayo_fn_last_up_to_fuel 0 s t j p b = .timeout := rfl

theorem last_up_to_raw_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) :
    runFuel kayo_last_up_to_step (__k + 1) (.call_last_up_to s t j p b) =
      tagOutcome kayo_last_up_toOut.ret_last_up_to (KayoProg.run (__kayo_body_last_up_to s t j p b) (runFuel kayo_last_up_to_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_last_up_to s t j p b) (runFuel kayo_last_up_to_step __k) kayo_last_up_toOut.ret_last_up_to

theorem last_up_to_succ (__k : Nat) (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) :
    __kayo_fn_last_up_to_fuel (__k + 1) s t j p b = KayoProg.run (__kayo_body_last_up_to s t j p b) (runFuel kayo_last_up_to_step __k) := by
  unfold __kayo_fn_last_up_to_fuel
  rw [last_up_to_raw_succ]
  cases KayoProg.run (__kayo_body_last_up_to s t j p b) (runFuel kayo_last_up_to_step __k) <;> rfl

theorem last_up_to_dispatch (__k : Nat) (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) :
    runFuel kayo_last_up_to_step __k (.call_last_up_to s t j p b) = tagOutcome kayo_last_up_toOut.ret_last_up_to (__kayo_fn_last_up_to_fuel __k s t j p b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [last_up_to_raw_succ, last_up_to_succ]

theorem last_up_to_return_tag (__k : Nat) (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) (__out : kayo_last_up_toOut)
    (__h : runFuel kayo_last_up_to_step __k (.call_last_up_to s t j p b) = .ok __out) :
    ∃ __v : Int, __out = .ret_last_up_to __v ∧ __kayo_fn_last_up_to_fuel __k s t j p b = .ok __v := by
  rw [last_up_to_dispatch] at __h
  cases __r : __kayo_fn_last_up_to_fuel __k s t j p b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem last_up_to_request_eval {ε : Type} (__k : Nat) (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) :
    KayoProg.eval (__kayo_req_last_up_to (ε := ε) s t j p b) (runFuel kayo_last_up_to_step __k) =
      match __kayo_fn_last_up_to_fuel __k s t j p b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_last_up_to KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, last_up_to_dispatch]
  cases __kayo_fn_last_up_to_fuel __k s t j p b <;> rfl

theorem last_up_to_request_run (__k : Nat) (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) :
    KayoProg.run (__kayo_req_last_up_to (ε := Empty) s t j p b) (runFuel kayo_last_up_to_step __k) = __kayo_fn_last_up_to_fuel __k s t j p b := by
  unfold KayoProg.run
  rw [last_up_to_request_eval]
  cases __kayo_fn_last_up_to_fuel __k s t j p b <;> rfl


end KayoSpec
