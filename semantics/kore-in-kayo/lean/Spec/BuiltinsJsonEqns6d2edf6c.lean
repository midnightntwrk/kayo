module
public import Spec.BuiltinsJson

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem skip_zero (cs : (List Int)) (i : Int) :
    __kayo_fn_skip_fuel 0 cs i = .timeout := rfl

theorem skip_raw_succ (__k : Nat) (cs : (List Int)) (i : Int) :
    runFuel kayo_skip_step (__k + 1) (.call_skip cs i) =
      tagOutcome kayo_skipOut.ret_skip (KayoProg.run (__kayo_body_skip cs i) (runFuel kayo_skip_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_skip cs i) (runFuel kayo_skip_step __k) kayo_skipOut.ret_skip

theorem skip_succ (__k : Nat) (cs : (List Int)) (i : Int) :
    __kayo_fn_skip_fuel (__k + 1) cs i = KayoProg.run (__kayo_body_skip cs i) (runFuel kayo_skip_step __k) := by
  unfold __kayo_fn_skip_fuel
  rw [skip_raw_succ]
  cases KayoProg.run (__kayo_body_skip cs i) (runFuel kayo_skip_step __k) <;> rfl

theorem skip_dispatch (__k : Nat) (cs : (List Int)) (i : Int) :
    runFuel kayo_skip_step __k (.call_skip cs i) = tagOutcome kayo_skipOut.ret_skip (__kayo_fn_skip_fuel __k cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [skip_raw_succ, skip_succ]

theorem skip_return_tag (__k : Nat) (cs : (List Int)) (i : Int) (__out : kayo_skipOut)
    (__h : runFuel kayo_skip_step __k (.call_skip cs i) = .ok __out) :
    ∃ __v : Int, __out = .ret_skip __v ∧ __kayo_fn_skip_fuel __k cs i = .ok __v := by
  rw [skip_dispatch] at __h
  cases __r : __kayo_fn_skip_fuel __k cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem skip_request_eval {ε : Type} (__k : Nat) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_skip (ε := ε) cs i) (runFuel kayo_skip_step __k) =
      match __kayo_fn_skip_fuel __k cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_skip KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, skip_dispatch]
  cases __kayo_fn_skip_fuel __k cs i <;> rfl

theorem skip_request_run (__k : Nat) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_skip (ε := Empty) cs i) (runFuel kayo_skip_step __k) = __kayo_fn_skip_fuel __k cs i := by
  unfold KayoProg.run
  rw [skip_request_eval]
  cases __kayo_fn_skip_fuel __k cs i <;> rfl


theorem digits_zero (cs : (List Int)) (i : Int) :
    __kayo_fn_digits_fuel 0 cs i = .timeout := rfl

theorem digits_raw_succ (__k : Nat) (cs : (List Int)) (i : Int) :
    runFuel kayo_digits_step (__k + 1) (.call_digits cs i) =
      tagOutcome kayo_digitsOut.ret_digits (KayoProg.run (__kayo_body_digits cs i) (runFuel kayo_digits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_digits cs i) (runFuel kayo_digits_step __k) kayo_digitsOut.ret_digits

theorem digits_succ (__k : Nat) (cs : (List Int)) (i : Int) :
    __kayo_fn_digits_fuel (__k + 1) cs i = KayoProg.run (__kayo_body_digits cs i) (runFuel kayo_digits_step __k) := by
  unfold __kayo_fn_digits_fuel
  rw [digits_raw_succ]
  cases KayoProg.run (__kayo_body_digits cs i) (runFuel kayo_digits_step __k) <;> rfl

theorem digits_dispatch (__k : Nat) (cs : (List Int)) (i : Int) :
    runFuel kayo_digits_step __k (.call_digits cs i) = tagOutcome kayo_digitsOut.ret_digits (__kayo_fn_digits_fuel __k cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [digits_raw_succ, digits_succ]

theorem digits_return_tag (__k : Nat) (cs : (List Int)) (i : Int) (__out : kayo_digitsOut)
    (__h : runFuel kayo_digits_step __k (.call_digits cs i) = .ok __out) :
    ∃ __v : Int, __out = .ret_digits __v ∧ __kayo_fn_digits_fuel __k cs i = .ok __v := by
  rw [digits_dispatch] at __h
  cases __r : __kayo_fn_digits_fuel __k cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem digits_request_eval {ε : Type} (__k : Nat) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_digits (ε := ε) cs i) (runFuel kayo_digits_step __k) =
      match __kayo_fn_digits_fuel __k cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_digits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, digits_dispatch]
  cases __kayo_fn_digits_fuel __k cs i <;> rfl

theorem digits_request_run (__k : Nat) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_digits (ε := Empty) cs i) (runFuel kayo_digits_step __k) = __kayo_fn_digits_fuel __k cs i := by
  unfold KayoProg.run
  rw [digits_request_eval]
  cases __kayo_fn_digits_fuel __k cs i <;> rfl


end KayoSpec
