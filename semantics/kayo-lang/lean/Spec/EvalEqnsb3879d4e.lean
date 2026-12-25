module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem first_step_zero (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    __kayo_fn_first_step_fuel 0 sm ts fm w = .timeout := rfl

theorem first_step_raw_succ (__k : Nat) (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    runFuel kayo_first_step_step (__k + 1) (.call_first_step sm ts fm w) =
      tagOutcome kayo_first_stepOut.ret_first_step (KayoProg.run (__kayo_body_first_step sm ts fm w) (runFuel kayo_first_step_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_first_step sm ts fm w) (runFuel kayo_first_step_step __k) kayo_first_stepOut.ret_first_step

theorem first_step_succ (__k : Nat) (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    __kayo_fn_first_step_fuel (__k + 1) sm ts fm w = KayoProg.run (__kayo_body_first_step sm ts fm w) (runFuel kayo_first_step_step __k) := by
  unfold __kayo_fn_first_step_fuel
  rw [first_step_raw_succ]
  cases KayoProg.run (__kayo_body_first_step sm ts fm w) (runFuel kayo_first_step_step __k) <;> rfl

theorem first_step_dispatch (__k : Nat) (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    runFuel kayo_first_step_step __k (.call_first_step sm ts fm w) = tagOutcome kayo_first_stepOut.ret_first_step (__kayo_fn_first_step_fuel __k sm ts fm w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [first_step_raw_succ, first_step_succ]

theorem first_step_return_tag (__k : Nat) (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) (__out : kayo_first_stepOut)
    (__h : runFuel kayo_first_step_step __k (.call_first_step sm ts fm w) = .ok __out) :
    ∃ __v : (Except String KVal), __out = .ret_first_step __v ∧ __kayo_fn_first_step_fuel __k sm ts fm w = .ok __v := by
  rw [first_step_dispatch] at __h
  cases __r : __kayo_fn_first_step_fuel __k sm ts fm w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem first_step_request_eval {ε : Type} (__k : Nat) (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_first_step (ε := ε) sm ts fm w) (runFuel kayo_first_step_step __k) =
      match __kayo_fn_first_step_fuel __k sm ts fm w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_first_step KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, first_step_dispatch]
  cases __kayo_fn_first_step_fuel __k sm ts fm w <;> rfl

theorem first_step_request_run (__k : Nat) (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_first_step (ε := Empty) sm ts fm w) (runFuel kayo_first_step_step __k) = __kayo_fn_first_step_fuel __k sm ts fm w := by
  unfold KayoProg.run
  rw [first_step_request_eval]
  cases __kayo_fn_first_step_fuel __k sm ts fm w <;> rfl


end KayoSpec
