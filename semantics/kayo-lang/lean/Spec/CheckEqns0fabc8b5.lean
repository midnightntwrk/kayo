module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem desugar_opt_call_args_pipes_zero (oa : KOptCallArgs) (cs : NatScope) :
    __kayo_fn_desugar_opt_call_args_pipes_fuel 0 oa cs = .timeout := rfl

theorem desugar_opt_call_args_pipes_raw_succ (__k : Nat) (oa : KOptCallArgs) (cs : NatScope) :
    runFuel kayo_desugar_opt_call_args_pipes_step (__k + 1) (.call_desugar_opt_call_args_pipes oa cs) =
      tagOutcome kayo_desugar_opt_call_args_pipesOut.ret_desugar_opt_call_args_pipes (KayoProg.run (__kayo_body_desugar_opt_call_args_pipes oa cs) (runFuel kayo_desugar_opt_call_args_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_opt_call_args_pipes oa cs) (runFuel kayo_desugar_opt_call_args_pipes_step __k) kayo_desugar_opt_call_args_pipesOut.ret_desugar_opt_call_args_pipes

theorem desugar_opt_call_args_pipes_succ (__k : Nat) (oa : KOptCallArgs) (cs : NatScope) :
    __kayo_fn_desugar_opt_call_args_pipes_fuel (__k + 1) oa cs = KayoProg.run (__kayo_body_desugar_opt_call_args_pipes oa cs) (runFuel kayo_desugar_opt_call_args_pipes_step __k) := by
  unfold __kayo_fn_desugar_opt_call_args_pipes_fuel
  rw [desugar_opt_call_args_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_opt_call_args_pipes oa cs) (runFuel kayo_desugar_opt_call_args_pipes_step __k) <;> rfl

theorem desugar_opt_call_args_pipes_dispatch (__k : Nat) (oa : KOptCallArgs) (cs : NatScope) :
    runFuel kayo_desugar_opt_call_args_pipes_step __k (.call_desugar_opt_call_args_pipes oa cs) = tagOutcome kayo_desugar_opt_call_args_pipesOut.ret_desugar_opt_call_args_pipes (__kayo_fn_desugar_opt_call_args_pipes_fuel __k oa cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_opt_call_args_pipes_raw_succ, desugar_opt_call_args_pipes_succ]

theorem desugar_opt_call_args_pipes_return_tag (__k : Nat) (oa : KOptCallArgs) (cs : NatScope) (__out : kayo_desugar_opt_call_args_pipesOut)
    (__h : runFuel kayo_desugar_opt_call_args_pipes_step __k (.call_desugar_opt_call_args_pipes oa cs) = .ok __out) :
    ∃ __v : (Except String KOptCallArgs), __out = .ret_desugar_opt_call_args_pipes __v ∧ __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa cs = .ok __v := by
  rw [desugar_opt_call_args_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_opt_call_args_pipes_request_eval {ε : Type} (__k : Nat) (oa : KOptCallArgs) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_opt_call_args_pipes (ε := ε) oa cs) (runFuel kayo_desugar_opt_call_args_pipes_step __k) =
      match __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_opt_call_args_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_opt_call_args_pipes_dispatch]
  cases __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa cs <;> rfl

theorem desugar_opt_call_args_pipes_request_run (__k : Nat) (oa : KOptCallArgs) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_opt_call_args_pipes (ε := Empty) oa cs) (runFuel kayo_desugar_opt_call_args_pipes_step __k) = __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa cs := by
  unfold KayoProg.run
  rw [desugar_opt_call_args_pipes_request_eval]
  cases __kayo_fn_desugar_opt_call_args_pipes_fuel __k oa cs <;> rfl


end KayoSpec
