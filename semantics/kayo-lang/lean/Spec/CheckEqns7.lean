module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_args_match_zero (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    __kayo_fn_v2_args_match_fuel 0 ps args consts = .timeout := rfl

theorem v2_args_match_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    runFuel kayo_v2_args_match_step (__k + 1) (.call_v2_args_match ps args consts) =
      tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) kayo_v2_args_matchOut.ret_v2_args_match

theorem v2_args_match_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    __kayo_fn_v2_args_match_fuel (__k + 1) ps args consts = KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) := by
  unfold __kayo_fn_v2_args_match_fuel
  rw [v2_args_match_raw_succ]
  cases KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) <;> rfl

theorem v2_args_match_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (__kayo_fn_v2_args_match_fuel __k ps args consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_args_match_raw_succ, v2_args_match_succ]

theorem v2_args_match_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) (__out : kayo_v2_args_matchOut)
    (__h : runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_args_match __v ∧ __kayo_fn_v2_args_match_fuel __k ps args consts = .ok __v := by
  rw [v2_args_match_dispatch] at __h
  cases __r : __kayo_fn_v2_args_match_fuel __k ps args consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_args_match_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_args_match (ε := ε) ps args consts) (runFuel kayo_v2_args_match_step __k) =
      match __kayo_fn_v2_args_match_fuel __k ps args consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_args_match KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_args_match_dispatch]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl

theorem v2_args_match_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_args_match (ε := Empty) ps args consts) (runFuel kayo_v2_args_match_step __k) = __kayo_fn_v2_args_match_fuel __k ps args consts := by
  unfold KayoProg.run
  rw [v2_args_match_request_eval]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl


end KayoSpec
