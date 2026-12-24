module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem expand_once_zero (aliases : (KayoMap String AliasDef)) (p : KorePattern) :
    __kayo_fn_expand_once_fuel 0 aliases p = .timeout := rfl

theorem expand_once_raw_succ (__k : Nat) (aliases : (KayoMap String AliasDef)) (p : KorePattern) :
    runFuel kayo_expand_once_step (__k + 1) (.call_expand_once aliases p) =
      tagOutcome kayo_expand_onceOut.ret_expand_once (KayoProg.run (__kayo_body_expand_once aliases p) (runFuel kayo_expand_once_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_once aliases p) (runFuel kayo_expand_once_step __k) kayo_expand_onceOut.ret_expand_once

theorem expand_once_succ (__k : Nat) (aliases : (KayoMap String AliasDef)) (p : KorePattern) :
    __kayo_fn_expand_once_fuel (__k + 1) aliases p = KayoProg.run (__kayo_body_expand_once aliases p) (runFuel kayo_expand_once_step __k) := by
  unfold __kayo_fn_expand_once_fuel
  rw [expand_once_raw_succ]
  cases KayoProg.run (__kayo_body_expand_once aliases p) (runFuel kayo_expand_once_step __k) <;> rfl

theorem expand_once_dispatch (__k : Nat) (aliases : (KayoMap String AliasDef)) (p : KorePattern) :
    runFuel kayo_expand_once_step __k (.call_expand_once aliases p) = tagOutcome kayo_expand_onceOut.ret_expand_once (__kayo_fn_expand_once_fuel __k aliases p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_once_raw_succ, expand_once_succ]

theorem expand_once_return_tag (__k : Nat) (aliases : (KayoMap String AliasDef)) (p : KorePattern) (__out : kayo_expand_onceOut)
    (__h : runFuel kayo_expand_once_step __k (.call_expand_once aliases p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_expand_once __v ∧ __kayo_fn_expand_once_fuel __k aliases p = .ok __v := by
  rw [expand_once_dispatch] at __h
  cases __r : __kayo_fn_expand_once_fuel __k aliases p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_once_request_eval {ε : Type} (__k : Nat) (aliases : (KayoMap String AliasDef)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_expand_once (ε := ε) aliases p) (runFuel kayo_expand_once_step __k) =
      match __kayo_fn_expand_once_fuel __k aliases p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_once KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_once_dispatch]
  cases __kayo_fn_expand_once_fuel __k aliases p <;> rfl

theorem expand_once_request_run (__k : Nat) (aliases : (KayoMap String AliasDef)) (p : KorePattern) :
    KayoProg.run (__kayo_req_expand_once (ε := Empty) aliases p) (runFuel kayo_expand_once_step __k) = __kayo_fn_expand_once_fuel __k aliases p := by
  unfold KayoProg.run
  rw [expand_once_request_eval]
  cases __kayo_fn_expand_once_fuel __k aliases p <;> rfl


theorem param_casts_zero (params : (List String)) (p : KorePattern) :
    __kayo_fn_param_casts_fuel 0 params p = .timeout := rfl

theorem param_casts_raw_succ (__k : Nat) (params : (List String)) (p : KorePattern) :
    runFuel kayo_param_casts_step (__k + 1) (.call_param_casts params p) =
      tagOutcome kayo_param_castsOut.ret_param_casts (KayoProg.run (__kayo_body_param_casts params p) (runFuel kayo_param_casts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_param_casts params p) (runFuel kayo_param_casts_step __k) kayo_param_castsOut.ret_param_casts

theorem param_casts_succ (__k : Nat) (params : (List String)) (p : KorePattern) :
    __kayo_fn_param_casts_fuel (__k + 1) params p = KayoProg.run (__kayo_body_param_casts params p) (runFuel kayo_param_casts_step __k) := by
  unfold __kayo_fn_param_casts_fuel
  rw [param_casts_raw_succ]
  cases KayoProg.run (__kayo_body_param_casts params p) (runFuel kayo_param_casts_step __k) <;> rfl

theorem param_casts_dispatch (__k : Nat) (params : (List String)) (p : KorePattern) :
    runFuel kayo_param_casts_step __k (.call_param_casts params p) = tagOutcome kayo_param_castsOut.ret_param_casts (__kayo_fn_param_casts_fuel __k params p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [param_casts_raw_succ, param_casts_succ]

theorem param_casts_return_tag (__k : Nat) (params : (List String)) (p : KorePattern) (__out : kayo_param_castsOut)
    (__h : runFuel kayo_param_casts_step __k (.call_param_casts params p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_param_casts __v ∧ __kayo_fn_param_casts_fuel __k params p = .ok __v := by
  rw [param_casts_dispatch] at __h
  cases __r : __kayo_fn_param_casts_fuel __k params p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem param_casts_request_eval {ε : Type} (__k : Nat) (params : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_param_casts (ε := ε) params p) (runFuel kayo_param_casts_step __k) =
      match __kayo_fn_param_casts_fuel __k params p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_param_casts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, param_casts_dispatch]
  cases __kayo_fn_param_casts_fuel __k params p <;> rfl

theorem param_casts_request_run (__k : Nat) (params : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_param_casts (ε := Empty) params p) (runFuel kayo_param_casts_step __k) = __kayo_fn_param_casts_fuel __k params p := by
  unfold KayoProg.run
  rw [param_casts_request_eval]
  cases __kayo_fn_param_casts_fuel __k params p <;> rfl


end KayoSpec
