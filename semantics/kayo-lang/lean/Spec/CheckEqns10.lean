module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_builtin_type_arities_zero (ts : (List KType)) :
    __kayo_fn_check_builtin_type_arities_fuel 0 ts = .timeout := rfl

theorem check_builtin_type_arities_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_check_builtin_type_arities_step (__k + 1) (.call_check_builtin_type_arities ts) =
      tagOutcome kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities (KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities

theorem check_builtin_type_arities_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_check_builtin_type_arities_fuel (__k + 1) ts = KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) := by
  unfold __kayo_fn_check_builtin_type_arities_fuel
  rw [check_builtin_type_arities_raw_succ]
  cases KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) <;> rfl

theorem check_builtin_type_arities_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_check_builtin_type_arities_step __k (.call_check_builtin_type_arities ts) = tagOutcome kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities (__kayo_fn_check_builtin_type_arities_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_builtin_type_arities_raw_succ, check_builtin_type_arities_succ]

theorem check_builtin_type_arities_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_check_builtin_type_aritiesOut)
    (__h : runFuel kayo_check_builtin_type_arities_step __k (.call_check_builtin_type_arities ts) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_builtin_type_arities __v ∧ __kayo_fn_check_builtin_type_arities_fuel __k ts = .ok __v := by
  rw [check_builtin_type_arities_dispatch] at __h
  cases __r : __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_builtin_type_arities_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_check_builtin_type_arities (ε := ε) ts) (runFuel kayo_check_builtin_type_arities_step __k) =
      match __kayo_fn_check_builtin_type_arities_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_builtin_type_arities KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_builtin_type_arities_dispatch]
  cases __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rfl

theorem check_builtin_type_arities_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_check_builtin_type_arities (ε := Empty) ts) (runFuel kayo_check_builtin_type_arities_step __k) = __kayo_fn_check_builtin_type_arities_fuel __k ts := by
  unfold KayoProg.run
  rw [check_builtin_type_arities_request_eval]
  cases __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rfl


end KayoSpec
