module
public import Spec.Facts

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fc_all_vars_zero (p : KorePattern) (acc : (List KoreSort)) :
    __kayo_fn_fc_all_vars_fuel 0 p acc = .timeout := rfl

theorem fc_all_vars_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KoreSort)) :
    runFuel kayo_fc_all_vars_step (__k + 1) (.call_fc_all_vars p acc) =
      tagOutcome kayo_fc_all_varsOut.ret_fc_all_vars (KayoProg.run (__kayo_body_fc_all_vars p acc) (runFuel kayo_fc_all_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_all_vars p acc) (runFuel kayo_fc_all_vars_step __k) kayo_fc_all_varsOut.ret_fc_all_vars

theorem fc_all_vars_succ (__k : Nat) (p : KorePattern) (acc : (List KoreSort)) :
    __kayo_fn_fc_all_vars_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_fc_all_vars p acc) (runFuel kayo_fc_all_vars_step __k) := by
  unfold __kayo_fn_fc_all_vars_fuel
  rw [fc_all_vars_raw_succ]
  cases KayoProg.run (__kayo_body_fc_all_vars p acc) (runFuel kayo_fc_all_vars_step __k) <;> rfl

theorem fc_all_vars_dispatch (__k : Nat) (p : KorePattern) (acc : (List KoreSort)) :
    runFuel kayo_fc_all_vars_step __k (.call_fc_all_vars p acc) = tagOutcome kayo_fc_all_varsOut.ret_fc_all_vars (__kayo_fn_fc_all_vars_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_all_vars_raw_succ, fc_all_vars_succ]

theorem fc_all_vars_return_tag (__k : Nat) (p : KorePattern) (acc : (List KoreSort)) (__out : kayo_fc_all_varsOut)
    (__h : runFuel kayo_fc_all_vars_step __k (.call_fc_all_vars p acc) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_fc_all_vars __v ∧ __kayo_fn_fc_all_vars_fuel __k p acc = .ok __v := by
  rw [fc_all_vars_dispatch] at __h
  cases __r : __kayo_fn_fc_all_vars_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_all_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KoreSort)) :
    KayoProg.eval (__kayo_req_fc_all_vars (ε := ε) p acc) (runFuel kayo_fc_all_vars_step __k) =
      match __kayo_fn_fc_all_vars_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_all_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_all_vars_dispatch]
  cases __kayo_fn_fc_all_vars_fuel __k p acc <;> rfl

theorem fc_all_vars_request_run (__k : Nat) (p : KorePattern) (acc : (List KoreSort)) :
    KayoProg.run (__kayo_req_fc_all_vars (ε := Empty) p acc) (runFuel kayo_fc_all_vars_step __k) = __kayo_fn_fc_all_vars_fuel __k p acc := by
  unfold KayoProg.run
  rw [fc_all_vars_request_eval]
  cases __kayo_fn_fc_all_vars_fuel __k p acc <;> rfl


end KayoSpec
