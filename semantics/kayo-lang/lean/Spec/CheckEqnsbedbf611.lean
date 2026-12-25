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

theorem lambda_params_dup_zero (ps : (List KPat)) (seen : (KayoSet String)) :
    __kayo_fn_lambda_params_dup_fuel 0 ps seen = .timeout := rfl

theorem lambda_params_dup_raw_succ (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    runFuel kayo_lambda_params_dup_step (__k + 1) (.call_lambda_params_dup ps seen) =
      tagOutcome kayo_lambda_params_dupOut.ret_lambda_params_dup (KayoProg.run (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k) kayo_lambda_params_dupOut.ret_lambda_params_dup

theorem lambda_params_dup_succ (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    __kayo_fn_lambda_params_dup_fuel (__k + 1) ps seen = KayoProg.run (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k) := by
  unfold __kayo_fn_lambda_params_dup_fuel
  rw [lambda_params_dup_raw_succ]
  cases KayoProg.run (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k) <;> rfl

theorem lambda_params_dup_dispatch (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    runFuel kayo_lambda_params_dup_step __k (.call_lambda_params_dup ps seen) = tagOutcome kayo_lambda_params_dupOut.ret_lambda_params_dup (__kayo_fn_lambda_params_dup_fuel __k ps seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lambda_params_dup_raw_succ, lambda_params_dup_succ]

theorem lambda_params_dup_return_tag (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) (__out : kayo_lambda_params_dupOut)
    (__h : runFuel kayo_lambda_params_dup_step __k (.call_lambda_params_dup ps seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_lambda_params_dup __v ∧ __kayo_fn_lambda_params_dup_fuel __k ps seen = .ok __v := by
  rw [lambda_params_dup_dispatch] at __h
  cases __r : __kayo_fn_lambda_params_dup_fuel __k ps seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lambda_params_dup_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_lambda_params_dup (ε := ε) ps seen) (runFuel kayo_lambda_params_dup_step __k) =
      match __kayo_fn_lambda_params_dup_fuel __k ps seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lambda_params_dup KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lambda_params_dup_dispatch]
  cases __kayo_fn_lambda_params_dup_fuel __k ps seen <;> rfl

theorem lambda_params_dup_request_run (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_lambda_params_dup (ε := Empty) ps seen) (runFuel kayo_lambda_params_dup_step __k) = __kayo_fn_lambda_params_dup_fuel __k ps seen := by
  unfold KayoProg.run
  rw [lambda_params_dup_request_eval]
  cases __kayo_fn_lambda_params_dup_fuel __k ps seen <;> rfl


theorem v2_nat_differences_zero (t : KType) :
    __kayo_fn_v2_nat_differences_fuel 0 t = .timeout := rfl

theorem v2_nat_differences_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_differences_step (__k + 1) (.call_v2_nat_differences t) =
      tagOutcome kayo_v2_nat_differencesOut.ret_v2_nat_differences (KayoProg.run (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k) kayo_v2_nat_differencesOut.ret_v2_nat_differences

theorem v2_nat_differences_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_differences_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k) := by
  unfold __kayo_fn_v2_nat_differences_fuel
  rw [v2_nat_differences_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k) <;> rfl

theorem v2_nat_differences_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_differences_step __k (.call_v2_nat_differences t) = tagOutcome kayo_v2_nat_differencesOut.ret_v2_nat_differences (__kayo_fn_v2_nat_differences_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_differences_raw_succ, v2_nat_differences_succ]

theorem v2_nat_differences_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_differencesOut)
    (__h : runFuel kayo_v2_nat_differences_step __k (.call_v2_nat_differences t) = .ok __out) :
    ∃ __v : (List NatForm_m5check), __out = .ret_v2_nat_differences __v ∧ __kayo_fn_v2_nat_differences_fuel __k t = .ok __v := by
  rw [v2_nat_differences_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_differences_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_differences_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_differences (ε := ε) t) (runFuel kayo_v2_nat_differences_step __k) =
      match __kayo_fn_v2_nat_differences_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_differences KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_differences_dispatch]
  cases __kayo_fn_v2_nat_differences_fuel __k t <;> rfl

theorem v2_nat_differences_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_differences (ε := Empty) t) (runFuel kayo_v2_nat_differences_step __k) = __kayo_fn_v2_nat_differences_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_differences_request_eval]
  cases __kayo_fn_v2_nat_differences_fuel __k t <;> rfl


theorem v2_type_names_zero (t : KType) (acc : (KayoSet String)) :
    __kayo_fn_v2_type_names_fuel 0 t acc = .timeout := rfl

theorem v2_type_names_raw_succ (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    runFuel kayo_v2_type_names_step (__k + 1) (.call_v2_type_names t acc) =
      tagOutcome kayo_v2_type_namesOut.ret_v2_type_names (KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) kayo_v2_type_namesOut.ret_v2_type_names

theorem v2_type_names_succ (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    __kayo_fn_v2_type_names_fuel (__k + 1) t acc = KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) := by
  unfold __kayo_fn_v2_type_names_fuel
  rw [v2_type_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) <;> rfl

theorem v2_type_names_dispatch (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    runFuel kayo_v2_type_names_step __k (.call_v2_type_names t acc) = tagOutcome kayo_v2_type_namesOut.ret_v2_type_names (__kayo_fn_v2_type_names_fuel __k t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_type_names_raw_succ, v2_type_names_succ]

theorem v2_type_names_return_tag (__k : Nat) (t : KType) (acc : (KayoSet String)) (__out : kayo_v2_type_namesOut)
    (__h : runFuel kayo_v2_type_names_step __k (.call_v2_type_names t acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_type_names __v ∧ __kayo_fn_v2_type_names_fuel __k t acc = .ok __v := by
  rw [v2_type_names_dispatch] at __h
  cases __r : __kayo_fn_v2_type_names_fuel __k t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_type_names_request_eval {ε : Type} (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_type_names (ε := ε) t acc) (runFuel kayo_v2_type_names_step __k) =
      match __kayo_fn_v2_type_names_fuel __k t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_type_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_type_names_dispatch]
  cases __kayo_fn_v2_type_names_fuel __k t acc <;> rfl

theorem v2_type_names_request_run (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_type_names (ε := Empty) t acc) (runFuel kayo_v2_type_names_step __k) = __kayo_fn_v2_type_names_fuel __k t acc := by
  unfold KayoProg.run
  rw [v2_type_names_request_eval]
  cases __kayo_fn_v2_type_names_fuel __k t acc <;> rfl


end KayoSpec
