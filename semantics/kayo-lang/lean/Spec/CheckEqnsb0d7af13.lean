module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_grammar_arg_types_zero (args : (List String)) (exp_tys : (List KType)) (caps : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_arg_types_fuel 0 args exp_tys caps env = .timeout := rfl

theorem check_grammar_arg_types_raw_succ (__k : Nat) (args : (List String)) (exp_tys : (List KType)) (caps : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_arg_types_step (__k + 1) (.call_check_grammar_arg_types args exp_tys caps env) =
      tagOutcome kayo_check_grammar_arg_typesOut.ret_check_grammar_arg_types (KayoProg.run (__kayo_body_check_grammar_arg_types args exp_tys caps env) (runFuel kayo_check_grammar_arg_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_arg_types args exp_tys caps env) (runFuel kayo_check_grammar_arg_types_step __k) kayo_check_grammar_arg_typesOut.ret_check_grammar_arg_types

theorem check_grammar_arg_types_succ (__k : Nat) (args : (List String)) (exp_tys : (List KType)) (caps : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_arg_types_fuel (__k + 1) args exp_tys caps env = KayoProg.run (__kayo_body_check_grammar_arg_types args exp_tys caps env) (runFuel kayo_check_grammar_arg_types_step __k) := by
  unfold __kayo_fn_check_grammar_arg_types_fuel
  rw [check_grammar_arg_types_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_arg_types args exp_tys caps env) (runFuel kayo_check_grammar_arg_types_step __k) <;> rfl

theorem check_grammar_arg_types_dispatch (__k : Nat) (args : (List String)) (exp_tys : (List KType)) (caps : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_arg_types_step __k (.call_check_grammar_arg_types args exp_tys caps env) = tagOutcome kayo_check_grammar_arg_typesOut.ret_check_grammar_arg_types (__kayo_fn_check_grammar_arg_types_fuel __k args exp_tys caps env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_arg_types_raw_succ, check_grammar_arg_types_succ]

theorem check_grammar_arg_types_return_tag (__k : Nat) (args : (List String)) (exp_tys : (List KType)) (caps : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_grammar_arg_typesOut)
    (__h : runFuel kayo_check_grammar_arg_types_step __k (.call_check_grammar_arg_types args exp_tys caps env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_arg_types __v ∧ __kayo_fn_check_grammar_arg_types_fuel __k args exp_tys caps env = .ok __v := by
  rw [check_grammar_arg_types_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_arg_types_fuel __k args exp_tys caps env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_arg_types_request_eval {ε : Type} (__k : Nat) (args : (List String)) (exp_tys : (List KType)) (caps : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_grammar_arg_types (ε := ε) args exp_tys caps env) (runFuel kayo_check_grammar_arg_types_step __k) =
      match __kayo_fn_check_grammar_arg_types_fuel __k args exp_tys caps env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_arg_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_arg_types_dispatch]
  cases __kayo_fn_check_grammar_arg_types_fuel __k args exp_tys caps env <;> rfl

theorem check_grammar_arg_types_request_run (__k : Nat) (args : (List String)) (exp_tys : (List KType)) (caps : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_grammar_arg_types (ε := Empty) args exp_tys caps env) (runFuel kayo_check_grammar_arg_types_step __k) = __kayo_fn_check_grammar_arg_types_fuel __k args exp_tys caps env := by
  unfold KayoProg.run
  rw [check_grammar_arg_types_request_eval]
  cases __kayo_fn_check_grammar_arg_types_fuel __k args exp_tys caps env <;> rfl


theorem v2_check_nats_zero (ts : (List KType)) :
    __kayo_fn_v2_check_nats_fuel 0 ts = .timeout := rfl

theorem v2_check_nats_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_v2_check_nats_step (__k + 1) (.call_v2_check_nats ts) =
      tagOutcome kayo_v2_check_natsOut.ret_v2_check_nats (KayoProg.run (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k) kayo_v2_check_natsOut.ret_v2_check_nats

theorem v2_check_nats_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_v2_check_nats_fuel (__k + 1) ts = KayoProg.run (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k) := by
  unfold __kayo_fn_v2_check_nats_fuel
  rw [v2_check_nats_raw_succ]
  cases KayoProg.run (__kayo_body_v2_check_nats ts) (runFuel kayo_v2_check_nats_step __k) <;> rfl

theorem v2_check_nats_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_v2_check_nats_step __k (.call_v2_check_nats ts) = tagOutcome kayo_v2_check_natsOut.ret_v2_check_nats (__kayo_fn_v2_check_nats_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_check_nats_raw_succ, v2_check_nats_succ]

theorem v2_check_nats_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_v2_check_natsOut)
    (__h : runFuel kayo_v2_check_nats_step __k (.call_v2_check_nats ts) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_check_nats __v ∧ __kayo_fn_v2_check_nats_fuel __k ts = .ok __v := by
  rw [v2_check_nats_dispatch] at __h
  cases __r : __kayo_fn_v2_check_nats_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_check_nats_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_v2_check_nats (ε := ε) ts) (runFuel kayo_v2_check_nats_step __k) =
      match __kayo_fn_v2_check_nats_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_check_nats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_check_nats_dispatch]
  cases __kayo_fn_v2_check_nats_fuel __k ts <;> rfl

theorem v2_check_nats_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_v2_check_nats (ε := Empty) ts) (runFuel kayo_v2_check_nats_step __k) = __kayo_fn_v2_check_nats_fuel __k ts := by
  unfold KayoProg.run
  rw [v2_check_nats_request_eval]
  cases __kayo_fn_v2_check_nats_fuel __k ts <;> rfl


theorem try_ok_refine_fields_zero (fs : (List KRefineField)) :
    __kayo_fn_try_ok_refine_fields_fuel 0 fs = .timeout := rfl

theorem try_ok_refine_fields_raw_succ (__k : Nat) (fs : (List KRefineField)) :
    runFuel kayo_try_ok_refine_fields_step (__k + 1) (.call_try_ok_refine_fields fs) =
      tagOutcome kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields (KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields

theorem try_ok_refine_fields_succ (__k : Nat) (fs : (List KRefineField)) :
    __kayo_fn_try_ok_refine_fields_fuel (__k + 1) fs = KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) := by
  unfold __kayo_fn_try_ok_refine_fields_fuel
  rw [try_ok_refine_fields_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_refine_fields fs) (runFuel kayo_try_ok_refine_fields_step __k) <;> rfl

theorem try_ok_refine_fields_dispatch (__k : Nat) (fs : (List KRefineField)) :
    runFuel kayo_try_ok_refine_fields_step __k (.call_try_ok_refine_fields fs) = tagOutcome kayo_try_ok_refine_fieldsOut.ret_try_ok_refine_fields (__kayo_fn_try_ok_refine_fields_fuel __k fs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_refine_fields_raw_succ, try_ok_refine_fields_succ]

theorem try_ok_refine_fields_return_tag (__k : Nat) (fs : (List KRefineField)) (__out : kayo_try_ok_refine_fieldsOut)
    (__h : runFuel kayo_try_ok_refine_fields_step __k (.call_try_ok_refine_fields fs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_refine_fields __v ∧ __kayo_fn_try_ok_refine_fields_fuel __k fs = .ok __v := by
  rw [try_ok_refine_fields_dispatch] at __h
  cases __r : __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_refine_fields_request_eval {ε : Type} (__k : Nat) (fs : (List KRefineField)) :
    KayoProg.eval (__kayo_req_try_ok_refine_fields (ε := ε) fs) (runFuel kayo_try_ok_refine_fields_step __k) =
      match __kayo_fn_try_ok_refine_fields_fuel __k fs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_refine_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_refine_fields_dispatch]
  cases __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rfl

theorem try_ok_refine_fields_request_run (__k : Nat) (fs : (List KRefineField)) :
    KayoProg.run (__kayo_req_try_ok_refine_fields (ε := Empty) fs) (runFuel kayo_try_ok_refine_fields_step __k) = __kayo_fn_try_ok_refine_fields_fuel __k fs := by
  unfold KayoProg.run
  rw [try_ok_refine_fields_request_eval]
  cases __kayo_fn_try_ok_refine_fields_fuel __k fs <;> rfl


end KayoSpec
