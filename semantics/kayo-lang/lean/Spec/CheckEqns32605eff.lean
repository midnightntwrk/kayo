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

theorem inferred_params_zero (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_inferred_params_fuel 0 ps ts env locals = .timeout := rfl

theorem inferred_params_raw_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_inferred_params_step (__k + 1) (.call_inferred_params ps ts env locals) =
      tagOutcome kayo_inferred_paramsOut.ret_inferred_params (KayoProg.run (__kayo_body_inferred_params ps ts env locals) (runFuel kayo_inferred_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inferred_params ps ts env locals) (runFuel kayo_inferred_params_step __k) kayo_inferred_paramsOut.ret_inferred_params

theorem inferred_params_succ (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    __kayo_fn_inferred_params_fuel (__k + 1) ps ts env locals = KayoProg.run (__kayo_body_inferred_params ps ts env locals) (runFuel kayo_inferred_params_step __k) := by
  unfold __kayo_fn_inferred_params_fuel
  rw [inferred_params_raw_succ]
  cases KayoProg.run (__kayo_body_inferred_params ps ts env locals) (runFuel kayo_inferred_params_step __k) <;> rfl

theorem inferred_params_dispatch (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    runFuel kayo_inferred_params_step __k (.call_inferred_params ps ts env locals) = tagOutcome kayo_inferred_paramsOut.ret_inferred_params (__kayo_fn_inferred_params_fuel __k ps ts env locals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inferred_params_raw_succ, inferred_params_succ]

theorem inferred_params_return_tag (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) (__out : kayo_inferred_paramsOut)
    (__h : runFuel kayo_inferred_params_step __k (.call_inferred_params ps ts env locals) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_inferred_params __v ∧ __kayo_fn_inferred_params_fuel __k ps ts env locals = .ok __v := by
  rw [inferred_params_dispatch] at __h
  cases __r : __kayo_fn_inferred_params_fuel __k ps ts env locals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inferred_params_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_inferred_params (ε := ε) ps ts env locals) (runFuel kayo_inferred_params_step __k) =
      match __kayo_fn_inferred_params_fuel __k ps ts env locals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inferred_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inferred_params_dispatch]
  cases __kayo_fn_inferred_params_fuel __k ps ts env locals <;> rfl

theorem inferred_params_request_run (__k : Nat) (ps : (List KPat)) (ts : (List KType)) (env : CheckEnv) (locals : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_inferred_params (ε := Empty) ps ts env locals) (runFuel kayo_inferred_params_step __k) = __kayo_fn_inferred_params_fuel __k ps ts env locals := by
  unfold KayoProg.run
  rw [inferred_params_request_eval]
  cases __kayo_fn_inferred_params_fuel __k ps ts env locals <;> rfl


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


theorem substitute_open_zero (t : KType) (solved : (KayoMap String KType)) :
    __kayo_fn_substitute_open_fuel 0 t solved = .timeout := rfl

theorem substitute_open_raw_succ (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    runFuel kayo_substitute_open_step (__k + 1) (.call_substitute_open t solved) =
      tagOutcome kayo_substitute_openOut.ret_substitute_open (KayoProg.run (__kayo_body_substitute_open t solved) (runFuel kayo_substitute_open_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_open t solved) (runFuel kayo_substitute_open_step __k) kayo_substitute_openOut.ret_substitute_open

theorem substitute_open_succ (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    __kayo_fn_substitute_open_fuel (__k + 1) t solved = KayoProg.run (__kayo_body_substitute_open t solved) (runFuel kayo_substitute_open_step __k) := by
  unfold __kayo_fn_substitute_open_fuel
  rw [substitute_open_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_open t solved) (runFuel kayo_substitute_open_step __k) <;> rfl

theorem substitute_open_dispatch (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    runFuel kayo_substitute_open_step __k (.call_substitute_open t solved) = tagOutcome kayo_substitute_openOut.ret_substitute_open (__kayo_fn_substitute_open_fuel __k t solved) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_open_raw_succ, substitute_open_succ]

theorem substitute_open_return_tag (__k : Nat) (t : KType) (solved : (KayoMap String KType)) (__out : kayo_substitute_openOut)
    (__h : runFuel kayo_substitute_open_step __k (.call_substitute_open t solved) = .ok __out) :
    ∃ __v : KType, __out = .ret_substitute_open __v ∧ __kayo_fn_substitute_open_fuel __k t solved = .ok __v := by
  rw [substitute_open_dispatch] at __h
  cases __r : __kayo_fn_substitute_open_fuel __k t solved <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_open_request_eval {ε : Type} (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_open (ε := ε) t solved) (runFuel kayo_substitute_open_step __k) =
      match __kayo_fn_substitute_open_fuel __k t solved with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_open KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_open_dispatch]
  cases __kayo_fn_substitute_open_fuel __k t solved <;> rfl

theorem substitute_open_request_run (__k : Nat) (t : KType) (solved : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_open (ε := Empty) t solved) (runFuel kayo_substitute_open_step __k) = __kayo_fn_substitute_open_fuel __k t solved := by
  unfold KayoProg.run
  rw [substitute_open_request_eval]
  cases __kayo_fn_substitute_open_fuel __k t solved <;> rfl


end KayoSpec
