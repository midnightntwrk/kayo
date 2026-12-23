module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_grammar_prod_types_zero (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_prod_types_fuel 0 ds tok_tys nt_tys env = .timeout := rfl

theorem check_grammar_prod_types_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_prod_types_step (__k + 1) (.call_check_grammar_prod_types ds tok_tys nt_tys env) =
      tagOutcome kayo_check_grammar_prod_typesOut.ret_check_grammar_prod_types (KayoProg.run (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) kayo_check_grammar_prod_typesOut.ret_check_grammar_prod_types

theorem check_grammar_prod_types_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_prod_types_fuel (__k + 1) ds tok_tys nt_tys env = KayoProg.run (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) := by
  unfold __kayo_fn_check_grammar_prod_types_fuel
  rw [check_grammar_prod_types_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) <;> rfl

theorem check_grammar_prod_types_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_prod_types_step __k (.call_check_grammar_prod_types ds tok_tys nt_tys env) = tagOutcome kayo_check_grammar_prod_typesOut.ret_check_grammar_prod_types (__kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_prod_types_raw_succ, check_grammar_prod_types_succ]

theorem check_grammar_prod_types_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_grammar_prod_typesOut)
    (__h : runFuel kayo_check_grammar_prod_types_step __k (.call_check_grammar_prod_types ds tok_tys nt_tys env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_prod_types __v ∧ __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env = .ok __v := by
  rw [check_grammar_prod_types_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_prod_types_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_grammar_prod_types (ε := ε) ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) =
      match __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_prod_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_prod_types_dispatch]
  cases __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env <;> rfl

theorem check_grammar_prod_types_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_grammar_prod_types (ε := Empty) ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) = __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env := by
  unfold KayoProg.run
  rw [check_grammar_prod_types_request_eval]
  cases __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env <;> rfl


theorem try_ok_opt_block_zero (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel 0 b t = .timeout := rfl

theorem try_ok_opt_block_raw_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step (__k + 1) (.call_try_ok_opt_block b t) =
      tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) kayo_try_ok_opt_blockOut.ret_try_ok_opt_block

theorem try_ok_opt_block_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel (__k + 1) b t = KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) := by
  unfold __kayo_fn_try_ok_opt_block_fuel
  rw [try_ok_opt_block_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) <;> rfl

theorem try_ok_opt_block_dispatch (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (__kayo_fn_try_ok_opt_block_fuel __k b t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_opt_block_raw_succ, try_ok_opt_block_succ]

theorem try_ok_opt_block_return_tag (__k : Nat) (b : (Option KBlock)) (t : Bool) (__out : kayo_try_ok_opt_blockOut)
    (__h : runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_opt_block __v ∧ __kayo_fn_try_ok_opt_block_fuel __k b t = .ok __v := by
  rw [try_ok_opt_block_dispatch] at __h
  cases __r : __kayo_fn_try_ok_opt_block_fuel __k b t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_opt_block_request_eval {ε : Type} (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_opt_block (ε := ε) b t) (runFuel kayo_try_ok_opt_block_step __k) =
      match __kayo_fn_try_ok_opt_block_fuel __k b t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_opt_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_opt_block_dispatch]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl

theorem try_ok_opt_block_request_run (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_opt_block (ε := Empty) b t) (runFuel kayo_try_ok_opt_block_step __k) = __kayo_fn_try_ok_opt_block_fuel __k b t := by
  unfold KayoProg.run
  rw [try_ok_opt_block_request_eval]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl


theorem try_ok_state_expr_zero (se : KStateExpr) :
    __kayo_fn_try_ok_state_expr_fuel 0 se = .timeout := rfl

theorem try_ok_state_expr_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_try_ok_state_expr_step (__k + 1) (.call_try_ok_state_expr se) =
      tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_expr (KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k) kayo_try_ok_state_exprOut.ret_try_ok_state_expr

theorem try_ok_state_expr_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_try_ok_state_expr_fuel (__k + 1) se = KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k) := by
  unfold __kayo_fn_try_ok_state_expr_fuel
  rw [try_ok_state_expr_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k) <;> rfl

theorem try_ok_state_expr_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_expr se) = tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_expr (__kayo_fn_try_ok_state_expr_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_state_expr_raw_succ, try_ok_state_expr_succ]

theorem try_ok_state_expr_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_try_ok_state_exprOut)
    (__h : runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_expr se) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_state_expr __v ∧ __kayo_fn_try_ok_state_expr_fuel __k se = .ok __v := by
  rw [try_ok_state_expr_dispatch] at __h
  cases __r : __kayo_fn_try_ok_state_expr_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_state_expr_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_try_ok_state_expr (ε := ε) se) (runFuel kayo_try_ok_state_expr_step __k) =
      match __kayo_fn_try_ok_state_expr_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_state_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_state_expr_dispatch]
  cases __kayo_fn_try_ok_state_expr_fuel __k se <;> rfl

theorem try_ok_state_expr_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_try_ok_state_expr (ε := Empty) se) (runFuel kayo_try_ok_state_expr_step __k) = __kayo_fn_try_ok_state_expr_fuel __k se := by
  unfold KayoProg.run
  rw [try_ok_state_expr_request_eval]
  cases __kayo_fn_try_ok_state_expr_fuel __k se <;> rfl


theorem try_ok_state_arms_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_try_ok_state_arms_fuel 0 arms = .timeout := rfl

theorem try_ok_state_arms_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_try_ok_state_expr_step (__k + 1) (.call_try_ok_state_arms arms) =
      tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_arms (KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k) kayo_try_ok_state_exprOut.ret_try_ok_state_arms

theorem try_ok_state_arms_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_try_ok_state_arms_fuel (__k + 1) arms = KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k) := by
  unfold __kayo_fn_try_ok_state_arms_fuel
  rw [try_ok_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k) <;> rfl

theorem try_ok_state_arms_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_arms arms) = tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_arms (__kayo_fn_try_ok_state_arms_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_state_arms_raw_succ, try_ok_state_arms_succ]

theorem try_ok_state_arms_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_try_ok_state_exprOut)
    (__h : runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_arms arms) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_state_arms __v ∧ __kayo_fn_try_ok_state_arms_fuel __k arms = .ok __v := by
  rw [try_ok_state_arms_dispatch] at __h
  cases __r : __kayo_fn_try_ok_state_arms_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_state_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_try_ok_state_arms (ε := ε) arms) (runFuel kayo_try_ok_state_expr_step __k) =
      match __kayo_fn_try_ok_state_arms_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_state_arms_dispatch]
  cases __kayo_fn_try_ok_state_arms_fuel __k arms <;> rfl

theorem try_ok_state_arms_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_try_ok_state_arms (ε := Empty) arms) (runFuel kayo_try_ok_state_expr_step __k) = __kayo_fn_try_ok_state_arms_fuel __k arms := by
  unfold KayoProg.run
  rw [try_ok_state_arms_request_eval]
  cases __kayo_fn_try_ok_state_arms_fuel __k arms <;> rfl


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


end KayoSpec
