module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_ok_rule_body_zero (body : KRuleBody) :
    __kayo_fn_try_ok_rule_body_fuel 0 body = .timeout := rfl

theorem try_ok_rule_body_raw_succ (__k : Nat) (body : KRuleBody) :
    runFuel kayo_try_ok_rule_body_step (__k + 1) (.call_try_ok_rule_body body) =
      tagOutcome kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body (KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body

theorem try_ok_rule_body_succ (__k : Nat) (body : KRuleBody) :
    __kayo_fn_try_ok_rule_body_fuel (__k + 1) body = KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) := by
  unfold __kayo_fn_try_ok_rule_body_fuel
  rw [try_ok_rule_body_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) <;> rfl

theorem try_ok_rule_body_dispatch (__k : Nat) (body : KRuleBody) :
    runFuel kayo_try_ok_rule_body_step __k (.call_try_ok_rule_body body) = tagOutcome kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body (__kayo_fn_try_ok_rule_body_fuel __k body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_rule_body_raw_succ, try_ok_rule_body_succ]

theorem try_ok_rule_body_return_tag (__k : Nat) (body : KRuleBody) (__out : kayo_try_ok_rule_bodyOut)
    (__h : runFuel kayo_try_ok_rule_body_step __k (.call_try_ok_rule_body body) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_rule_body __v ∧ __kayo_fn_try_ok_rule_body_fuel __k body = .ok __v := by
  rw [try_ok_rule_body_dispatch] at __h
  cases __r : __kayo_fn_try_ok_rule_body_fuel __k body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_rule_body_request_eval {ε : Type} (__k : Nat) (body : KRuleBody) :
    KayoProg.eval (__kayo_req_try_ok_rule_body (ε := ε) body) (runFuel kayo_try_ok_rule_body_step __k) =
      match __kayo_fn_try_ok_rule_body_fuel __k body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_rule_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_rule_body_dispatch]
  cases __kayo_fn_try_ok_rule_body_fuel __k body <;> rfl

theorem try_ok_rule_body_request_run (__k : Nat) (body : KRuleBody) :
    KayoProg.run (__kayo_req_try_ok_rule_body (ε := Empty) body) (runFuel kayo_try_ok_rule_body_step __k) = __kayo_fn_try_ok_rule_body_fuel __k body := by
  unfold KayoProg.run
  rw [try_ok_rule_body_request_eval]
  cases __kayo_fn_try_ok_rule_body_fuel __k body <;> rfl


theorem v2_nat_open_zero (t : KType) :
    __kayo_fn_v2_nat_open_fuel 0 t = .timeout := rfl

theorem v2_nat_open_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_open_step (__k + 1) (.call_v2_nat_open t) =
      tagOutcome kayo_v2_nat_openOut.ret_v2_nat_open (KayoProg.run (__kayo_body_v2_nat_open t) (runFuel kayo_v2_nat_open_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_open t) (runFuel kayo_v2_nat_open_step __k) kayo_v2_nat_openOut.ret_v2_nat_open

theorem v2_nat_open_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_open_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_open t) (runFuel kayo_v2_nat_open_step __k) := by
  unfold __kayo_fn_v2_nat_open_fuel
  rw [v2_nat_open_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_open t) (runFuel kayo_v2_nat_open_step __k) <;> rfl

theorem v2_nat_open_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_open_step __k (.call_v2_nat_open t) = tagOutcome kayo_v2_nat_openOut.ret_v2_nat_open (__kayo_fn_v2_nat_open_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_open_raw_succ, v2_nat_open_succ]

theorem v2_nat_open_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_openOut)
    (__h : runFuel kayo_v2_nat_open_step __k (.call_v2_nat_open t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_nat_open __v ∧ __kayo_fn_v2_nat_open_fuel __k t = .ok __v := by
  rw [v2_nat_open_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_open_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_open_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_open (ε := ε) t) (runFuel kayo_v2_nat_open_step __k) =
      match __kayo_fn_v2_nat_open_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_open KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_open_dispatch]
  cases __kayo_fn_v2_nat_open_fuel __k t <;> rfl

theorem v2_nat_open_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_open (ε := Empty) t) (runFuel kayo_v2_nat_open_step __k) = __kayo_fn_v2_nat_open_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_open_request_eval]
  cases __kayo_fn_v2_nat_open_fuel __k t <;> rfl


theorem v2_state_expr_names_zero (se : KStateExpr) (acc : (KayoSet String)) :
    __kayo_fn_v2_state_expr_names_fuel 0 se acc = .timeout := rfl

theorem v2_state_expr_names_raw_succ (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    runFuel kayo_v2_state_expr_names_step (__k + 1) (.call_v2_state_expr_names se acc) =
      tagOutcome kayo_v2_state_expr_namesOut.ret_v2_state_expr_names (KayoProg.run (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k) kayo_v2_state_expr_namesOut.ret_v2_state_expr_names

theorem v2_state_expr_names_succ (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    __kayo_fn_v2_state_expr_names_fuel (__k + 1) se acc = KayoProg.run (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k) := by
  unfold __kayo_fn_v2_state_expr_names_fuel
  rw [v2_state_expr_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k) <;> rfl

theorem v2_state_expr_names_dispatch (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    runFuel kayo_v2_state_expr_names_step __k (.call_v2_state_expr_names se acc) = tagOutcome kayo_v2_state_expr_namesOut.ret_v2_state_expr_names (__kayo_fn_v2_state_expr_names_fuel __k se acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_state_expr_names_raw_succ, v2_state_expr_names_succ]

theorem v2_state_expr_names_return_tag (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) (__out : kayo_v2_state_expr_namesOut)
    (__h : runFuel kayo_v2_state_expr_names_step __k (.call_v2_state_expr_names se acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_state_expr_names __v ∧ __kayo_fn_v2_state_expr_names_fuel __k se acc = .ok __v := by
  rw [v2_state_expr_names_dispatch] at __h
  cases __r : __kayo_fn_v2_state_expr_names_fuel __k se acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_state_expr_names_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_state_expr_names (ε := ε) se acc) (runFuel kayo_v2_state_expr_names_step __k) =
      match __kayo_fn_v2_state_expr_names_fuel __k se acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_state_expr_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_state_expr_names_dispatch]
  cases __kayo_fn_v2_state_expr_names_fuel __k se acc <;> rfl

theorem v2_state_expr_names_request_run (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_state_expr_names (ε := Empty) se acc) (runFuel kayo_v2_state_expr_names_step __k) = __kayo_fn_v2_state_expr_names_fuel __k se acc := by
  unfold KayoProg.run
  rw [v2_state_expr_names_request_eval]
  cases __kayo_fn_v2_state_expr_names_fuel __k se acc <;> rfl


theorem collect_grammar_check_ctx_zero (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    __kayo_fn_collect_grammar_check_ctx_fuel 0 ds ctx = .timeout := rfl

theorem collect_grammar_check_ctx_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    runFuel kayo_collect_grammar_check_ctx_step (__k + 1) (.call_collect_grammar_check_ctx ds ctx) =
      tagOutcome kayo_collect_grammar_check_ctxOut.ret_collect_grammar_check_ctx (KayoProg.run (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) kayo_collect_grammar_check_ctxOut.ret_collect_grammar_check_ctx

theorem collect_grammar_check_ctx_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    __kayo_fn_collect_grammar_check_ctx_fuel (__k + 1) ds ctx = KayoProg.run (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) := by
  unfold __kayo_fn_collect_grammar_check_ctx_fuel
  rw [collect_grammar_check_ctx_raw_succ]
  cases KayoProg.run (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) <;> rfl

theorem collect_grammar_check_ctx_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    runFuel kayo_collect_grammar_check_ctx_step __k (.call_collect_grammar_check_ctx ds ctx) = tagOutcome kayo_collect_grammar_check_ctxOut.ret_collect_grammar_check_ctx (__kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_grammar_check_ctx_raw_succ, collect_grammar_check_ctx_succ]

theorem collect_grammar_check_ctx_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) (__out : kayo_collect_grammar_check_ctxOut)
    (__h : runFuel kayo_collect_grammar_check_ctx_step __k (.call_collect_grammar_check_ctx ds ctx) = .ok __out) :
    ∃ __v : GrammarCheckCtx, __out = .ret_collect_grammar_check_ctx __v ∧ __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx = .ok __v := by
  rw [collect_grammar_check_ctx_dispatch] at __h
  cases __r : __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_grammar_check_ctx_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    KayoProg.eval (__kayo_req_collect_grammar_check_ctx (ε := ε) ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) =
      match __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_grammar_check_ctx KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_grammar_check_ctx_dispatch]
  cases __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx <;> rfl

theorem collect_grammar_check_ctx_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    KayoProg.run (__kayo_req_collect_grammar_check_ctx (ε := Empty) ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) = __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx := by
  unfold KayoProg.run
  rw [collect_grammar_check_ctx_request_eval]
  cases __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx <;> rfl


end KayoSpec
