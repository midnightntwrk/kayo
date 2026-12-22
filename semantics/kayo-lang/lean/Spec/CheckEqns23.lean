module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem collect_token_group_types_zero (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    __kayo_fn_collect_token_group_types_fuel 0 g decls visiting acc = .timeout := rfl

theorem collect_token_group_types_raw_succ (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    runFuel kayo_collect_token_group_types_step (__k + 1) (.call_collect_token_group_types g decls visiting acc) =
      tagOutcome kayo_collect_token_group_typesOut.ret_collect_token_group_types (KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) kayo_collect_token_group_typesOut.ret_collect_token_group_types

theorem collect_token_group_types_succ (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    __kayo_fn_collect_token_group_types_fuel (__k + 1) g decls visiting acc = KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) := by
  unfold __kayo_fn_collect_token_group_types_fuel
  rw [collect_token_group_types_raw_succ]
  cases KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) <;> rfl

theorem collect_token_group_types_dispatch (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    runFuel kayo_collect_token_group_types_step __k (.call_collect_token_group_types g decls visiting acc) = tagOutcome kayo_collect_token_group_typesOut.ret_collect_token_group_types (__kayo_fn_collect_token_group_types_fuel __k g decls visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_token_group_types_raw_succ, collect_token_group_types_succ]

theorem collect_token_group_types_return_tag (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) (__out : kayo_collect_token_group_typesOut)
    (__h : runFuel kayo_collect_token_group_types_step __k (.call_collect_token_group_types g decls visiting acc) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_collect_token_group_types __v ∧ __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc = .ok __v := by
  rw [collect_token_group_types_dispatch] at __h
  cases __r : __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_token_group_types_request_eval {ε : Type} (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_collect_token_group_types (ε := ε) g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) =
      match __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_token_group_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_token_group_types_dispatch]
  cases __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rfl

theorem collect_token_group_types_request_run (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_collect_token_group_types (ε := Empty) g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) = __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc := by
  unfold KayoProg.run
  rw [collect_token_group_types_request_eval]
  cases __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rfl


theorem check_state_match_arms_parity_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel 0 arms = .timeout := rfl

theorem check_state_match_arms_parity_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_match_arms_parity_step (__k + 1) (.call_check_state_match_arms_parity arms) =
      tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_match_arms_parity (KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k) kayo_check_state_match_arms_parityOut.ret_check_state_match_arms_parity

theorem check_state_match_arms_parity_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel (__k + 1) arms = KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_state_match_arms_parity_fuel
  rw [check_state_match_arms_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_match_arms_parity_step __k) <;> rfl

theorem check_state_match_arms_parity_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_match_arms_parity arms) = tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_match_arms_parity (__kayo_fn_check_state_match_arms_parity_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_match_arms_parity_raw_succ, check_state_match_arms_parity_succ]

theorem check_state_match_arms_parity_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_check_state_match_arms_parityOut)
    (__h : runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_match_arms_parity arms) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_match_arms_parity __v ∧ __kayo_fn_check_state_match_arms_parity_fuel __k arms = .ok __v := by
  rw [check_state_match_arms_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_match_arms_parity_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_check_state_match_arms_parity (ε := ε) arms) (runFuel kayo_check_state_match_arms_parity_step __k) =
      match __kayo_fn_check_state_match_arms_parity_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_match_arms_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_match_arms_parity_dispatch]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl

theorem check_state_match_arms_parity_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_check_state_match_arms_parity (ε := Empty) arms) (runFuel kayo_check_state_match_arms_parity_step __k) = __kayo_fn_check_state_match_arms_parity_fuel __k arms := by
  unfold KayoProg.run
  rw [check_state_match_arms_parity_request_eval]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl


theorem check_state_expr_parity_zero (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel 0 se = .timeout := rfl

theorem check_state_expr_parity_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_match_arms_parity_step (__k + 1) (.call_check_state_expr_parity se) =
      tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_expr_parity (KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k) kayo_check_state_match_arms_parityOut.ret_check_state_expr_parity

theorem check_state_expr_parity_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel (__k + 1) se = KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k) := by
  unfold __kayo_fn_check_state_expr_parity_fuel
  rw [check_state_expr_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_match_arms_parity_step __k) <;> rfl

theorem check_state_expr_parity_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_expr_parity se) = tagOutcome kayo_check_state_match_arms_parityOut.ret_check_state_expr_parity (__kayo_fn_check_state_expr_parity_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_expr_parity_raw_succ, check_state_expr_parity_succ]

theorem check_state_expr_parity_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_check_state_match_arms_parityOut)
    (__h : runFuel kayo_check_state_match_arms_parity_step __k (.call_check_state_expr_parity se) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_expr_parity __v ∧ __kayo_fn_check_state_expr_parity_fuel __k se = .ok __v := by
  rw [check_state_expr_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_expr_parity_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_expr_parity_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_check_state_expr_parity (ε := ε) se) (runFuel kayo_check_state_match_arms_parity_step __k) =
      match __kayo_fn_check_state_expr_parity_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_expr_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_expr_parity_dispatch]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl

theorem check_state_expr_parity_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_check_state_expr_parity (ε := Empty) se) (runFuel kayo_check_state_match_arms_parity_step __k) = __kayo_fn_check_state_expr_parity_fuel __k se := by
  unfold KayoProg.run
  rw [check_state_expr_parity_request_eval]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl


theorem check_world2_zero (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel 0 todo env = .timeout := rfl

theorem check_world2_raw_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step (__k + 1) (.call_check_world2 todo env) =
      tagOutcome kayo_check_world2Out.ret_check_world2 (KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) kayo_check_world2Out.ret_check_world2

theorem check_world2_succ (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    __kayo_fn_check_world2_fuel (__k + 1) todo env = KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) := by
  unfold __kayo_fn_check_world2_fuel
  rw [check_world2_raw_succ]
  cases KayoProg.run (__kayo_body_check_world2 todo env) (runFuel kayo_check_world2_step __k) <;> rfl

theorem check_world2_dispatch (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = tagOutcome kayo_check_world2Out.ret_check_world2 (__kayo_fn_check_world2_fuel __k todo env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_world2_raw_succ, check_world2_succ]

theorem check_world2_return_tag (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) (__out : kayo_check_world2Out)
    (__h : runFuel kayo_check_world2_step __k (.call_check_world2 todo env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_world2 __v ∧ __kayo_fn_check_world2_fuel __k todo env = .ok __v := by
  rw [check_world2_dispatch] at __h
  cases __r : __kayo_fn_check_world2_fuel __k todo env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_world2_request_eval {ε : Type} (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_world2 (ε := ε) todo env) (runFuel kayo_check_world2_step __k) =
      match __kayo_fn_check_world2_fuel __k todo env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_world2 KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_world2_dispatch]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl

theorem check_world2_request_run (__k : Nat) (todo : (List (String × KTopItem))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_world2 (ε := Empty) todo env) (runFuel kayo_check_world2_step __k) = __kayo_fn_check_world2_fuel __k todo env := by
  unfold KayoProg.run
  rw [check_world2_request_eval]
  cases __kayo_fn_check_world2_fuel __k todo env <;> rfl


end KayoSpec
