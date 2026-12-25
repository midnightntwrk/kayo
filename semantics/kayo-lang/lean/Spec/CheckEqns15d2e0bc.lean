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

theorem v2_block_names_zero (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_block_names_fuel 0 b bound acc = .timeout := rfl

theorem v2_block_names_raw_succ (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step (__k + 1) (.call_v2_block_names b bound acc) =
      tagOutcome kayo_v2_block_namesOut.ret_v2_block_names (KayoProg.run (__kayo_body_v2_block_names b bound acc) (runFuel kayo_v2_block_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_block_names b bound acc) (runFuel kayo_v2_block_names_step __k) kayo_v2_block_namesOut.ret_v2_block_names

theorem v2_block_names_succ (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_block_names_fuel (__k + 1) b bound acc = KayoProg.run (__kayo_body_v2_block_names b bound acc) (runFuel kayo_v2_block_names_step __k) := by
  unfold __kayo_fn_v2_block_names_fuel
  rw [v2_block_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_block_names b bound acc) (runFuel kayo_v2_block_names_step __k) <;> rfl

theorem v2_block_names_dispatch (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step __k (.call_v2_block_names b bound acc) = tagOutcome kayo_v2_block_namesOut.ret_v2_block_names (__kayo_fn_v2_block_names_fuel __k b bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_block_names_raw_succ, v2_block_names_succ]

theorem v2_block_names_return_tag (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) (__out : kayo_v2_block_namesOut)
    (__h : runFuel kayo_v2_block_names_step __k (.call_v2_block_names b bound acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_block_names __v ∧ __kayo_fn_v2_block_names_fuel __k b bound acc = .ok __v := by
  rw [v2_block_names_dispatch] at __h
  cases __r : __kayo_fn_v2_block_names_fuel __k b bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_block_names_request_eval {ε : Type} (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_block_names (ε := ε) b bound acc) (runFuel kayo_v2_block_names_step __k) =
      match __kayo_fn_v2_block_names_fuel __k b bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_block_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_block_names_dispatch]
  cases __kayo_fn_v2_block_names_fuel __k b bound acc <;> rfl

theorem v2_block_names_request_run (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_block_names (ε := Empty) b bound acc) (runFuel kayo_v2_block_names_step __k) = __kayo_fn_v2_block_names_fuel __k b bound acc := by
  unfold KayoProg.run
  rw [v2_block_names_request_eval]
  cases __kayo_fn_v2_block_names_fuel __k b bound acc <;> rfl


theorem v2_block_scope_zero (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_block_scope_fuel 0 b bound acc = .timeout := rfl

theorem v2_block_scope_raw_succ (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step (__k + 1) (.call_v2_block_scope b bound acc) =
      tagOutcome kayo_v2_block_namesOut.ret_v2_block_scope (KayoProg.run (__kayo_body_v2_block_scope b bound acc) (runFuel kayo_v2_block_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_block_scope b bound acc) (runFuel kayo_v2_block_names_step __k) kayo_v2_block_namesOut.ret_v2_block_scope

theorem v2_block_scope_succ (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_block_scope_fuel (__k + 1) b bound acc = KayoProg.run (__kayo_body_v2_block_scope b bound acc) (runFuel kayo_v2_block_names_step __k) := by
  unfold __kayo_fn_v2_block_scope_fuel
  rw [v2_block_scope_raw_succ]
  cases KayoProg.run (__kayo_body_v2_block_scope b bound acc) (runFuel kayo_v2_block_names_step __k) <;> rfl

theorem v2_block_scope_dispatch (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step __k (.call_v2_block_scope b bound acc) = tagOutcome kayo_v2_block_namesOut.ret_v2_block_scope (__kayo_fn_v2_block_scope_fuel __k b bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_block_scope_raw_succ, v2_block_scope_succ]

theorem v2_block_scope_return_tag (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) (__out : kayo_v2_block_namesOut)
    (__h : runFuel kayo_v2_block_names_step __k (.call_v2_block_scope b bound acc) = .ok __out) :
    ∃ __v : ((KayoSet String) × (KayoSet String)), __out = .ret_v2_block_scope __v ∧ __kayo_fn_v2_block_scope_fuel __k b bound acc = .ok __v := by
  rw [v2_block_scope_dispatch] at __h
  cases __r : __kayo_fn_v2_block_scope_fuel __k b bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_block_scope_request_eval {ε : Type} (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_block_scope (ε := ε) b bound acc) (runFuel kayo_v2_block_names_step __k) =
      match __kayo_fn_v2_block_scope_fuel __k b bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_block_scope KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_block_scope_dispatch]
  cases __kayo_fn_v2_block_scope_fuel __k b bound acc <;> rfl

theorem v2_block_scope_request_run (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_block_scope (ε := Empty) b bound acc) (runFuel kayo_v2_block_names_step __k) = __kayo_fn_v2_block_scope_fuel __k b bound acc := by
  unfold KayoProg.run
  rw [v2_block_scope_request_eval]
  cases __kayo_fn_v2_block_scope_fuel __k b bound acc <;> rfl


theorem v2_expr_names_zero (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_expr_names_fuel 0 e bound acc = .timeout := rfl

theorem v2_expr_names_raw_succ (__k : Nat) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step (__k + 1) (.call_v2_expr_names e bound acc) =
      tagOutcome kayo_v2_block_namesOut.ret_v2_expr_names (KayoProg.run (__kayo_body_v2_expr_names e bound acc) (runFuel kayo_v2_block_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_expr_names e bound acc) (runFuel kayo_v2_block_names_step __k) kayo_v2_block_namesOut.ret_v2_expr_names

theorem v2_expr_names_succ (__k : Nat) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_expr_names_fuel (__k + 1) e bound acc = KayoProg.run (__kayo_body_v2_expr_names e bound acc) (runFuel kayo_v2_block_names_step __k) := by
  unfold __kayo_fn_v2_expr_names_fuel
  rw [v2_expr_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_expr_names e bound acc) (runFuel kayo_v2_block_names_step __k) <;> rfl

theorem v2_expr_names_dispatch (__k : Nat) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step __k (.call_v2_expr_names e bound acc) = tagOutcome kayo_v2_block_namesOut.ret_v2_expr_names (__kayo_fn_v2_expr_names_fuel __k e bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_expr_names_raw_succ, v2_expr_names_succ]

theorem v2_expr_names_return_tag (__k : Nat) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) (__out : kayo_v2_block_namesOut)
    (__h : runFuel kayo_v2_block_names_step __k (.call_v2_expr_names e bound acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_expr_names __v ∧ __kayo_fn_v2_expr_names_fuel __k e bound acc = .ok __v := by
  rw [v2_expr_names_dispatch] at __h
  cases __r : __kayo_fn_v2_expr_names_fuel __k e bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_expr_names_request_eval {ε : Type} (__k : Nat) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_expr_names (ε := ε) e bound acc) (runFuel kayo_v2_block_names_step __k) =
      match __kayo_fn_v2_expr_names_fuel __k e bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_expr_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_expr_names_dispatch]
  cases __kayo_fn_v2_expr_names_fuel __k e bound acc <;> rfl

theorem v2_expr_names_request_run (__k : Nat) (e : KExpr) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_expr_names (ε := Empty) e bound acc) (runFuel kayo_v2_block_names_step __k) = __kayo_fn_v2_expr_names_fuel __k e bound acc := by
  unfold KayoProg.run
  rw [v2_expr_names_request_eval]
  cases __kayo_fn_v2_expr_names_fuel __k e bound acc <;> rfl


theorem v2_exprs_names_zero (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_exprs_names_fuel 0 es bound acc = .timeout := rfl

theorem v2_exprs_names_raw_succ (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step (__k + 1) (.call_v2_exprs_names es bound acc) =
      tagOutcome kayo_v2_block_namesOut.ret_v2_exprs_names (KayoProg.run (__kayo_body_v2_exprs_names es bound acc) (runFuel kayo_v2_block_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_exprs_names es bound acc) (runFuel kayo_v2_block_names_step __k) kayo_v2_block_namesOut.ret_v2_exprs_names

theorem v2_exprs_names_succ (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_exprs_names_fuel (__k + 1) es bound acc = KayoProg.run (__kayo_body_v2_exprs_names es bound acc) (runFuel kayo_v2_block_names_step __k) := by
  unfold __kayo_fn_v2_exprs_names_fuel
  rw [v2_exprs_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_exprs_names es bound acc) (runFuel kayo_v2_block_names_step __k) <;> rfl

theorem v2_exprs_names_dispatch (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step __k (.call_v2_exprs_names es bound acc) = tagOutcome kayo_v2_block_namesOut.ret_v2_exprs_names (__kayo_fn_v2_exprs_names_fuel __k es bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_exprs_names_raw_succ, v2_exprs_names_succ]

theorem v2_exprs_names_return_tag (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) (__out : kayo_v2_block_namesOut)
    (__h : runFuel kayo_v2_block_names_step __k (.call_v2_exprs_names es bound acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_exprs_names __v ∧ __kayo_fn_v2_exprs_names_fuel __k es bound acc = .ok __v := by
  rw [v2_exprs_names_dispatch] at __h
  cases __r : __kayo_fn_v2_exprs_names_fuel __k es bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_exprs_names_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_exprs_names (ε := ε) es bound acc) (runFuel kayo_v2_block_names_step __k) =
      match __kayo_fn_v2_exprs_names_fuel __k es bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_exprs_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_exprs_names_dispatch]
  cases __kayo_fn_v2_exprs_names_fuel __k es bound acc <;> rfl

theorem v2_exprs_names_request_run (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_exprs_names (ε := Empty) es bound acc) (runFuel kayo_v2_block_names_step __k) = __kayo_fn_v2_exprs_names_fuel __k es bound acc := by
  unfold KayoProg.run
  rw [v2_exprs_names_request_eval]
  cases __kayo_fn_v2_exprs_names_fuel __k es bound acc <;> rfl


theorem v2_inits_names_zero (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_inits_names_fuel 0 fs bound acc = .timeout := rfl

theorem v2_inits_names_raw_succ (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step (__k + 1) (.call_v2_inits_names fs bound acc) =
      tagOutcome kayo_v2_block_namesOut.ret_v2_inits_names (KayoProg.run (__kayo_body_v2_inits_names fs bound acc) (runFuel kayo_v2_block_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_inits_names fs bound acc) (runFuel kayo_v2_block_names_step __k) kayo_v2_block_namesOut.ret_v2_inits_names

theorem v2_inits_names_succ (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_inits_names_fuel (__k + 1) fs bound acc = KayoProg.run (__kayo_body_v2_inits_names fs bound acc) (runFuel kayo_v2_block_names_step __k) := by
  unfold __kayo_fn_v2_inits_names_fuel
  rw [v2_inits_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_inits_names fs bound acc) (runFuel kayo_v2_block_names_step __k) <;> rfl

theorem v2_inits_names_dispatch (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_block_names_step __k (.call_v2_inits_names fs bound acc) = tagOutcome kayo_v2_block_namesOut.ret_v2_inits_names (__kayo_fn_v2_inits_names_fuel __k fs bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_inits_names_raw_succ, v2_inits_names_succ]

theorem v2_inits_names_return_tag (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) (__out : kayo_v2_block_namesOut)
    (__h : runFuel kayo_v2_block_names_step __k (.call_v2_inits_names fs bound acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_inits_names __v ∧ __kayo_fn_v2_inits_names_fuel __k fs bound acc = .ok __v := by
  rw [v2_inits_names_dispatch] at __h
  cases __r : __kayo_fn_v2_inits_names_fuel __k fs bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_inits_names_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_inits_names (ε := ε) fs bound acc) (runFuel kayo_v2_block_names_step __k) =
      match __kayo_fn_v2_inits_names_fuel __k fs bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_inits_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_inits_names_dispatch]
  cases __kayo_fn_v2_inits_names_fuel __k fs bound acc <;> rfl

theorem v2_inits_names_request_run (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_inits_names (ε := Empty) fs bound acc) (runFuel kayo_v2_block_names_step __k) = __kayo_fn_v2_inits_names_fuel __k fs bound acc := by
  unfold KayoProg.run
  rw [v2_inits_names_request_eval]
  cases __kayo_fn_v2_inits_names_fuel __k fs bound acc <;> rfl


end KayoSpec
