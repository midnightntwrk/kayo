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

theorem check_field_borrow_expr_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel 0 e env var_tys = .timeout := rfl

theorem check_field_borrow_expr_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step (__k + 1) (.call_check_field_borrow_expr e env var_tys) =
      tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_expr (KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) kayo_check_field_borrow_exprOut.ret_check_field_borrow_expr

theorem check_field_borrow_expr_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_expr_fuel (__k + 1) e env var_tys = KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) := by
  unfold __kayo_fn_check_field_borrow_expr_fuel
  rw [check_field_borrow_expr_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_expr e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) <;> rfl

theorem check_field_borrow_expr_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_expr e env var_tys) = tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_expr (__kayo_fn_check_field_borrow_expr_fuel __k e env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_expr_raw_succ, check_field_borrow_expr_succ]

theorem check_field_borrow_expr_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_exprOut)
    (__h : runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_expr e env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_expr __v ∧ __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys = .ok __v := by
  rw [check_field_borrow_expr_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_expr (ε := ε) e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) =
      match __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_expr_dispatch]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl

theorem check_field_borrow_expr_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_expr (ε := Empty) e env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) = __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_expr_request_eval]
  cases __kayo_fn_check_field_borrow_expr_fuel __k e env var_tys <;> rfl


theorem check_field_borrow_inits_zero (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel 0 fs env var_tys = .timeout := rfl

theorem check_field_borrow_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step (__k + 1) (.call_check_field_borrow_inits fs env var_tys) =
      tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_inits (KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) kayo_check_field_borrow_exprOut.ret_check_field_borrow_inits

theorem check_field_borrow_inits_succ (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_inits_fuel (__k + 1) fs env var_tys = KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) := by
  unfold __kayo_fn_check_field_borrow_inits_fuel
  rw [check_field_borrow_inits_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_inits fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) <;> rfl

theorem check_field_borrow_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_inits fs env var_tys) = tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_inits (__kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_inits_raw_succ, check_field_borrow_inits_succ]

theorem check_field_borrow_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_exprOut)
    (__h : runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_inits fs env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_inits __v ∧ __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys = .ok __v := by
  rw [check_field_borrow_inits_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_inits (ε := ε) fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) =
      match __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_inits_dispatch]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl

theorem check_field_borrow_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_inits (ε := Empty) fs env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) = __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_inits_request_eval]
  cases __kayo_fn_check_field_borrow_inits_fuel __k fs env var_tys <;> rfl


theorem check_field_borrow_list_zero (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel 0 es env var_tys = .timeout := rfl

theorem check_field_borrow_list_raw_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step (__k + 1) (.call_check_field_borrow_list es env var_tys) =
      tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_list (KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) kayo_check_field_borrow_exprOut.ret_check_field_borrow_list

theorem check_field_borrow_list_succ (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    __kayo_fn_check_field_borrow_list_fuel (__k + 1) es env var_tys = KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) := by
  unfold __kayo_fn_check_field_borrow_list_fuel
  rw [check_field_borrow_list_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_borrow_list es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) <;> rfl

theorem check_field_borrow_list_dispatch (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_list es env var_tys) = tagOutcome kayo_check_field_borrow_exprOut.ret_check_field_borrow_list (__kayo_fn_check_field_borrow_list_fuel __k es env var_tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_borrow_list_raw_succ, check_field_borrow_list_succ]

theorem check_field_borrow_list_return_tag (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) (__out : kayo_check_field_borrow_exprOut)
    (__h : runFuel kayo_check_field_borrow_expr_step __k (.call_check_field_borrow_list es env var_tys) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_borrow_list __v ∧ __kayo_fn_check_field_borrow_list_fuel __k es env var_tys = .ok __v := by
  rw [check_field_borrow_list_dispatch] at __h
  cases __r : __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_borrow_list_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_check_field_borrow_list (ε := ε) es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) =
      match __kayo_fn_check_field_borrow_list_fuel __k es env var_tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_borrow_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_borrow_list_dispatch]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl

theorem check_field_borrow_list_request_run (__k : Nat) (es : (List KExpr)) (env : CheckEnv) (var_tys : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_check_field_borrow_list (ε := Empty) es env var_tys) (runFuel kayo_check_field_borrow_expr_step __k) = __kayo_fn_check_field_borrow_list_fuel __k es env var_tys := by
  unfold KayoProg.run
  rw [check_field_borrow_list_request_eval]
  cases __kayo_fn_check_field_borrow_list_fuel __k es env var_tys <;> rfl


theorem desugar_rule_body_pipes_zero (body : KRuleBody) (cs : NatScope) :
    __kayo_fn_desugar_rule_body_pipes_fuel 0 body cs = .timeout := rfl

theorem desugar_rule_body_pipes_raw_succ (__k : Nat) (body : KRuleBody) (cs : NatScope) :
    runFuel kayo_desugar_rule_body_pipes_step (__k + 1) (.call_desugar_rule_body_pipes body cs) =
      tagOutcome kayo_desugar_rule_body_pipesOut.ret_desugar_rule_body_pipes (KayoProg.run (__kayo_body_desugar_rule_body_pipes body cs) (runFuel kayo_desugar_rule_body_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_rule_body_pipes body cs) (runFuel kayo_desugar_rule_body_pipes_step __k) kayo_desugar_rule_body_pipesOut.ret_desugar_rule_body_pipes

theorem desugar_rule_body_pipes_succ (__k : Nat) (body : KRuleBody) (cs : NatScope) :
    __kayo_fn_desugar_rule_body_pipes_fuel (__k + 1) body cs = KayoProg.run (__kayo_body_desugar_rule_body_pipes body cs) (runFuel kayo_desugar_rule_body_pipes_step __k) := by
  unfold __kayo_fn_desugar_rule_body_pipes_fuel
  rw [desugar_rule_body_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_rule_body_pipes body cs) (runFuel kayo_desugar_rule_body_pipes_step __k) <;> rfl

theorem desugar_rule_body_pipes_dispatch (__k : Nat) (body : KRuleBody) (cs : NatScope) :
    runFuel kayo_desugar_rule_body_pipes_step __k (.call_desugar_rule_body_pipes body cs) = tagOutcome kayo_desugar_rule_body_pipesOut.ret_desugar_rule_body_pipes (__kayo_fn_desugar_rule_body_pipes_fuel __k body cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_rule_body_pipes_raw_succ, desugar_rule_body_pipes_succ]

theorem desugar_rule_body_pipes_return_tag (__k : Nat) (body : KRuleBody) (cs : NatScope) (__out : kayo_desugar_rule_body_pipesOut)
    (__h : runFuel kayo_desugar_rule_body_pipes_step __k (.call_desugar_rule_body_pipes body cs) = .ok __out) :
    ∃ __v : (Except String KRuleBody), __out = .ret_desugar_rule_body_pipes __v ∧ __kayo_fn_desugar_rule_body_pipes_fuel __k body cs = .ok __v := by
  rw [desugar_rule_body_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_rule_body_pipes_fuel __k body cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_rule_body_pipes_request_eval {ε : Type} (__k : Nat) (body : KRuleBody) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_rule_body_pipes (ε := ε) body cs) (runFuel kayo_desugar_rule_body_pipes_step __k) =
      match __kayo_fn_desugar_rule_body_pipes_fuel __k body cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_rule_body_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_rule_body_pipes_dispatch]
  cases __kayo_fn_desugar_rule_body_pipes_fuel __k body cs <;> rfl

theorem desugar_rule_body_pipes_request_run (__k : Nat) (body : KRuleBody) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_rule_body_pipes (ε := Empty) body cs) (runFuel kayo_desugar_rule_body_pipes_step __k) = __kayo_fn_desugar_rule_body_pipes_fuel __k body cs := by
  unfold KayoProg.run
  rw [desugar_rule_body_pipes_request_eval]
  cases __kayo_fn_desugar_rule_body_pipes_fuel __k body cs <;> rfl


theorem read_consts_zero (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) :
    __kayo_fn_read_consts_fuel 0 todo graph consts seen found = .timeout := rfl

theorem read_consts_raw_succ (__k : Nat) (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) :
    runFuel kayo_read_consts_step (__k + 1) (.call_read_consts todo graph consts seen found) =
      tagOutcome kayo_read_constsOut.ret_read_consts (KayoProg.run (__kayo_body_read_consts todo graph consts seen found) (runFuel kayo_read_consts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_read_consts todo graph consts seen found) (runFuel kayo_read_consts_step __k) kayo_read_constsOut.ret_read_consts

theorem read_consts_succ (__k : Nat) (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) :
    __kayo_fn_read_consts_fuel (__k + 1) todo graph consts seen found = KayoProg.run (__kayo_body_read_consts todo graph consts seen found) (runFuel kayo_read_consts_step __k) := by
  unfold __kayo_fn_read_consts_fuel
  rw [read_consts_raw_succ]
  cases KayoProg.run (__kayo_body_read_consts todo graph consts seen found) (runFuel kayo_read_consts_step __k) <;> rfl

theorem read_consts_dispatch (__k : Nat) (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) :
    runFuel kayo_read_consts_step __k (.call_read_consts todo graph consts seen found) = tagOutcome kayo_read_constsOut.ret_read_consts (__kayo_fn_read_consts_fuel __k todo graph consts seen found) := by
  cases __k with
  | zero => rfl
  | succ k => rw [read_consts_raw_succ, read_consts_succ]

theorem read_consts_return_tag (__k : Nat) (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) (__out : kayo_read_constsOut)
    (__h : runFuel kayo_read_consts_step __k (.call_read_consts todo graph consts seen found) = .ok __out) :
    ∃ __v : (List String), __out = .ret_read_consts __v ∧ __kayo_fn_read_consts_fuel __k todo graph consts seen found = .ok __v := by
  rw [read_consts_dispatch] at __h
  cases __r : __kayo_fn_read_consts_fuel __k todo graph consts seen found <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem read_consts_request_eval {ε : Type} (__k : Nat) (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) :
    KayoProg.eval (__kayo_req_read_consts (ε := ε) todo graph consts seen found) (runFuel kayo_read_consts_step __k) =
      match __kayo_fn_read_consts_fuel __k todo graph consts seen found with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_read_consts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, read_consts_dispatch]
  cases __kayo_fn_read_consts_fuel __k todo graph consts seen found <;> rfl

theorem read_consts_request_run (__k : Nat) (todo : (List String)) (graph : (KayoMap String (List String))) (consts : (KayoSet String)) (seen : (KayoSet String)) (found : (List String)) :
    KayoProg.run (__kayo_req_read_consts (ε := Empty) todo graph consts seen found) (runFuel kayo_read_consts_step __k) = __kayo_fn_read_consts_fuel __k todo graph consts seen found := by
  unfold KayoProg.run
  rw [read_consts_request_eval]
  cases __kayo_fn_read_consts_fuel __k todo graph consts seen found <;> rfl


end KayoSpec
