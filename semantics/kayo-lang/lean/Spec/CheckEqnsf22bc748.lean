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

theorem expr_moves_var_zero (e : KExpr) (x : String) :
    __kayo_fn_expr_moves_var_fuel 0 e x = .timeout := rfl

theorem expr_moves_var_raw_succ (__k : Nat) (e : KExpr) (x : String) :
    runFuel kayo_expr_moves_var_step (__k + 1) (.call_expr_moves_var e x) =
      tagOutcome kayo_expr_moves_varOut.ret_expr_moves_var (KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_expr_moves_var_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_moves_var e x) (runFuel kayo_expr_moves_var_step __k) kayo_expr_moves_varOut.ret_expr_moves_var

theorem expr_moves_var_succ (__k : Nat) (e : KExpr) (x : String) :
    __kayo_fn_expr_moves_var_fuel (__k + 1) e x = KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_expr_moves_var_step __k) := by
  unfold __kayo_fn_expr_moves_var_fuel
  rw [expr_moves_var_raw_succ]
  cases KayoProg.run (__kayo_body_expr_moves_var e x) (runFuel kayo_expr_moves_var_step __k) <;> rfl

theorem expr_moves_var_dispatch (__k : Nat) (e : KExpr) (x : String) :
    runFuel kayo_expr_moves_var_step __k (.call_expr_moves_var e x) = tagOutcome kayo_expr_moves_varOut.ret_expr_moves_var (__kayo_fn_expr_moves_var_fuel __k e x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_moves_var_raw_succ, expr_moves_var_succ]

theorem expr_moves_var_return_tag (__k : Nat) (e : KExpr) (x : String) (__out : kayo_expr_moves_varOut)
    (__h : runFuel kayo_expr_moves_var_step __k (.call_expr_moves_var e x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_expr_moves_var __v ∧ __kayo_fn_expr_moves_var_fuel __k e x = .ok __v := by
  rw [expr_moves_var_dispatch] at __h
  cases __r : __kayo_fn_expr_moves_var_fuel __k e x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_moves_var_request_eval {ε : Type} (__k : Nat) (e : KExpr) (x : String) :
    KayoProg.eval (__kayo_req_expr_moves_var (ε := ε) e x) (runFuel kayo_expr_moves_var_step __k) =
      match __kayo_fn_expr_moves_var_fuel __k e x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_moves_var KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_moves_var_dispatch]
  cases __kayo_fn_expr_moves_var_fuel __k e x <;> rfl

theorem expr_moves_var_request_run (__k : Nat) (e : KExpr) (x : String) :
    KayoProg.run (__kayo_req_expr_moves_var (ε := Empty) e x) (runFuel kayo_expr_moves_var_step __k) = __kayo_fn_expr_moves_var_fuel __k e x := by
  unfold KayoProg.run
  rw [expr_moves_var_request_eval]
  cases __kayo_fn_expr_moves_var_fuel __k e x <;> rfl


theorem exprs_move_var_zero (es : (List KExpr)) (x : String) :
    __kayo_fn_exprs_move_var_fuel 0 es x = .timeout := rfl

theorem exprs_move_var_raw_succ (__k : Nat) (es : (List KExpr)) (x : String) :
    runFuel kayo_expr_moves_var_step (__k + 1) (.call_exprs_move_var es x) =
      tagOutcome kayo_expr_moves_varOut.ret_exprs_move_var (KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_expr_moves_var_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_move_var es x) (runFuel kayo_expr_moves_var_step __k) kayo_expr_moves_varOut.ret_exprs_move_var

theorem exprs_move_var_succ (__k : Nat) (es : (List KExpr)) (x : String) :
    __kayo_fn_exprs_move_var_fuel (__k + 1) es x = KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_expr_moves_var_step __k) := by
  unfold __kayo_fn_exprs_move_var_fuel
  rw [exprs_move_var_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_move_var es x) (runFuel kayo_expr_moves_var_step __k) <;> rfl

theorem exprs_move_var_dispatch (__k : Nat) (es : (List KExpr)) (x : String) :
    runFuel kayo_expr_moves_var_step __k (.call_exprs_move_var es x) = tagOutcome kayo_expr_moves_varOut.ret_exprs_move_var (__kayo_fn_exprs_move_var_fuel __k es x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_move_var_raw_succ, exprs_move_var_succ]

theorem exprs_move_var_return_tag (__k : Nat) (es : (List KExpr)) (x : String) (__out : kayo_expr_moves_varOut)
    (__h : runFuel kayo_expr_moves_var_step __k (.call_exprs_move_var es x) = .ok __out) :
    ∃ __v : Bool, __out = .ret_exprs_move_var __v ∧ __kayo_fn_exprs_move_var_fuel __k es x = .ok __v := by
  rw [exprs_move_var_dispatch] at __h
  cases __r : __kayo_fn_exprs_move_var_fuel __k es x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_move_var_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (x : String) :
    KayoProg.eval (__kayo_req_exprs_move_var (ε := ε) es x) (runFuel kayo_expr_moves_var_step __k) =
      match __kayo_fn_exprs_move_var_fuel __k es x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_move_var KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_move_var_dispatch]
  cases __kayo_fn_exprs_move_var_fuel __k es x <;> rfl

theorem exprs_move_var_request_run (__k : Nat) (es : (List KExpr)) (x : String) :
    KayoProg.run (__kayo_req_exprs_move_var (ε := Empty) es x) (runFuel kayo_expr_moves_var_step __k) = __kayo_fn_exprs_move_var_fuel __k es x := by
  unfold KayoProg.run
  rw [exprs_move_var_request_eval]
  cases __kayo_fn_exprs_move_var_fuel __k es x <;> rfl


theorem check_grammar_types_and_guards_zero (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    __kayo_fn_check_grammar_types_and_guards_fuel 0 ds env gctx cur_nt_ty = .timeout := rfl

theorem check_grammar_types_and_guards_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    runFuel kayo_check_grammar_types_and_guards_step (__k + 1) (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) =
      tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards

theorem check_grammar_types_and_guards_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    __kayo_fn_check_grammar_types_and_guards_fuel (__k + 1) ds env gctx cur_nt_ty = KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) := by
  unfold __kayo_fn_check_grammar_types_and_guards_fuel
  rw [check_grammar_types_and_guards_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) <;> rfl

theorem check_grammar_types_and_guards_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) = tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (__kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_types_and_guards_raw_succ, check_grammar_types_and_guards_succ]

theorem check_grammar_types_and_guards_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) (__out : kayo_check_grammar_types_and_guardsOut)
    (__h : runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_types_and_guards __v ∧ __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty = .ok __v := by
  rw [check_grammar_types_and_guards_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_types_and_guards_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    KayoProg.eval (__kayo_req_check_grammar_types_and_guards (ε := ε) ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) =
      match __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_types_and_guards KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_types_and_guards_dispatch]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rfl

theorem check_grammar_types_and_guards_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    KayoProg.run (__kayo_req_check_grammar_types_and_guards (ε := Empty) ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) = __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty := by
  unfold KayoProg.run
  rw [check_grammar_types_and_guards_request_eval]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rfl


theorem uses_at_zero (es : (List KExpr)) (tys : (List KType)) :
    __kayo_fn_uses_at_fuel 0 es tys = .timeout := rfl

theorem uses_at_raw_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    runFuel kayo_uses_at_step (__k + 1) (.call_uses_at es tys) =
      tagOutcome kayo_uses_atOut.ret_uses_at (KayoProg.run (__kayo_body_uses_at es tys) (runFuel kayo_uses_at_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_uses_at es tys) (runFuel kayo_uses_at_step __k) kayo_uses_atOut.ret_uses_at

theorem uses_at_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    __kayo_fn_uses_at_fuel (__k + 1) es tys = KayoProg.run (__kayo_body_uses_at es tys) (runFuel kayo_uses_at_step __k) := by
  unfold __kayo_fn_uses_at_fuel
  rw [uses_at_raw_succ]
  cases KayoProg.run (__kayo_body_uses_at es tys) (runFuel kayo_uses_at_step __k) <;> rfl

theorem uses_at_dispatch (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    runFuel kayo_uses_at_step __k (.call_uses_at es tys) = tagOutcome kayo_uses_atOut.ret_uses_at (__kayo_fn_uses_at_fuel __k es tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [uses_at_raw_succ, uses_at_succ]

theorem uses_at_return_tag (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (__out : kayo_uses_atOut)
    (__h : runFuel kayo_uses_at_step __k (.call_uses_at es tys) = .ok __out) :
    ∃ __v : (List KStmt), __out = .ret_uses_at __v ∧ __kayo_fn_uses_at_fuel __k es tys = .ok __v := by
  rw [uses_at_dispatch] at __h
  cases __r : __kayo_fn_uses_at_fuel __k es tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem uses_at_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    KayoProg.eval (__kayo_req_uses_at (ε := ε) es tys) (runFuel kayo_uses_at_step __k) =
      match __kayo_fn_uses_at_fuel __k es tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_uses_at KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, uses_at_dispatch]
  cases __kayo_fn_uses_at_fuel __k es tys <;> rfl

theorem uses_at_request_run (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    KayoProg.run (__kayo_req_uses_at (ε := Empty) es tys) (runFuel kayo_uses_at_step __k) = __kayo_fn_uses_at_fuel __k es tys := by
  unfold KayoProg.run
  rw [uses_at_request_eval]
  cases __kayo_fn_uses_at_fuel __k es tys <;> rfl


theorem collect_machine_item_tape_names_zero (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    __kayo_fn_collect_machine_item_tape_names_fuel 0 mitems seen_groups acc = .timeout := rfl

theorem collect_machine_item_tape_names_raw_succ (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    runFuel kayo_collect_machine_item_tape_names_step (__k + 1) (.call_collect_machine_item_tape_names mitems seen_groups acc) =
      tagOutcome kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names (KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names

theorem collect_machine_item_tape_names_succ (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    __kayo_fn_collect_machine_item_tape_names_fuel (__k + 1) mitems seen_groups acc = KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) := by
  unfold __kayo_fn_collect_machine_item_tape_names_fuel
  rw [collect_machine_item_tape_names_raw_succ]
  cases KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) <;> rfl

theorem collect_machine_item_tape_names_dispatch (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    runFuel kayo_collect_machine_item_tape_names_step __k (.call_collect_machine_item_tape_names mitems seen_groups acc) = tagOutcome kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names (__kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_machine_item_tape_names_raw_succ, collect_machine_item_tape_names_succ]

theorem collect_machine_item_tape_names_return_tag (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) (__out : kayo_collect_machine_item_tape_namesOut)
    (__h : runFuel kayo_collect_machine_item_tape_names_step __k (.call_collect_machine_item_tape_names mitems seen_groups acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_collect_machine_item_tape_names __v ∧ __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc = .ok __v := by
  rw [collect_machine_item_tape_names_dispatch] at __h
  cases __r : __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_machine_item_tape_names_request_eval {ε : Type} (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    KayoProg.eval (__kayo_req_collect_machine_item_tape_names (ε := ε) mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) =
      match __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_machine_item_tape_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_machine_item_tape_names_dispatch]
  cases __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rfl

theorem collect_machine_item_tape_names_request_run (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    KayoProg.run (__kayo_req_collect_machine_item_tape_names (ε := Empty) mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) = __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc := by
  unfold KayoProg.run
  rw [collect_machine_item_tape_names_request_eval]
  cases __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rfl


end KayoSpec
