module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem visible_args_zero (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_args_fuel 0 n params args env = .timeout := rfl

theorem visible_args_raw_succ (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step (__k + 1) (.call_visible_args n params args env) =
      tagOutcome kayo_visible_argsOut.ret_visible_args (KayoProg.run (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k) kayo_visible_argsOut.ret_visible_args

theorem visible_args_succ (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_args_fuel (__k + 1) n params args env = KayoProg.run (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k) := by
  unfold __kayo_fn_visible_args_fuel
  rw [visible_args_raw_succ]
  cases KayoProg.run (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k) <;> rfl

theorem visible_args_dispatch (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step __k (.call_visible_args n params args env) = tagOutcome kayo_visible_argsOut.ret_visible_args (__kayo_fn_visible_args_fuel __k n params args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_args_raw_succ, visible_args_succ]

theorem visible_args_return_tag (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) (__out : kayo_visible_argsOut)
    (__h : runFuel kayo_visible_args_step __k (.call_visible_args n params args env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_args __v ∧ __kayo_fn_visible_args_fuel __k n params args env = .ok __v := by
  rw [visible_args_dispatch] at __h
  cases __r : __kayo_fn_visible_args_fuel __k n params args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_args_request_eval {ε : Type} (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_args (ε := ε) n params args env) (runFuel kayo_visible_args_step __k) =
      match __kayo_fn_visible_args_fuel __k n params args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_args_dispatch]
  cases __kayo_fn_visible_args_fuel __k n params args env <;> rfl

theorem visible_args_request_run (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_args (ε := Empty) n params args env) (runFuel kayo_visible_args_step __k) = __kayo_fn_visible_args_fuel __k n params args env := by
  unfold KayoProg.run
  rw [visible_args_request_eval]
  cases __kayo_fn_visible_args_fuel __k n params args env <;> rfl


theorem visible_types_zero (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel 0 ts env = .timeout := rfl

theorem visible_types_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step (__k + 1) (.call_visible_types ts env) =
      tagOutcome kayo_visible_argsOut.ret_visible_types (KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) kayo_visible_argsOut.ret_visible_types

theorem visible_types_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel (__k + 1) ts env = KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) := by
  unfold __kayo_fn_visible_types_fuel
  rw [visible_types_raw_succ]
  cases KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) <;> rfl

theorem visible_types_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step __k (.call_visible_types ts env) = tagOutcome kayo_visible_argsOut.ret_visible_types (__kayo_fn_visible_types_fuel __k ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_types_raw_succ, visible_types_succ]

theorem visible_types_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (__out : kayo_visible_argsOut)
    (__h : runFuel kayo_visible_args_step __k (.call_visible_types ts env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_types __v ∧ __kayo_fn_visible_types_fuel __k ts env = .ok __v := by
  rw [visible_types_dispatch] at __h
  cases __r : __kayo_fn_visible_types_fuel __k ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_types_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_types (ε := ε) ts env) (runFuel kayo_visible_args_step __k) =
      match __kayo_fn_visible_types_fuel __k ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_types_dispatch]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl

theorem visible_types_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_types (ε := Empty) ts env) (runFuel kayo_visible_args_step __k) = __kayo_fn_visible_types_fuel __k ts env := by
  unfold KayoProg.run
  rw [visible_types_request_eval]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl


theorem desugar_tape_diffs_pipes_zero (ds : (List KTapeDiff)) :
    __kayo_fn_desugar_tape_diffs_pipes_fuel 0 ds = .timeout := rfl

theorem desugar_tape_diffs_pipes_raw_succ (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_desugar_tape_diffs_pipes_step (__k + 1) (.call_desugar_tape_diffs_pipes ds) =
      tagOutcome kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes (KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes

theorem desugar_tape_diffs_pipes_succ (__k : Nat) (ds : (List KTapeDiff)) :
    __kayo_fn_desugar_tape_diffs_pipes_fuel (__k + 1) ds = KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) := by
  unfold __kayo_fn_desugar_tape_diffs_pipes_fuel
  rw [desugar_tape_diffs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) <;> rfl

theorem desugar_tape_diffs_pipes_dispatch (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_desugar_tape_diffs_pipes_step __k (.call_desugar_tape_diffs_pipes ds) = tagOutcome kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes (__kayo_fn_desugar_tape_diffs_pipes_fuel __k ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tape_diffs_pipes_raw_succ, desugar_tape_diffs_pipes_succ]

theorem desugar_tape_diffs_pipes_return_tag (__k : Nat) (ds : (List KTapeDiff)) (__out : kayo_desugar_tape_diffs_pipesOut)
    (__h : runFuel kayo_desugar_tape_diffs_pipes_step __k (.call_desugar_tape_diffs_pipes ds) = .ok __out) :
    ∃ __v : (Except String (List KTapeDiff)), __out = .ret_desugar_tape_diffs_pipes __v ∧ __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds = .ok __v := by
  rw [desugar_tape_diffs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tape_diffs_pipes_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.eval (__kayo_req_desugar_tape_diffs_pipes (ε := ε) ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) =
      match __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tape_diffs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tape_diffs_pipes_dispatch]
  cases __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds <;> rfl

theorem desugar_tape_diffs_pipes_request_run (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.run (__kayo_req_desugar_tape_diffs_pipes (ε := Empty) ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) = __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds := by
  unfold KayoProg.run
  rw [desugar_tape_diffs_pipes_request_eval]
  cases __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds <;> rfl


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


end KayoSpec
