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

theorem resolve_args_with_types_zero (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_args_with_types_fuel 0 args tys env = .timeout := rfl

theorem resolve_args_with_types_raw_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step (__k + 1) (.call_resolve_args_with_types args tys env) =
      tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_args_with_types (KayoProg.run (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_args_with_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_args_with_types_step __k) kayo_resolve_args_with_typesOut.ret_resolve_args_with_types

theorem resolve_args_with_types_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_args_with_types_fuel (__k + 1) args tys env = KayoProg.run (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_args_with_types_step __k) := by
  unfold __kayo_fn_resolve_args_with_types_fuel
  rw [resolve_args_with_types_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_args_with_types args tys env) (runFuel kayo_resolve_args_with_types_step __k) <;> rfl

theorem resolve_args_with_types_dispatch (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step __k (.call_resolve_args_with_types args tys env) = tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_args_with_types (__kayo_fn_resolve_args_with_types_fuel __k args tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_args_with_types_raw_succ, resolve_args_with_types_succ]

theorem resolve_args_with_types_return_tag (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (__out : kayo_resolve_args_with_typesOut)
    (__h : runFuel kayo_resolve_args_with_types_step __k (.call_resolve_args_with_types args tys env) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_resolve_args_with_types __v ∧ __kayo_fn_resolve_args_with_types_fuel __k args tys env = .ok __v := by
  rw [resolve_args_with_types_dispatch] at __h
  cases __r : __kayo_fn_resolve_args_with_types_fuel __k args tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_args_with_types_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_args_with_types (ε := ε) args tys env) (runFuel kayo_resolve_args_with_types_step __k) =
      match __kayo_fn_resolve_args_with_types_fuel __k args tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_args_with_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_args_with_types_dispatch]
  cases __kayo_fn_resolve_args_with_types_fuel __k args tys env <;> rfl

theorem resolve_args_with_types_request_run (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_args_with_types (ε := Empty) args tys env) (runFuel kayo_resolve_args_with_types_step __k) = __kayo_fn_resolve_args_with_types_fuel __k args tys env := by
  unfold KayoProg.run
  rw [resolve_args_with_types_request_eval]
  cases __kayo_fn_resolve_args_with_types_fuel __k args tys env <;> rfl


theorem resolve_block_typed_zero (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_block_typed_fuel 0 b expected env = .timeout := rfl

theorem resolve_block_typed_raw_succ (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step (__k + 1) (.call_resolve_block_typed b expected env) =
      tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_block_typed (KayoProg.run (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_args_with_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_args_with_types_step __k) kayo_resolve_args_with_typesOut.ret_resolve_block_typed

theorem resolve_block_typed_succ (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_block_typed_fuel (__k + 1) b expected env = KayoProg.run (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_args_with_types_step __k) := by
  unfold __kayo_fn_resolve_block_typed_fuel
  rw [resolve_block_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_block_typed b expected env) (runFuel kayo_resolve_args_with_types_step __k) <;> rfl

theorem resolve_block_typed_dispatch (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step __k (.call_resolve_block_typed b expected env) = tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_block_typed (__kayo_fn_resolve_block_typed_fuel __k b expected env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_block_typed_raw_succ, resolve_block_typed_succ]

theorem resolve_block_typed_return_tag (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) (__out : kayo_resolve_args_with_typesOut)
    (__h : runFuel kayo_resolve_args_with_types_step __k (.call_resolve_block_typed b expected env) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_resolve_block_typed __v ∧ __kayo_fn_resolve_block_typed_fuel __k b expected env = .ok __v := by
  rw [resolve_block_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_block_typed_fuel __k b expected env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_block_typed_request_eval {ε : Type} (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_block_typed (ε := ε) b expected env) (runFuel kayo_resolve_args_with_types_step __k) =
      match __kayo_fn_resolve_block_typed_fuel __k b expected env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_block_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_block_typed_dispatch]
  cases __kayo_fn_resolve_block_typed_fuel __k b expected env <;> rfl

theorem resolve_block_typed_request_run (__k : Nat) (b : KBlock) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_block_typed (ε := Empty) b expected env) (runFuel kayo_resolve_args_with_types_step __k) = __kayo_fn_resolve_block_typed_fuel __k b expected env := by
  unfold KayoProg.run
  rw [resolve_block_typed_request_eval]
  cases __kayo_fn_resolve_block_typed_fuel __k b expected env <;> rfl


theorem resolve_callbacks_zero (ns : String) (op : String) (es : (List KExpr)) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_callbacks_fuel 0 ns op es args tys env = .timeout := rfl

theorem resolve_callbacks_raw_succ (__k : Nat) (ns : String) (op : String) (es : (List KExpr)) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step (__k + 1) (.call_resolve_callbacks ns op es args tys env) =
      tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_callbacks (KayoProg.run (__kayo_body_resolve_callbacks ns op es args tys env) (runFuel kayo_resolve_args_with_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_callbacks ns op es args tys env) (runFuel kayo_resolve_args_with_types_step __k) kayo_resolve_args_with_typesOut.ret_resolve_callbacks

theorem resolve_callbacks_succ (__k : Nat) (ns : String) (op : String) (es : (List KExpr)) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_callbacks_fuel (__k + 1) ns op es args tys env = KayoProg.run (__kayo_body_resolve_callbacks ns op es args tys env) (runFuel kayo_resolve_args_with_types_step __k) := by
  unfold __kayo_fn_resolve_callbacks_fuel
  rw [resolve_callbacks_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_callbacks ns op es args tys env) (runFuel kayo_resolve_args_with_types_step __k) <;> rfl

theorem resolve_callbacks_dispatch (__k : Nat) (ns : String) (op : String) (es : (List KExpr)) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step __k (.call_resolve_callbacks ns op es args tys env) = tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_callbacks (__kayo_fn_resolve_callbacks_fuel __k ns op es args tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_callbacks_raw_succ, resolve_callbacks_succ]

theorem resolve_callbacks_return_tag (__k : Nat) (ns : String) (op : String) (es : (List KExpr)) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (__out : kayo_resolve_args_with_typesOut)
    (__h : runFuel kayo_resolve_args_with_types_step __k (.call_resolve_callbacks ns op es args tys env) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_resolve_callbacks __v ∧ __kayo_fn_resolve_callbacks_fuel __k ns op es args tys env = .ok __v := by
  rw [resolve_callbacks_dispatch] at __h
  cases __r : __kayo_fn_resolve_callbacks_fuel __k ns op es args tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_callbacks_request_eval {ε : Type} (__k : Nat) (ns : String) (op : String) (es : (List KExpr)) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_callbacks (ε := ε) ns op es args tys env) (runFuel kayo_resolve_args_with_types_step __k) =
      match __kayo_fn_resolve_callbacks_fuel __k ns op es args tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_callbacks KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_callbacks_dispatch]
  cases __kayo_fn_resolve_callbacks_fuel __k ns op es args tys env <;> rfl

theorem resolve_callbacks_request_run (__k : Nat) (ns : String) (op : String) (es : (List KExpr)) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_callbacks (ε := Empty) ns op es args tys env) (runFuel kayo_resolve_args_with_types_step __k) = __kayo_fn_resolve_callbacks_fuel __k ns op es args tys env := by
  unfold KayoProg.run
  rw [resolve_callbacks_request_eval]
  cases __kayo_fn_resolve_callbacks_fuel __k ns op es args tys env <;> rfl


theorem resolve_expr_typed_zero (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_typed_fuel 0 e expected env = .timeout := rfl

theorem resolve_expr_typed_raw_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step (__k + 1) (.call_resolve_expr_typed e expected env) =
      tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_expr_typed (KayoProg.run (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_args_with_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_args_with_types_step __k) kayo_resolve_args_with_typesOut.ret_resolve_expr_typed

theorem resolve_expr_typed_succ (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_typed_fuel (__k + 1) e expected env = KayoProg.run (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_args_with_types_step __k) := by
  unfold __kayo_fn_resolve_expr_typed_fuel
  rw [resolve_expr_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_expr_typed e expected env) (runFuel kayo_resolve_args_with_types_step __k) <;> rfl

theorem resolve_expr_typed_dispatch (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step __k (.call_resolve_expr_typed e expected env) = tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_expr_typed (__kayo_fn_resolve_expr_typed_fuel __k e expected env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_expr_typed_raw_succ, resolve_expr_typed_succ]

theorem resolve_expr_typed_return_tag (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) (__out : kayo_resolve_args_with_typesOut)
    (__h : runFuel kayo_resolve_args_with_types_step __k (.call_resolve_expr_typed e expected env) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_resolve_expr_typed __v ∧ __kayo_fn_resolve_expr_typed_fuel __k e expected env = .ok __v := by
  rw [resolve_expr_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_expr_typed_fuel __k e expected env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_expr_typed_request_eval {ε : Type} (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_expr_typed (ε := ε) e expected env) (runFuel kayo_resolve_args_with_types_step __k) =
      match __kayo_fn_resolve_expr_typed_fuel __k e expected env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_expr_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_expr_typed_dispatch]
  cases __kayo_fn_resolve_expr_typed_fuel __k e expected env <;> rfl

theorem resolve_expr_typed_request_run (__k : Nat) (e : KExpr) (expected : (Option KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_expr_typed (ε := Empty) e expected env) (runFuel kayo_resolve_args_with_types_step __k) = __kayo_fn_resolve_expr_typed_fuel __k e expected env := by
  unfold KayoProg.run
  rw [resolve_expr_typed_request_eval]
  cases __kayo_fn_resolve_expr_typed_fuel __k e expected env <;> rfl


theorem resolve_field_inits_typed_zero (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (whole : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_field_inits_typed_fuel 0 fs ftys whole env = .timeout := rfl

theorem resolve_field_inits_typed_raw_succ (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (whole : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step (__k + 1) (.call_resolve_field_inits_typed fs ftys whole env) =
      tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_field_inits_typed (KayoProg.run (__kayo_body_resolve_field_inits_typed fs ftys whole env) (runFuel kayo_resolve_args_with_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_field_inits_typed fs ftys whole env) (runFuel kayo_resolve_args_with_types_step __k) kayo_resolve_args_with_typesOut.ret_resolve_field_inits_typed

theorem resolve_field_inits_typed_succ (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (whole : (Option KType)) (env : CheckEnv) :
    __kayo_fn_resolve_field_inits_typed_fuel (__k + 1) fs ftys whole env = KayoProg.run (__kayo_body_resolve_field_inits_typed fs ftys whole env) (runFuel kayo_resolve_args_with_types_step __k) := by
  unfold __kayo_fn_resolve_field_inits_typed_fuel
  rw [resolve_field_inits_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_field_inits_typed fs ftys whole env) (runFuel kayo_resolve_args_with_types_step __k) <;> rfl

theorem resolve_field_inits_typed_dispatch (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (whole : (Option KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step __k (.call_resolve_field_inits_typed fs ftys whole env) = tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_field_inits_typed (__kayo_fn_resolve_field_inits_typed_fuel __k fs ftys whole env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_field_inits_typed_raw_succ, resolve_field_inits_typed_succ]

theorem resolve_field_inits_typed_return_tag (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (whole : (Option KType)) (env : CheckEnv) (__out : kayo_resolve_args_with_typesOut)
    (__h : runFuel kayo_resolve_args_with_types_step __k (.call_resolve_field_inits_typed fs ftys whole env) = .ok __out) :
    ∃ __v : (List KFieldInit), __out = .ret_resolve_field_inits_typed __v ∧ __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys whole env = .ok __v := by
  rw [resolve_field_inits_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys whole env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_field_inits_typed_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (whole : (Option KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_field_inits_typed (ε := ε) fs ftys whole env) (runFuel kayo_resolve_args_with_types_step __k) =
      match __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys whole env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_field_inits_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_field_inits_typed_dispatch]
  cases __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys whole env <;> rfl

theorem resolve_field_inits_typed_request_run (__k : Nat) (fs : (List KFieldInit)) (ftys : (KayoMap String KType)) (whole : (Option KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_field_inits_typed (ε := Empty) fs ftys whole env) (runFuel kayo_resolve_args_with_types_step __k) = __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys whole env := by
  unfold KayoProg.run
  rw [resolve_field_inits_typed_request_eval]
  cases __kayo_fn_resolve_field_inits_typed_fuel __k fs ftys whole env <;> rfl


theorem resolve_operand_typed_zero (e : KExpr) (t : KType) (env : CheckEnv) :
    __kayo_fn_resolve_operand_typed_fuel 0 e t env = .timeout := rfl

theorem resolve_operand_typed_raw_succ (__k : Nat) (e : KExpr) (t : KType) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step (__k + 1) (.call_resolve_operand_typed e t env) =
      tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_operand_typed (KayoProg.run (__kayo_body_resolve_operand_typed e t env) (runFuel kayo_resolve_args_with_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_operand_typed e t env) (runFuel kayo_resolve_args_with_types_step __k) kayo_resolve_args_with_typesOut.ret_resolve_operand_typed

theorem resolve_operand_typed_succ (__k : Nat) (e : KExpr) (t : KType) (env : CheckEnv) :
    __kayo_fn_resolve_operand_typed_fuel (__k + 1) e t env = KayoProg.run (__kayo_body_resolve_operand_typed e t env) (runFuel kayo_resolve_args_with_types_step __k) := by
  unfold __kayo_fn_resolve_operand_typed_fuel
  rw [resolve_operand_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_operand_typed e t env) (runFuel kayo_resolve_args_with_types_step __k) <;> rfl

theorem resolve_operand_typed_dispatch (__k : Nat) (e : KExpr) (t : KType) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step __k (.call_resolve_operand_typed e t env) = tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_operand_typed (__kayo_fn_resolve_operand_typed_fuel __k e t env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_operand_typed_raw_succ, resolve_operand_typed_succ]

theorem resolve_operand_typed_return_tag (__k : Nat) (e : KExpr) (t : KType) (env : CheckEnv) (__out : kayo_resolve_args_with_typesOut)
    (__h : runFuel kayo_resolve_args_with_types_step __k (.call_resolve_operand_typed e t env) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_resolve_operand_typed __v ∧ __kayo_fn_resolve_operand_typed_fuel __k e t env = .ok __v := by
  rw [resolve_operand_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_operand_typed_fuel __k e t env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_operand_typed_request_eval {ε : Type} (__k : Nat) (e : KExpr) (t : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_operand_typed (ε := ε) e t env) (runFuel kayo_resolve_args_with_types_step __k) =
      match __kayo_fn_resolve_operand_typed_fuel __k e t env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_operand_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_operand_typed_dispatch]
  cases __kayo_fn_resolve_operand_typed_fuel __k e t env <;> rfl

theorem resolve_operand_typed_request_run (__k : Nat) (e : KExpr) (t : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_operand_typed (ε := Empty) e t env) (runFuel kayo_resolve_args_with_types_step __k) = __kayo_fn_resolve_operand_typed_fuel __k e t env := by
  unfold KayoProg.run
  rw [resolve_operand_typed_request_eval]
  cases __kayo_fn_resolve_operand_typed_fuel __k e t env <;> rfl


theorem resolve_params_typed_zero (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_params_typed_fuel 0 args tys env = .timeout := rfl

theorem resolve_params_typed_raw_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step (__k + 1) (.call_resolve_params_typed args tys env) =
      tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_params_typed (KayoProg.run (__kayo_body_resolve_params_typed args tys env) (runFuel kayo_resolve_args_with_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_params_typed args tys env) (runFuel kayo_resolve_args_with_types_step __k) kayo_resolve_args_with_typesOut.ret_resolve_params_typed

theorem resolve_params_typed_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    __kayo_fn_resolve_params_typed_fuel (__k + 1) args tys env = KayoProg.run (__kayo_body_resolve_params_typed args tys env) (runFuel kayo_resolve_args_with_types_step __k) := by
  unfold __kayo_fn_resolve_params_typed_fuel
  rw [resolve_params_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_params_typed args tys env) (runFuel kayo_resolve_args_with_types_step __k) <;> rfl

theorem resolve_params_typed_dispatch (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    runFuel kayo_resolve_args_with_types_step __k (.call_resolve_params_typed args tys env) = tagOutcome kayo_resolve_args_with_typesOut.ret_resolve_params_typed (__kayo_fn_resolve_params_typed_fuel __k args tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_params_typed_raw_succ, resolve_params_typed_succ]

theorem resolve_params_typed_return_tag (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (__out : kayo_resolve_args_with_typesOut)
    (__h : runFuel kayo_resolve_args_with_types_step __k (.call_resolve_params_typed args tys env) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_resolve_params_typed __v ∧ __kayo_fn_resolve_params_typed_fuel __k args tys env = .ok __v := by
  rw [resolve_params_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_params_typed_fuel __k args tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_params_typed_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_params_typed (ε := ε) args tys env) (runFuel kayo_resolve_args_with_types_step __k) =
      match __kayo_fn_resolve_params_typed_fuel __k args tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_params_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_params_typed_dispatch]
  cases __kayo_fn_resolve_params_typed_fuel __k args tys env <;> rfl

theorem resolve_params_typed_request_run (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_params_typed (ε := Empty) args tys env) (runFuel kayo_resolve_args_with_types_step __k) = __kayo_fn_resolve_params_typed_fuel __k args tys env := by
  unfold KayoProg.run
  rw [resolve_params_typed_request_eval]
  cases __kayo_fn_resolve_params_typed_fuel __k args tys env <;> rfl


end KayoSpec
