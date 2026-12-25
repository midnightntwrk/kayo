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

theorem check_block_static_zero (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_fuel 0 b env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_block_static_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_block_static b env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_block_static (KayoProg.run (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_block_static

theorem check_block_static_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_fuel (__k + 1) b env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_block_static_fuel
  rw [check_block_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_static b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_block_static_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_block_static b env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_block_static (__kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_static_raw_succ, check_block_static_succ]

theorem check_block_static_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_block_static b env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_block_static __v ∧ __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_block_static_dispatch] at __h
  cases __r : __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_static_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_block_static (ε := ε) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_static_dispatch]
  cases __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_block_static_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_block_static (ε := Empty) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_block_static_request_eval]
  cases __kayo_fn_check_block_static_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_block_static_env_zero (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_env_fuel 0 b env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_block_static_env_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_block_static_env (KayoProg.run (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_block_static_env

theorem check_block_static_env_succ (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_block_static_env_fuel (__k + 1) b env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_block_static_env_fuel
  rw [check_block_static_env_raw_succ]
  cases KayoProg.run (__kayo_body_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_block_static_env_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_block_static_env (__kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_block_static_env_raw_succ, check_block_static_env_succ]

theorem check_block_static_env_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_block_static_env b env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_block_static_env __v ∧ __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_block_static_env_dispatch] at __h
  cases __r : __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_block_static_env_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_block_static_env (ε := ε) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_block_static_env KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_block_static_env_dispatch]
  cases __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_block_static_env_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_block_static_env (ε := Empty) b env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_block_static_env_request_eval]
  cases __kayo_fn_check_block_static_env_fuel __k b env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_expr_static_zero (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_expr_static_fuel 0 e env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_expr_static_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_expr_static (KayoProg.run (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_expr_static

theorem check_expr_static_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_expr_static_fuel (__k + 1) e env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_expr_static_fuel
  rw [check_expr_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_expr_static_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_expr_static (__kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_expr_static_raw_succ, check_expr_static_succ]

theorem check_expr_static_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_expr_static e env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_expr_static __v ∧ __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_expr_static_dispatch] at __h
  cases __r : __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_expr_static_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_expr_static (ε := ε) e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_expr_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_expr_static_dispatch]
  cases __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_expr_static_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_expr_static (ε := Empty) e env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_expr_static_request_eval]
  cases __kayo_fn_check_expr_static_fuel __k e env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_exprs_static_zero (es : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_exprs_static_fuel 0 es tys env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_exprs_static_raw_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_exprs_static es tys env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_exprs_static (KayoProg.run (__kayo_body_check_exprs_static es tys env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_exprs_static es tys env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_exprs_static

theorem check_exprs_static_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_exprs_static_fuel (__k + 1) es tys env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_exprs_static es tys env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_exprs_static_fuel
  rw [check_exprs_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_exprs_static es tys env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_exprs_static_dispatch (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_exprs_static es tys env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_exprs_static (__kayo_fn_check_exprs_static_fuel __k es tys env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_exprs_static_raw_succ, check_exprs_static_succ]

theorem check_exprs_static_return_tag (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_exprs_static es tys env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_exprs_static __v ∧ __kayo_fn_check_exprs_static_fuel __k es tys env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_exprs_static_dispatch] at __h
  cases __r : __kayo_fn_check_exprs_static_fuel __k es tys env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_exprs_static_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_exprs_static (ε := ε) es tys env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_exprs_static_fuel __k es tys env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_exprs_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_exprs_static_dispatch]
  cases __kayo_fn_check_exprs_static_fuel __k es tys env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_exprs_static_request_run (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_exprs_static (ε := Empty) es tys env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_exprs_static_fuel __k es tys env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_exprs_static_request_eval]
  cases __kayo_fn_check_exprs_static_fuel __k es tys env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_field_inits_static_zero (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_field_inits_static_fuel 0 fs ds env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_field_inits_static_raw_succ (__k : Nat) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_field_inits_static fs ds env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_field_inits_static (KayoProg.run (__kayo_body_check_field_inits_static fs ds env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_inits_static fs ds env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_field_inits_static

theorem check_field_inits_static_succ (__k : Nat) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_field_inits_static_fuel (__k + 1) fs ds env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_field_inits_static fs ds env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_field_inits_static_fuel
  rw [check_field_inits_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_inits_static fs ds env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_field_inits_static_dispatch (__k : Nat) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_field_inits_static fs ds env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_field_inits_static (__kayo_fn_check_field_inits_static_fuel __k fs ds env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_inits_static_raw_succ, check_field_inits_static_succ]

theorem check_field_inits_static_return_tag (__k : Nat) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_field_inits_static fs ds env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_field_inits_static __v ∧ __kayo_fn_check_field_inits_static_fuel __k fs ds env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_field_inits_static_dispatch] at __h
  cases __r : __kayo_fn_check_field_inits_static_fuel __k fs ds env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_inits_static_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_field_inits_static (ε := ε) fs ds env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_field_inits_static_fuel __k fs ds env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_inits_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_inits_static_dispatch]
  cases __kayo_fn_check_field_inits_static_fuel __k fs ds env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_field_inits_static_request_run (__k : Nat) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_field_inits_static (ε := Empty) fs ds env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_field_inits_static_fuel __k fs ds env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_field_inits_static_request_eval]
  cases __kayo_fn_check_field_inits_static_fuel __k fs ds env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_handle_arms_static_zero (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_handle_arms_static_fuel 0 arms env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_handle_arms_static_raw_succ (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_handle_arms_static (KayoProg.run (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_handle_arms_static

theorem check_handle_arms_static_succ (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_handle_arms_static_fuel (__k + 1) arms env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_handle_arms_static_fuel
  rw [check_handle_arms_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_handle_arms_static_dispatch (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_handle_arms_static (__kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_handle_arms_static_raw_succ, check_handle_arms_static_succ]

theorem check_handle_arms_static_return_tag (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_handle_arms_static arms env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_handle_arms_static __v ∧ __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_handle_arms_static_dispatch] at __h
  cases __r : __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_handle_arms_static_request_eval {ε : Type} (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_handle_arms_static (ε := ε) arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_handle_arms_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_handle_arms_static_dispatch]
  cases __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_handle_arms_static_request_run (__k : Nat) (arms : (List KHandleArm)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_handle_arms_static (ε := Empty) arms env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_handle_arms_static_request_eval]
  cases __kayo_fn_check_handle_arms_static_fuel __k arms env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_inst_static_zero (ts : (List KType)) (target : KExpr) (outer : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_inst_static_fuel 0 ts target outer in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_inst_static_raw_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (outer : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_inst_static ts target outer in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_inst_static (KayoProg.run (__kayo_body_check_inst_static ts target outer in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_inst_static ts target outer in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_inst_static

theorem check_inst_static_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (outer : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_inst_static_fuel (__k + 1) ts target outer in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_inst_static ts target outer in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_inst_static_fuel
  rw [check_inst_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_inst_static ts target outer in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_inst_static_dispatch (__k : Nat) (ts : (List KType)) (target : KExpr) (outer : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_inst_static ts target outer in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_inst_static (__kayo_fn_check_inst_static_fuel __k ts target outer in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_inst_static_raw_succ, check_inst_static_succ]

theorem check_inst_static_return_tag (__k : Nat) (ts : (List KType)) (target : KExpr) (outer : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_inst_static ts target outer in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_inst_static __v ∧ __kayo_fn_check_inst_static_fuel __k ts target outer in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_inst_static_dispatch] at __h
  cases __r : __kayo_fn_check_inst_static_fuel __k ts target outer in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_inst_static_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (target : KExpr) (outer : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_inst_static (ε := ε) ts target outer in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_inst_static_fuel __k ts target outer in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_inst_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_inst_static_dispatch]
  cases __kayo_fn_check_inst_static_fuel __k ts target outer in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_inst_static_request_run (__k : Nat) (ts : (List KType)) (target : KExpr) (outer : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_inst_static (ε := Empty) ts target outer in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_inst_static_fuel __k ts target outer in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_inst_static_request_eval]
  cases __kayo_fn_check_inst_static_fuel __k ts target outer in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_list_elems_static_zero (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_list_elems_static_fuel 0 es env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_list_elems_static_raw_succ (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_list_elems_static (KayoProg.run (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_list_elems_static

theorem check_list_elems_static_succ (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_list_elems_static_fuel (__k + 1) es env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_list_elems_static_fuel
  rw [check_list_elems_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_list_elems_static_dispatch (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_list_elems_static (__kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_list_elems_static_raw_succ, check_list_elems_static_succ]

theorem check_list_elems_static_return_tag (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_list_elems_static es env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_list_elems_static __v ∧ __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_list_elems_static_dispatch] at __h
  cases __r : __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_list_elems_static_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_list_elems_static (ε := ε) es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_list_elems_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_list_elems_static_dispatch]
  cases __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_list_elems_static_request_run (__k : Nat) (es : (List KListElem)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_list_elems_static (ε := Empty) es env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_list_elems_static_request_eval]
  cases __kayo_fn_check_list_elems_static_fuel __k es env in_world1 in_rule has_emits allowed_hooks <;> rfl


theorem check_match_arms_static_zero (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_match_arms_static_fuel 0 arms scr_ty env in_world1 in_rule has_emits allowed_hooks = .timeout := rfl

theorem check_match_arms_static_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step (__k + 1) (.call_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) =
      tagOutcome kayo_check_block_staticOut.ret_check_match_arms_static (KayoProg.run (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) kayo_check_block_staticOut.ret_check_match_arms_static

theorem check_match_arms_static_succ (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    __kayo_fn_check_match_arms_static_fuel (__k + 1) arms scr_ty env in_world1 in_rule has_emits allowed_hooks = KayoProg.run (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) := by
  unfold __kayo_fn_check_match_arms_static_fuel
  rw [check_match_arms_static_raw_succ]
  cases KayoProg.run (__kayo_body_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) <;> rfl

theorem check_match_arms_static_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    runFuel kayo_check_block_static_step __k (.call_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) = tagOutcome kayo_check_block_staticOut.ret_check_match_arms_static (__kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_match_arms_static_raw_succ, check_match_arms_static_succ]

theorem check_match_arms_static_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) (__out : kayo_check_block_staticOut)
    (__h : runFuel kayo_check_block_static_step __k (.call_check_match_arms_static arms scr_ty env in_world1 in_rule has_emits allowed_hooks) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_match_arms_static __v ∧ __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks = .ok __v := by
  rw [check_match_arms_static_dispatch] at __h
  cases __r : __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_match_arms_static_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_match_arms_static (ε := ε) arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) =
      match __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_match_arms_static KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_match_arms_static_dispatch]
  cases __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks <;> rfl

theorem check_match_arms_static_request_run (__k : Nat) (arms : (List KMatchArm)) (scr_ty : (Option KType)) (env : CheckEnv) (in_world1 : Bool) (in_rule : Bool) (has_emits : Bool) (allowed_hooks : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_match_arms_static (ε := Empty) arms scr_ty env in_world1 in_rule has_emits allowed_hooks) (runFuel kayo_check_block_static_step __k) = __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks := by
  unfold KayoProg.run
  rw [check_match_arms_static_request_eval]
  cases __kayo_fn_check_match_arms_static_fuel __k arms scr_ty env in_world1 in_rule has_emits allowed_hooks <;> rfl


end KayoSpec
