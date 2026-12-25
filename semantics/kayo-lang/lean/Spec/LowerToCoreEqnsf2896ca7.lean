module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hm_apply_block_zero (b : KBlock) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_apply_block_fuel 0 b subst = .timeout := rfl

theorem hm_apply_block_raw_succ (__k : Nat) (b : KBlock) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_apply_block_step (__k + 1) (.call_hm_apply_block b subst) =
      tagOutcome kayo_hm_apply_blockOut.ret_hm_apply_block (KayoProg.run (__kayo_body_hm_apply_block b subst) (runFuel kayo_hm_apply_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_apply_block b subst) (runFuel kayo_hm_apply_block_step __k) kayo_hm_apply_blockOut.ret_hm_apply_block

theorem hm_apply_block_succ (__k : Nat) (b : KBlock) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_apply_block_fuel (__k + 1) b subst = KayoProg.run (__kayo_body_hm_apply_block b subst) (runFuel kayo_hm_apply_block_step __k) := by
  unfold __kayo_fn_hm_apply_block_fuel
  rw [hm_apply_block_raw_succ]
  cases KayoProg.run (__kayo_body_hm_apply_block b subst) (runFuel kayo_hm_apply_block_step __k) <;> rfl

theorem hm_apply_block_dispatch (__k : Nat) (b : KBlock) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_apply_block_step __k (.call_hm_apply_block b subst) = tagOutcome kayo_hm_apply_blockOut.ret_hm_apply_block (__kayo_fn_hm_apply_block_fuel __k b subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_apply_block_raw_succ, hm_apply_block_succ]

theorem hm_apply_block_return_tag (__k : Nat) (b : KBlock) (subst : (KayoMap String KType)) (__out : kayo_hm_apply_blockOut)
    (__h : runFuel kayo_hm_apply_block_step __k (.call_hm_apply_block b subst) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_hm_apply_block __v ∧ __kayo_fn_hm_apply_block_fuel __k b subst = .ok __v := by
  rw [hm_apply_block_dispatch] at __h
  cases __r : __kayo_fn_hm_apply_block_fuel __k b subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_apply_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_apply_block (ε := ε) b subst) (runFuel kayo_hm_apply_block_step __k) =
      match __kayo_fn_hm_apply_block_fuel __k b subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_apply_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_apply_block_dispatch]
  cases __kayo_fn_hm_apply_block_fuel __k b subst <;> rfl

theorem hm_apply_block_request_run (__k : Nat) (b : KBlock) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_apply_block (ε := Empty) b subst) (runFuel kayo_hm_apply_block_step __k) = __kayo_fn_hm_apply_block_fuel __k b subst := by
  unfold KayoProg.run
  rw [hm_apply_block_request_eval]
  cases __kayo_fn_hm_apply_block_fuel __k b subst <;> rfl


theorem hm_apply_expr_zero (e : KExpr) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_apply_expr_fuel 0 e subst = .timeout := rfl

theorem hm_apply_expr_raw_succ (__k : Nat) (e : KExpr) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_apply_block_step (__k + 1) (.call_hm_apply_expr e subst) =
      tagOutcome kayo_hm_apply_blockOut.ret_hm_apply_expr (KayoProg.run (__kayo_body_hm_apply_expr e subst) (runFuel kayo_hm_apply_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_apply_expr e subst) (runFuel kayo_hm_apply_block_step __k) kayo_hm_apply_blockOut.ret_hm_apply_expr

theorem hm_apply_expr_succ (__k : Nat) (e : KExpr) (subst : (KayoMap String KType)) :
    __kayo_fn_hm_apply_expr_fuel (__k + 1) e subst = KayoProg.run (__kayo_body_hm_apply_expr e subst) (runFuel kayo_hm_apply_block_step __k) := by
  unfold __kayo_fn_hm_apply_expr_fuel
  rw [hm_apply_expr_raw_succ]
  cases KayoProg.run (__kayo_body_hm_apply_expr e subst) (runFuel kayo_hm_apply_block_step __k) <;> rfl

theorem hm_apply_expr_dispatch (__k : Nat) (e : KExpr) (subst : (KayoMap String KType)) :
    runFuel kayo_hm_apply_block_step __k (.call_hm_apply_expr e subst) = tagOutcome kayo_hm_apply_blockOut.ret_hm_apply_expr (__kayo_fn_hm_apply_expr_fuel __k e subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_apply_expr_raw_succ, hm_apply_expr_succ]

theorem hm_apply_expr_return_tag (__k : Nat) (e : KExpr) (subst : (KayoMap String KType)) (__out : kayo_hm_apply_blockOut)
    (__h : runFuel kayo_hm_apply_block_step __k (.call_hm_apply_expr e subst) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_hm_apply_expr __v ∧ __kayo_fn_hm_apply_expr_fuel __k e subst = .ok __v := by
  rw [hm_apply_expr_dispatch] at __h
  cases __r : __kayo_fn_hm_apply_expr_fuel __k e subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_apply_expr_request_eval {ε : Type} (__k : Nat) (e : KExpr) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_hm_apply_expr (ε := ε) e subst) (runFuel kayo_hm_apply_block_step __k) =
      match __kayo_fn_hm_apply_expr_fuel __k e subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_apply_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_apply_expr_dispatch]
  cases __kayo_fn_hm_apply_expr_fuel __k e subst <;> rfl

theorem hm_apply_expr_request_run (__k : Nat) (e : KExpr) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_hm_apply_expr (ε := Empty) e subst) (runFuel kayo_hm_apply_block_step __k) = __kayo_fn_hm_apply_expr_fuel __k e subst := by
  unfold KayoProg.run
  rw [hm_apply_expr_request_eval]
  cases __kayo_fn_hm_apply_expr_fuel __k e subst <;> rfl


end KayoSpec
