module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem mark_self_tail_block_zero (f : String) (b : KBlock) :
    __kayo_fn_mark_self_tail_block_fuel 0 f b = .timeout := rfl

theorem mark_self_tail_block_raw_succ (__k : Nat) (f : String) (b : KBlock) :
    runFuel kayo_mark_self_tail_block_step (__k + 1) (.call_mark_self_tail_block f b) =
      tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_block (KayoProg.run (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k) kayo_mark_self_tail_blockOut.ret_mark_self_tail_block

theorem mark_self_tail_block_succ (__k : Nat) (f : String) (b : KBlock) :
    __kayo_fn_mark_self_tail_block_fuel (__k + 1) f b = KayoProg.run (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k) := by
  unfold __kayo_fn_mark_self_tail_block_fuel
  rw [mark_self_tail_block_raw_succ]
  cases KayoProg.run (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k) <;> rfl

theorem mark_self_tail_block_dispatch (__k : Nat) (f : String) (b : KBlock) :
    runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_block f b) = tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_block (__kayo_fn_mark_self_tail_block_fuel __k f b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mark_self_tail_block_raw_succ, mark_self_tail_block_succ]

theorem mark_self_tail_block_return_tag (__k : Nat) (f : String) (b : KBlock) (__out : kayo_mark_self_tail_blockOut)
    (__h : runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_block f b) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_mark_self_tail_block __v ∧ __kayo_fn_mark_self_tail_block_fuel __k f b = .ok __v := by
  rw [mark_self_tail_block_dispatch] at __h
  cases __r : __kayo_fn_mark_self_tail_block_fuel __k f b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mark_self_tail_block_request_eval {ε : Type} (__k : Nat) (f : String) (b : KBlock) :
    KayoProg.eval (__kayo_req_mark_self_tail_block (ε := ε) f b) (runFuel kayo_mark_self_tail_block_step __k) =
      match __kayo_fn_mark_self_tail_block_fuel __k f b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mark_self_tail_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mark_self_tail_block_dispatch]
  cases __kayo_fn_mark_self_tail_block_fuel __k f b <;> rfl

theorem mark_self_tail_block_request_run (__k : Nat) (f : String) (b : KBlock) :
    KayoProg.run (__kayo_req_mark_self_tail_block (ε := Empty) f b) (runFuel kayo_mark_self_tail_block_step __k) = __kayo_fn_mark_self_tail_block_fuel __k f b := by
  unfold KayoProg.run
  rw [mark_self_tail_block_request_eval]
  cases __kayo_fn_mark_self_tail_block_fuel __k f b <;> rfl


theorem mark_self_tail_expr_zero (f : String) (e : KExpr) :
    __kayo_fn_mark_self_tail_expr_fuel 0 f e = .timeout := rfl

theorem mark_self_tail_expr_raw_succ (__k : Nat) (f : String) (e : KExpr) :
    runFuel kayo_mark_self_tail_block_step (__k + 1) (.call_mark_self_tail_expr f e) =
      tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_expr (KayoProg.run (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k) kayo_mark_self_tail_blockOut.ret_mark_self_tail_expr

theorem mark_self_tail_expr_succ (__k : Nat) (f : String) (e : KExpr) :
    __kayo_fn_mark_self_tail_expr_fuel (__k + 1) f e = KayoProg.run (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k) := by
  unfold __kayo_fn_mark_self_tail_expr_fuel
  rw [mark_self_tail_expr_raw_succ]
  cases KayoProg.run (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k) <;> rfl

theorem mark_self_tail_expr_dispatch (__k : Nat) (f : String) (e : KExpr) :
    runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_expr f e) = tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_expr (__kayo_fn_mark_self_tail_expr_fuel __k f e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mark_self_tail_expr_raw_succ, mark_self_tail_expr_succ]

theorem mark_self_tail_expr_return_tag (__k : Nat) (f : String) (e : KExpr) (__out : kayo_mark_self_tail_blockOut)
    (__h : runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_expr f e) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_mark_self_tail_expr __v ∧ __kayo_fn_mark_self_tail_expr_fuel __k f e = .ok __v := by
  rw [mark_self_tail_expr_dispatch] at __h
  cases __r : __kayo_fn_mark_self_tail_expr_fuel __k f e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mark_self_tail_expr_request_eval {ε : Type} (__k : Nat) (f : String) (e : KExpr) :
    KayoProg.eval (__kayo_req_mark_self_tail_expr (ε := ε) f e) (runFuel kayo_mark_self_tail_block_step __k) =
      match __kayo_fn_mark_self_tail_expr_fuel __k f e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mark_self_tail_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mark_self_tail_expr_dispatch]
  cases __kayo_fn_mark_self_tail_expr_fuel __k f e <;> rfl

theorem mark_self_tail_expr_request_run (__k : Nat) (f : String) (e : KExpr) :
    KayoProg.run (__kayo_req_mark_self_tail_expr (ε := Empty) f e) (runFuel kayo_mark_self_tail_block_step __k) = __kayo_fn_mark_self_tail_expr_fuel __k f e := by
  unfold KayoProg.run
  rw [mark_self_tail_expr_request_eval]
  cases __kayo_fn_mark_self_tail_expr_fuel __k f e <;> rfl


theorem typed_operands_zero (es : (List KExpr)) (tys : (List KType)) :
    __kayo_fn_typed_operands_fuel 0 es tys = .timeout := rfl

theorem typed_operands_raw_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    runFuel kayo_typed_operands_step (__k + 1) (.call_typed_operands es tys) =
      tagOutcome kayo_typed_operandsOut.ret_typed_operands (KayoProg.run (__kayo_body_typed_operands es tys) (runFuel kayo_typed_operands_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_typed_operands es tys) (runFuel kayo_typed_operands_step __k) kayo_typed_operandsOut.ret_typed_operands

theorem typed_operands_succ (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    __kayo_fn_typed_operands_fuel (__k + 1) es tys = KayoProg.run (__kayo_body_typed_operands es tys) (runFuel kayo_typed_operands_step __k) := by
  unfold __kayo_fn_typed_operands_fuel
  rw [typed_operands_raw_succ]
  cases KayoProg.run (__kayo_body_typed_operands es tys) (runFuel kayo_typed_operands_step __k) <;> rfl

theorem typed_operands_dispatch (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    runFuel kayo_typed_operands_step __k (.call_typed_operands es tys) = tagOutcome kayo_typed_operandsOut.ret_typed_operands (__kayo_fn_typed_operands_fuel __k es tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [typed_operands_raw_succ, typed_operands_succ]

theorem typed_operands_return_tag (__k : Nat) (es : (List KExpr)) (tys : (List KType)) (__out : kayo_typed_operandsOut)
    (__h : runFuel kayo_typed_operands_step __k (.call_typed_operands es tys) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_typed_operands __v ∧ __kayo_fn_typed_operands_fuel __k es tys = .ok __v := by
  rw [typed_operands_dispatch] at __h
  cases __r : __kayo_fn_typed_operands_fuel __k es tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem typed_operands_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    KayoProg.eval (__kayo_req_typed_operands (ε := ε) es tys) (runFuel kayo_typed_operands_step __k) =
      match __kayo_fn_typed_operands_fuel __k es tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_typed_operands KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, typed_operands_dispatch]
  cases __kayo_fn_typed_operands_fuel __k es tys <;> rfl

theorem typed_operands_request_run (__k : Nat) (es : (List KExpr)) (tys : (List KType)) :
    KayoProg.run (__kayo_req_typed_operands (ε := Empty) es tys) (runFuel kayo_typed_operands_step __k) = __kayo_fn_typed_operands_fuel __k es tys := by
  unfold KayoProg.run
  rw [typed_operands_request_eval]
  cases __kayo_fn_typed_operands_fuel __k es tys <;> rfl


theorem expand_eval_tapes_ro_zero (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    __kayo_fn_expand_eval_tapes_ro_fuel 0 ts groups acc ro = .timeout := rfl

theorem expand_eval_tapes_ro_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    runFuel kayo_expand_eval_tapes_ro_step (__k + 1) (.call_expand_eval_tapes_ro ts groups acc ro) =
      tagOutcome kayo_expand_eval_tapes_roOut.ret_expand_eval_tapes_ro (KayoProg.run (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) kayo_expand_eval_tapes_roOut.ret_expand_eval_tapes_ro

theorem expand_eval_tapes_ro_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    __kayo_fn_expand_eval_tapes_ro_fuel (__k + 1) ts groups acc ro = KayoProg.run (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) := by
  unfold __kayo_fn_expand_eval_tapes_ro_fuel
  rw [expand_eval_tapes_ro_raw_succ]
  cases KayoProg.run (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) <;> rfl

theorem expand_eval_tapes_ro_dispatch (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    runFuel kayo_expand_eval_tapes_ro_step __k (.call_expand_eval_tapes_ro ts groups acc ro) = tagOutcome kayo_expand_eval_tapes_roOut.ret_expand_eval_tapes_ro (__kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_eval_tapes_ro_raw_succ, expand_eval_tapes_ro_succ]

theorem expand_eval_tapes_ro_return_tag (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) (__out : kayo_expand_eval_tapes_roOut)
    (__h : runFuel kayo_expand_eval_tapes_ro_step __k (.call_expand_eval_tapes_ro ts groups acc ro) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × (KayoSet String)), __out = .ret_expand_eval_tapes_ro __v ∧ __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro = .ok __v := by
  rw [expand_eval_tapes_ro_dispatch] at __h
  cases __r : __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_eval_tapes_ro_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    KayoProg.eval (__kayo_req_expand_eval_tapes_ro (ε := ε) ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) =
      match __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_eval_tapes_ro KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_eval_tapes_ro_dispatch]
  cases __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro <;> rfl

theorem expand_eval_tapes_ro_request_run (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    KayoProg.run (__kayo_req_expand_eval_tapes_ro (ε := Empty) ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) = __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro := by
  unfold KayoProg.run
  rw [expand_eval_tapes_ro_request_eval]
  cases __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro <;> rfl


end KayoSpec
