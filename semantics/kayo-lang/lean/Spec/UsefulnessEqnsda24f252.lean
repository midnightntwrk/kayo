module
public import Spec.Usefulness

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem block_parts_zero (b : KBlock) :
    __kayo_fn_block_parts_fuel 0 b = .timeout := rfl

theorem block_parts_raw_succ (__k : Nat) (b : KBlock) :
    runFuel kayo_block_parts_step (__k + 1) (.call_block_parts b) =
      tagOutcome kayo_block_partsOut.ret_block_parts (KayoProg.run (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k) kayo_block_partsOut.ret_block_parts

theorem block_parts_succ (__k : Nat) (b : KBlock) :
    __kayo_fn_block_parts_fuel (__k + 1) b = KayoProg.run (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k) := by
  unfold __kayo_fn_block_parts_fuel
  rw [block_parts_raw_succ]
  cases KayoProg.run (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k) <;> rfl

theorem block_parts_dispatch (__k : Nat) (b : KBlock) :
    runFuel kayo_block_parts_step __k (.call_block_parts b) = tagOutcome kayo_block_partsOut.ret_block_parts (__kayo_fn_block_parts_fuel __k b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [block_parts_raw_succ, block_parts_succ]

theorem block_parts_return_tag (__k : Nat) (b : KBlock) (__out : kayo_block_partsOut)
    (__h : runFuel kayo_block_parts_step __k (.call_block_parts b) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_block_parts __v ∧ __kayo_fn_block_parts_fuel __k b = .ok __v := by
  rw [block_parts_dispatch] at __h
  cases __r : __kayo_fn_block_parts_fuel __k b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem block_parts_request_eval {ε : Type} (__k : Nat) (b : KBlock) :
    KayoProg.eval (__kayo_req_block_parts (ε := ε) b) (runFuel kayo_block_parts_step __k) =
      match __kayo_fn_block_parts_fuel __k b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_block_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, block_parts_dispatch]
  cases __kayo_fn_block_parts_fuel __k b <;> rfl

theorem block_parts_request_run (__k : Nat) (b : KBlock) :
    KayoProg.run (__kayo_req_block_parts (ε := Empty) b) (runFuel kayo_block_parts_step __k) = __kayo_fn_block_parts_fuel __k b := by
  unfold KayoProg.run
  rw [block_parts_request_eval]
  cases __kayo_fn_block_parts_fuel __k b <;> rfl


theorem exprs_covered_zero (env : VerifyEnv) (es : (List KExpr)) :
    __kayo_fn_exprs_covered_fuel 0 env es = .timeout := rfl

theorem exprs_covered_raw_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    runFuel kayo_exprs_covered_step (__k + 1) (.call_exprs_covered env es) =
      tagOutcome kayo_exprs_coveredOut.ret_exprs_covered (KayoProg.run (__kayo_body_exprs_covered env es) (runFuel kayo_exprs_covered_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_covered env es) (runFuel kayo_exprs_covered_step __k) kayo_exprs_coveredOut.ret_exprs_covered

theorem exprs_covered_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    __kayo_fn_exprs_covered_fuel (__k + 1) env es = KayoProg.run (__kayo_body_exprs_covered env es) (runFuel kayo_exprs_covered_step __k) := by
  unfold __kayo_fn_exprs_covered_fuel
  rw [exprs_covered_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_covered env es) (runFuel kayo_exprs_covered_step __k) <;> rfl

theorem exprs_covered_dispatch (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    runFuel kayo_exprs_covered_step __k (.call_exprs_covered env es) = tagOutcome kayo_exprs_coveredOut.ret_exprs_covered (__kayo_fn_exprs_covered_fuel __k env es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_covered_raw_succ, exprs_covered_succ]

theorem exprs_covered_return_tag (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (__out : kayo_exprs_coveredOut)
    (__h : runFuel kayo_exprs_covered_step __k (.call_exprs_covered env es) = .ok __out) :
    ∃ __v : Bool, __out = .ret_exprs_covered __v ∧ __kayo_fn_exprs_covered_fuel __k env es = .ok __v := by
  rw [exprs_covered_dispatch] at __h
  cases __r : __kayo_fn_exprs_covered_fuel __k env es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_covered_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_exprs_covered (ε := ε) env es) (runFuel kayo_exprs_covered_step __k) =
      match __kayo_fn_exprs_covered_fuel __k env es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_covered KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_covered_dispatch]
  cases __kayo_fn_exprs_covered_fuel __k env es <;> rfl

theorem exprs_covered_request_run (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_exprs_covered (ε := Empty) env es) (runFuel kayo_exprs_covered_step __k) = __kayo_fn_exprs_covered_fuel __k env es := by
  unfold KayoProg.run
  rw [exprs_covered_request_eval]
  cases __kayo_fn_exprs_covered_fuel __k env es <;> rfl


theorem state_covered_zero (env : VerifyEnv) (st : KStateExpr) :
    __kayo_fn_state_covered_fuel 0 env st = .timeout := rfl

theorem state_covered_raw_succ (__k : Nat) (env : VerifyEnv) (st : KStateExpr) :
    runFuel kayo_state_covered_step (__k + 1) (.call_state_covered env st) =
      tagOutcome kayo_state_coveredOut.ret_state_covered (KayoProg.run (__kayo_body_state_covered env st) (runFuel kayo_state_covered_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_covered env st) (runFuel kayo_state_covered_step __k) kayo_state_coveredOut.ret_state_covered

theorem state_covered_succ (__k : Nat) (env : VerifyEnv) (st : KStateExpr) :
    __kayo_fn_state_covered_fuel (__k + 1) env st = KayoProg.run (__kayo_body_state_covered env st) (runFuel kayo_state_covered_step __k) := by
  unfold __kayo_fn_state_covered_fuel
  rw [state_covered_raw_succ]
  cases KayoProg.run (__kayo_body_state_covered env st) (runFuel kayo_state_covered_step __k) <;> rfl

theorem state_covered_dispatch (__k : Nat) (env : VerifyEnv) (st : KStateExpr) :
    runFuel kayo_state_covered_step __k (.call_state_covered env st) = tagOutcome kayo_state_coveredOut.ret_state_covered (__kayo_fn_state_covered_fuel __k env st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_covered_raw_succ, state_covered_succ]

theorem state_covered_return_tag (__k : Nat) (env : VerifyEnv) (st : KStateExpr) (__out : kayo_state_coveredOut)
    (__h : runFuel kayo_state_covered_step __k (.call_state_covered env st) = .ok __out) :
    ∃ __v : Bool, __out = .ret_state_covered __v ∧ __kayo_fn_state_covered_fuel __k env st = .ok __v := by
  rw [state_covered_dispatch] at __h
  cases __r : __kayo_fn_state_covered_fuel __k env st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_covered_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (st : KStateExpr) :
    KayoProg.eval (__kayo_req_state_covered (ε := ε) env st) (runFuel kayo_state_covered_step __k) =
      match __kayo_fn_state_covered_fuel __k env st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_covered KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_covered_dispatch]
  cases __kayo_fn_state_covered_fuel __k env st <;> rfl

theorem state_covered_request_run (__k : Nat) (env : VerifyEnv) (st : KStateExpr) :
    KayoProg.run (__kayo_req_state_covered (ε := Empty) env st) (runFuel kayo_state_covered_step __k) = __kayo_fn_state_covered_fuel __k env st := by
  unfold KayoProg.run
  rw [state_covered_request_eval]
  cases __kayo_fn_state_covered_fuel __k env st <;> rfl


end KayoSpec
