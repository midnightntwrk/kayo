module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem apply_rule_writes_eff_zero (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_apply_rule_writes_eff_fuel 0 diffs tp_tys tps w env effs = .timeout := rfl

theorem apply_rule_writes_eff_raw_succ (__k : Nat) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_apply_rule_writes_eff diffs tp_tys tps w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_apply_rule_writes_eff (KayoProg.run (__kayo_body_apply_rule_writes_eff diffs tp_tys tps w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_apply_rule_writes_eff diffs tp_tys tps w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_apply_rule_writes_eff

theorem apply_rule_writes_eff_succ (__k : Nat) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_apply_rule_writes_eff_fuel (__k + 1) diffs tp_tys tps w env effs = KayoProg.run (__kayo_body_apply_rule_writes_eff diffs tp_tys tps w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_apply_rule_writes_eff_fuel
  rw [apply_rule_writes_eff_raw_succ]
  cases KayoProg.run (__kayo_body_apply_rule_writes_eff diffs tp_tys tps w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem apply_rule_writes_eff_dispatch (__k : Nat) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_apply_rule_writes_eff diffs tp_tys tps w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_apply_rule_writes_eff (__kayo_fn_apply_rule_writes_eff_fuel __k diffs tp_tys tps w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [apply_rule_writes_eff_raw_succ, apply_rule_writes_eff_succ]

theorem apply_rule_writes_eff_return_tag (__k : Nat) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_apply_rule_writes_eff diffs tp_tys tps w env effs) = .ok __out) :
    ∃ __v : ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)), __out = .ret_apply_rule_writes_eff __v ∧ __kayo_fn_apply_rule_writes_eff_fuel __k diffs tp_tys tps w env effs = .ok __v := by
  rw [apply_rule_writes_eff_dispatch] at __h
  cases __r : __kayo_fn_apply_rule_writes_eff_fuel __k diffs tp_tys tps w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem apply_rule_writes_eff_request_eval {ε : Type} (__k : Nat) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_apply_rule_writes_eff (ε := ε) diffs tp_tys tps w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_apply_rule_writes_eff_fuel __k diffs tp_tys tps w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_apply_rule_writes_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, apply_rule_writes_eff_dispatch]
  cases __kayo_fn_apply_rule_writes_eff_fuel __k diffs tp_tys tps w env effs <;> rfl

theorem apply_rule_writes_eff_request_run (__k : Nat) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_apply_rule_writes_eff (ε := Empty) diffs tp_tys tps w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_apply_rule_writes_eff_fuel __k diffs tp_tys tps w env effs := by
  unfold KayoProg.run
  rw [apply_rule_writes_eff_request_eval]
  cases __kayo_fn_apply_rule_writes_eff_fuel __k diffs tp_tys tps w env effs <;> rfl


theorem check_fn_requires_zero (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    __kayo_fn_check_fn_requires_fuel 0 sf w fenv = .timeout := rfl

theorem check_fn_requires_raw_succ (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_check_fn_requires sf w fenv) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_check_fn_requires (KayoProg.run (__kayo_body_check_fn_requires sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_fn_requires sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_check_fn_requires

theorem check_fn_requires_succ (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    __kayo_fn_check_fn_requires_fuel (__k + 1) sf w fenv = KayoProg.run (__kayo_body_check_fn_requires sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_check_fn_requires_fuel
  rw [check_fn_requires_raw_succ]
  cases KayoProg.run (__kayo_body_check_fn_requires sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem check_fn_requires_dispatch (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_check_fn_requires sf w fenv) = tagOutcome kayo_apply_rule_writes_effOut.ret_check_fn_requires (__kayo_fn_check_fn_requires_fuel __k sf w fenv) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_fn_requires_raw_succ, check_fn_requires_succ]

theorem check_fn_requires_return_tag (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_check_fn_requires sf w fenv) = .ok __out) :
    ∃ __v : (Option EvalFlow), __out = .ret_check_fn_requires __v ∧ __kayo_fn_check_fn_requires_fuel __k sf w fenv = .ok __v := by
  rw [check_fn_requires_dispatch] at __h
  cases __r : __kayo_fn_check_fn_requires_fuel __k sf w fenv <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_fn_requires_request_eval {ε : Type} (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_check_fn_requires (ε := ε) sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_check_fn_requires_fuel __k sf w fenv with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_fn_requires KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_fn_requires_dispatch]
  cases __kayo_fn_check_fn_requires_fuel __k sf w fenv <;> rfl

theorem check_fn_requires_request_run (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_check_fn_requires (ε := Empty) sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_check_fn_requires_fuel __k sf w fenv := by
  unfold KayoProg.run
  rw [check_fn_requires_request_eval]
  cases __kayo_fn_check_fn_requires_fuel __k sf w fenv <;> rfl


theorem enter_fn_measure_zero (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    __kayo_fn_enter_fn_measure_fuel 0 sf caller w fenv = .timeout := rfl

theorem enter_fn_measure_raw_succ (__k : Nat) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_enter_fn_measure sf caller w fenv) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_enter_fn_measure (KayoProg.run (__kayo_body_enter_fn_measure sf caller w fenv) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_enter_fn_measure sf caller w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_enter_fn_measure

theorem enter_fn_measure_succ (__k : Nat) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    __kayo_fn_enter_fn_measure_fuel (__k + 1) sf caller w fenv = KayoProg.run (__kayo_body_enter_fn_measure sf caller w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_enter_fn_measure_fuel
  rw [enter_fn_measure_raw_succ]
  cases KayoProg.run (__kayo_body_enter_fn_measure sf caller w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem enter_fn_measure_dispatch (__k : Nat) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_enter_fn_measure sf caller w fenv) = tagOutcome kayo_apply_rule_writes_effOut.ret_enter_fn_measure (__kayo_fn_enter_fn_measure_fuel __k sf caller w fenv) := by
  cases __k with
  | zero => rfl
  | succ k => rw [enter_fn_measure_raw_succ, enter_fn_measure_succ]

theorem enter_fn_measure_return_tag (__k : Nat) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_enter_fn_measure sf caller w fenv) = .ok __out) :
    ∃ __v : (Except EvalFlow EvalWorld), __out = .ret_enter_fn_measure __v ∧ __kayo_fn_enter_fn_measure_fuel __k sf caller w fenv = .ok __v := by
  rw [enter_fn_measure_dispatch] at __h
  cases __r : __kayo_fn_enter_fn_measure_fuel __k sf caller w fenv <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem enter_fn_measure_request_eval {ε : Type} (__k : Nat) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_enter_fn_measure (ε := ε) sf caller w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_enter_fn_measure_fuel __k sf caller w fenv with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_enter_fn_measure KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, enter_fn_measure_dispatch]
  cases __kayo_fn_enter_fn_measure_fuel __k sf caller w fenv <;> rfl

theorem enter_fn_measure_request_run (__k : Nat) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_enter_fn_measure (ε := Empty) sf caller w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_enter_fn_measure_fuel __k sf caller w fenv := by
  unfold KayoProg.run
  rw [enter_fn_measure_request_eval]
  cases __kayo_fn_enter_fn_measure_fuel __k sf caller w fenv <;> rfl


theorem eval_apply_closure_zero (cl : KVal) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_apply_closure_fuel 0 cl args w = .timeout := rfl

theorem eval_apply_closure_raw_succ (__k : Nat) (cl : KVal) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_apply_closure cl args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_apply_closure (KayoProg.run (__kayo_body_eval_apply_closure cl args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_apply_closure cl args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_apply_closure

theorem eval_apply_closure_succ (__k : Nat) (cl : KVal) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_apply_closure_fuel (__k + 1) cl args w = KayoProg.run (__kayo_body_eval_apply_closure cl args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_apply_closure_fuel
  rw [eval_apply_closure_raw_succ]
  cases KayoProg.run (__kayo_body_eval_apply_closure cl args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_apply_closure_dispatch (__k : Nat) (cl : KVal) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_apply_closure cl args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_apply_closure (__kayo_fn_eval_apply_closure_fuel __k cl args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_apply_closure_raw_succ, eval_apply_closure_succ]

theorem eval_apply_closure_return_tag (__k : Nat) (cl : KVal) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_apply_closure cl args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_apply_closure __v ∧ __kayo_fn_eval_apply_closure_fuel __k cl args w = .ok __v := by
  rw [eval_apply_closure_dispatch] at __h
  cases __r : __kayo_fn_eval_apply_closure_fuel __k cl args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_apply_closure_request_eval {ε : Type} (__k : Nat) (cl : KVal) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_apply_closure (ε := ε) cl args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_apply_closure_fuel __k cl args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_apply_closure KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_apply_closure_dispatch]
  cases __kayo_fn_eval_apply_closure_fuel __k cl args w <;> rfl

theorem eval_apply_closure_request_run (__k : Nat) (cl : KVal) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_apply_closure (ε := Empty) cl args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_apply_closure_fuel __k cl args w := by
  unfold KayoProg.run
  rw [eval_apply_closure_request_eval]
  cases __kayo_fn_eval_apply_closure_fuel __k cl args w <;> rfl


theorem eval_bin_eff_zero (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_bin_eff_fuel 0 op a b w env effs = .timeout := rfl

theorem eval_bin_eff_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_bin_eff op a b w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_bin_eff (KayoProg.run (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_bin_eff

theorem eval_bin_eff_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_bin_eff_fuel (__k + 1) op a b w env effs = KayoProg.run (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_bin_eff_fuel
  rw [eval_bin_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_bin_eff_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_bin_eff op a b w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_bin_eff (__kayo_fn_eval_bin_eff_fuel __k op a b w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_bin_eff_raw_succ, eval_bin_eff_succ]

theorem eval_bin_eff_return_tag (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_bin_eff op a b w env effs) = .ok __out) :
    ∃ __v : (EvalFlow × (KayoMap String KVal)), __out = .ret_eval_bin_eff __v ∧ __kayo_fn_eval_bin_eff_fuel __k op a b w env effs = .ok __v := by
  rw [eval_bin_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_bin_eff_fuel __k op a b w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_bin_eff_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_bin_eff (ε := ε) op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_bin_eff_fuel __k op a b w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_bin_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_bin_eff_dispatch]
  cases __kayo_fn_eval_bin_eff_fuel __k op a b w env effs <;> rfl

theorem eval_bin_eff_request_run (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_bin_eff (ε := Empty) op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_bin_eff_fuel __k op a b w env effs := by
  unfold KayoProg.run
  rw [eval_bin_eff_request_eval]
  cases __kayo_fn_eval_bin_eff_fuel __k op a b w env effs <;> rfl


theorem eval_block_zero (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_block_fuel 0 b w env = .timeout := rfl

theorem eval_block_raw_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_block b w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_block (KayoProg.run (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_block

theorem eval_block_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_block_fuel (__k + 1) b w env = KayoProg.run (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_block_fuel
  rw [eval_block_raw_succ]
  cases KayoProg.run (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_block_dispatch (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_block b w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_block (__kayo_fn_eval_block_fuel __k b w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_block_raw_succ, eval_block_succ]

theorem eval_block_return_tag (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_block b w env) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_block __v ∧ __kayo_fn_eval_block_fuel __k b w env = .ok __v := by
  rw [eval_block_dispatch] at __h
  cases __r : __kayo_fn_eval_block_fuel __k b w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_block (ε := ε) b w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_block_fuel __k b w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_block_dispatch]
  cases __kayo_fn_eval_block_fuel __k b w env <;> rfl

theorem eval_block_request_run (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_block (ε := Empty) b w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_block_fuel __k b w env := by
  unfold KayoProg.run
  rw [eval_block_request_eval]
  cases __kayo_fn_eval_block_fuel __k b w env <;> rfl


theorem eval_block_eff_zero (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_block_eff_fuel 0 b w env effs = .timeout := rfl

theorem eval_block_eff_raw_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_block_eff b w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_block_eff (KayoProg.run (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_block_eff

theorem eval_block_eff_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_block_eff_fuel (__k + 1) b w env effs = KayoProg.run (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_block_eff_fuel
  rw [eval_block_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_block_eff_dispatch (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_block_eff b w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_block_eff (__kayo_fn_eval_block_eff_fuel __k b w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_block_eff_raw_succ, eval_block_eff_succ]

theorem eval_block_eff_return_tag (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_block_eff b w env effs) = .ok __out) :
    ∃ __v : (EvalFlow × (KayoMap String KVal)), __out = .ret_eval_block_eff __v ∧ __kayo_fn_eval_block_eff_fuel __k b w env effs = .ok __v := by
  rw [eval_block_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_block_eff_fuel __k b w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_block_eff_request_eval {ε : Type} (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_block_eff (ε := ε) b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_block_eff_fuel __k b w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_block_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_block_eff_dispatch]
  cases __kayo_fn_eval_block_eff_fuel __k b w env effs <;> rfl

theorem eval_block_eff_request_run (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_block_eff (ε := Empty) b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_block_eff_fuel __k b w env effs := by
  unfold KayoProg.run
  rw [eval_block_eff_request_eval]
  cases __kayo_fn_eval_block_eff_fuel __k b w env effs <;> rfl


theorem eval_call_named_zero (callee : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_call_named_fuel 0 callee args w = .timeout := rfl

theorem eval_call_named_raw_succ (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_call_named callee args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_call_named (KayoProg.run (__kayo_body_eval_call_named callee args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_call_named callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_call_named

theorem eval_call_named_succ (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_call_named_fuel (__k + 1) callee args w = KayoProg.run (__kayo_body_eval_call_named callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_call_named_fuel
  rw [eval_call_named_raw_succ]
  cases KayoProg.run (__kayo_body_eval_call_named callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_call_named_dispatch (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_call_named callee args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_call_named (__kayo_fn_eval_call_named_fuel __k callee args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_call_named_raw_succ, eval_call_named_succ]

theorem eval_call_named_return_tag (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_call_named callee args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_call_named __v ∧ __kayo_fn_eval_call_named_fuel __k callee args w = .ok __v := by
  rw [eval_call_named_dispatch] at __h
  cases __r : __kayo_fn_eval_call_named_fuel __k callee args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_call_named_request_eval {ε : Type} (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_call_named (ε := ε) callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_call_named_fuel __k callee args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_call_named KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_call_named_dispatch]
  cases __kayo_fn_eval_call_named_fuel __k callee args w <;> rfl

theorem eval_call_named_request_run (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_call_named (ε := Empty) callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_call_named_fuel __k callee args w := by
  unfold KayoProg.run
  rw [eval_call_named_request_eval]
  cases __kayo_fn_eval_call_named_fuel __k callee args w <;> rfl


theorem eval_call_user_decl_zero (callee : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_call_user_decl_fuel 0 callee args w = .timeout := rfl

theorem eval_call_user_decl_raw_succ (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_call_user_decl callee args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_call_user_decl (KayoProg.run (__kayo_body_eval_call_user_decl callee args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_call_user_decl callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_call_user_decl

theorem eval_call_user_decl_succ (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_call_user_decl_fuel (__k + 1) callee args w = KayoProg.run (__kayo_body_eval_call_user_decl callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_call_user_decl_fuel
  rw [eval_call_user_decl_raw_succ]
  cases KayoProg.run (__kayo_body_eval_call_user_decl callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_call_user_decl_dispatch (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_call_user_decl callee args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_call_user_decl (__kayo_fn_eval_call_user_decl_fuel __k callee args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_call_user_decl_raw_succ, eval_call_user_decl_succ]

theorem eval_call_user_decl_return_tag (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_call_user_decl callee args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_call_user_decl __v ∧ __kayo_fn_eval_call_user_decl_fuel __k callee args w = .ok __v := by
  rw [eval_call_user_decl_dispatch] at __h
  cases __r : __kayo_fn_eval_call_user_decl_fuel __k callee args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_call_user_decl_request_eval {ε : Type} (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_call_user_decl (ε := ε) callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_call_user_decl_fuel __k callee args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_call_user_decl KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_call_user_decl_dispatch]
  cases __kayo_fn_eval_call_user_decl_fuel __k callee args w <;> rfl

theorem eval_call_user_decl_request_run (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_call_user_decl (ε := Empty) callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_call_user_decl_fuel __k callee args w := by
  unfold KayoProg.run
  rw [eval_call_user_decl_request_eval]
  cases __kayo_fn_eval_call_user_decl_fuel __k callee args w <;> rfl


theorem eval_collection_qual_zero (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_collection_qual_fuel 0 ns op args w = .timeout := rfl

theorem eval_collection_qual_raw_succ (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_collection_qual ns op args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_collection_qual (KayoProg.run (__kayo_body_eval_collection_qual ns op args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_collection_qual ns op args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_collection_qual

theorem eval_collection_qual_succ (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_collection_qual_fuel (__k + 1) ns op args w = KayoProg.run (__kayo_body_eval_collection_qual ns op args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_collection_qual_fuel
  rw [eval_collection_qual_raw_succ]
  cases KayoProg.run (__kayo_body_eval_collection_qual ns op args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_collection_qual_dispatch (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_collection_qual ns op args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_collection_qual (__kayo_fn_eval_collection_qual_fuel __k ns op args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_collection_qual_raw_succ, eval_collection_qual_succ]

theorem eval_collection_qual_return_tag (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_collection_qual ns op args w) = .ok __out) :
    ∃ __v : (Option EvalFlow), __out = .ret_eval_collection_qual __v ∧ __kayo_fn_eval_collection_qual_fuel __k ns op args w = .ok __v := by
  rw [eval_collection_qual_dispatch] at __h
  cases __r : __kayo_fn_eval_collection_qual_fuel __k ns op args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_collection_qual_request_eval {ε : Type} (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_collection_qual (ε := ε) ns op args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_collection_qual_fuel __k ns op args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_collection_qual KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_collection_qual_dispatch]
  cases __kayo_fn_eval_collection_qual_fuel __k ns op args w <;> rfl

theorem eval_collection_qual_request_run (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_collection_qual (ε := Empty) ns op args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_collection_qual_fuel __k ns op args w := by
  unfold KayoProg.run
  rw [eval_collection_qual_request_eval]
  cases __kayo_fn_eval_collection_qual_fuel __k ns op args w <;> rfl


theorem eval_expr_zero (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_fuel 0 expr w env = .timeout := rfl

theorem eval_expr_raw_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_expr expr w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr (KayoProg.run (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_expr

theorem eval_expr_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_fuel (__k + 1) expr w env = KayoProg.run (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_expr_fuel
  rw [eval_expr_raw_succ]
  cases KayoProg.run (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_expr_dispatch (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr expr w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr (__kayo_fn_eval_expr_fuel __k expr w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_expr_raw_succ, eval_expr_succ]

theorem eval_expr_return_tag (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr expr w env) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_expr __v ∧ __kayo_fn_eval_expr_fuel __k expr w env = .ok __v := by
  rw [eval_expr_dispatch] at __h
  cases __r : __kayo_fn_eval_expr_fuel __k expr w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_expr_request_eval {ε : Type} (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_expr (ε := ε) expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_expr_fuel __k expr w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_expr_dispatch]
  cases __kayo_fn_eval_expr_fuel __k expr w env <;> rfl

theorem eval_expr_request_run (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_expr (ε := Empty) expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_expr_fuel __k expr w env := by
  unfold KayoProg.run
  rw [eval_expr_request_eval]
  cases __kayo_fn_eval_expr_fuel __k expr w env <;> rfl


theorem eval_expr_eff_zero (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_eff_fuel 0 expr w env effs = .timeout := rfl

theorem eval_expr_eff_raw_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_expr_eff expr w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_eff (KayoProg.run (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_expr_eff

theorem eval_expr_eff_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_eff_fuel (__k + 1) expr w env effs = KayoProg.run (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_expr_eff_fuel
  rw [eval_expr_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_expr_eff_dispatch (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr_eff expr w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_eff (__kayo_fn_eval_expr_eff_fuel __k expr w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_expr_eff_raw_succ, eval_expr_eff_succ]

theorem eval_expr_eff_return_tag (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr_eff expr w env effs) = .ok __out) :
    ∃ __v : (EvalFlow × (KayoMap String KVal)), __out = .ret_eval_expr_eff __v ∧ __kayo_fn_eval_expr_eff_fuel __k expr w env effs = .ok __v := by
  rw [eval_expr_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_expr_eff_fuel __k expr w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_expr_eff_request_eval {ε : Type} (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_expr_eff (ε := ε) expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_expr_eff_fuel __k expr w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_expr_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_expr_eff_dispatch]
  cases __kayo_fn_eval_expr_eff_fuel __k expr w env effs <;> rfl

theorem eval_expr_eff_request_run (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_expr_eff (ε := Empty) expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_expr_eff_fuel __k expr w env effs := by
  unfold KayoProg.run
  rw [eval_expr_eff_request_eval]
  cases __kayo_fn_eval_expr_eff_fuel __k expr w env effs <;> rfl


theorem eval_expr_list_zero (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_list_fuel 0 es w env = .timeout := rfl

theorem eval_expr_list_raw_succ (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_expr_list es w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_list (KayoProg.run (__kayo_body_eval_expr_list es w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_expr_list es w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_expr_list

theorem eval_expr_list_succ (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_list_fuel (__k + 1) es w env = KayoProg.run (__kayo_body_eval_expr_list es w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_expr_list_fuel
  rw [eval_expr_list_raw_succ]
  cases KayoProg.run (__kayo_body_eval_expr_list es w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_expr_list_dispatch (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr_list es w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_list (__kayo_fn_eval_expr_list_fuel __k es w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_expr_list_raw_succ, eval_expr_list_succ]

theorem eval_expr_list_return_tag (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr_list es w env) = .ok __out) :
    ∃ __v : (Except EvalFlow (List KVal)), __out = .ret_eval_expr_list __v ∧ __kayo_fn_eval_expr_list_fuel __k es w env = .ok __v := by
  rw [eval_expr_list_dispatch] at __h
  cases __r : __kayo_fn_eval_expr_list_fuel __k es w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_expr_list_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_expr_list (ε := ε) es w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_expr_list_fuel __k es w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_expr_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_expr_list_dispatch]
  cases __kayo_fn_eval_expr_list_fuel __k es w env <;> rfl

theorem eval_expr_list_request_run (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_expr_list (ε := Empty) es w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_expr_list_fuel __k es w env := by
  unfold KayoProg.run
  rw [eval_expr_list_request_eval]
  cases __kayo_fn_eval_expr_list_fuel __k es w env <;> rfl


theorem eval_expr_list_eff_zero (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_list_eff_fuel 0 es w env effs = .timeout := rfl

theorem eval_expr_list_eff_raw_succ (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_expr_list_eff es w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_list_eff (KayoProg.run (__kayo_body_eval_expr_list_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_expr_list_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_expr_list_eff

theorem eval_expr_list_eff_succ (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_list_eff_fuel (__k + 1) es w env effs = KayoProg.run (__kayo_body_eval_expr_list_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_expr_list_eff_fuel
  rw [eval_expr_list_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_expr_list_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_expr_list_eff_dispatch (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr_list_eff es w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_list_eff (__kayo_fn_eval_expr_list_eff_fuel __k es w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_expr_list_eff_raw_succ, eval_expr_list_eff_succ]

theorem eval_expr_list_eff_return_tag (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr_list_eff es w env effs) = .ok __out) :
    ∃ __v : ((Except EvalFlow (List KVal)) × (KayoMap String KVal)), __out = .ret_eval_expr_list_eff __v ∧ __kayo_fn_eval_expr_list_eff_fuel __k es w env effs = .ok __v := by
  rw [eval_expr_list_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_expr_list_eff_fuel __k es w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_expr_list_eff_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_expr_list_eff (ε := ε) es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_expr_list_eff_fuel __k es w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_expr_list_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_expr_list_eff_dispatch]
  cases __kayo_fn_eval_expr_list_eff_fuel __k es w env effs <;> rfl

theorem eval_expr_list_eff_request_run (__k : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_expr_list_eff (ε := Empty) es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_expr_list_eff_fuel __k es w env effs := by
  unfold KayoProg.run
  rw [eval_expr_list_eff_request_eval]
  cases __kayo_fn_eval_expr_list_eff_fuel __k es w env effs <;> rfl


theorem eval_field_inits_zero (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    __kayo_fn_eval_field_inits_fuel 0 fs w env acc = .timeout := rfl

theorem eval_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_field_inits fs w env acc) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_field_inits (KayoProg.run (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_field_inits

theorem eval_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    __kayo_fn_eval_field_inits_fuel (__k + 1) fs w env acc = KayoProg.run (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_field_inits_fuel
  rw [eval_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_field_inits fs w env acc) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_field_inits (__kayo_fn_eval_field_inits_fuel __k fs w env acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_field_inits_raw_succ, eval_field_inits_succ]

theorem eval_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_field_inits fs w env acc) = .ok __out) :
    ∃ __v : (Except EvalFlow (KayoMap String KVal)), __out = .ret_eval_field_inits __v ∧ __kayo_fn_eval_field_inits_fuel __k fs w env acc = .ok __v := by
  rw [eval_field_inits_dispatch] at __h
  cases __r : __kayo_fn_eval_field_inits_fuel __k fs w env acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_field_inits (ε := ε) fs w env acc) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_field_inits_fuel __k fs w env acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_field_inits_dispatch]
  cases __kayo_fn_eval_field_inits_fuel __k fs w env acc <;> rfl

theorem eval_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_field_inits (ε := Empty) fs w env acc) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_field_inits_fuel __k fs w env acc := by
  unfold KayoProg.run
  rw [eval_field_inits_request_eval]
  cases __kayo_fn_eval_field_inits_fuel __k fs w env acc <;> rfl


theorem eval_field_inits_eff_zero (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_field_inits_eff_fuel 0 fs w env acc effs = .timeout := rfl

theorem eval_field_inits_eff_raw_succ (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_field_inits_eff fs w env acc effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_field_inits_eff (KayoProg.run (__kayo_body_eval_field_inits_eff fs w env acc effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_field_inits_eff fs w env acc effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_field_inits_eff

theorem eval_field_inits_eff_succ (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_field_inits_eff_fuel (__k + 1) fs w env acc effs = KayoProg.run (__kayo_body_eval_field_inits_eff fs w env acc effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_field_inits_eff_fuel
  rw [eval_field_inits_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_field_inits_eff fs w env acc effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_field_inits_eff_dispatch (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_field_inits_eff fs w env acc effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_field_inits_eff (__kayo_fn_eval_field_inits_eff_fuel __k fs w env acc effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_field_inits_eff_raw_succ, eval_field_inits_eff_succ]

theorem eval_field_inits_eff_return_tag (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_field_inits_eff fs w env acc effs) = .ok __out) :
    ∃ __v : ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)), __out = .ret_eval_field_inits_eff __v ∧ __kayo_fn_eval_field_inits_eff_fuel __k fs w env acc effs = .ok __v := by
  rw [eval_field_inits_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_field_inits_eff_fuel __k fs w env acc effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_field_inits_eff_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_field_inits_eff (ε := ε) fs w env acc effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_field_inits_eff_fuel __k fs w env acc effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_field_inits_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_field_inits_eff_dispatch]
  cases __kayo_fn_eval_field_inits_eff_fuel __k fs w env acc effs <;> rfl

theorem eval_field_inits_eff_request_run (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_field_inits_eff (ε := Empty) fs w env acc effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_field_inits_eff_fuel __k fs w env acc effs := by
  unfold KayoProg.run
  rw [eval_field_inits_eff_request_eval]
  cases __kayo_fn_eval_field_inits_eff_fuel __k fs w env acc effs <;> rfl


theorem eval_fn_call_zero (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) :
    __kayo_fn_eval_fn_call_fuel 0 sf inst args w tail = .timeout := rfl

theorem eval_fn_call_raw_succ (__k : Nat) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_fn_call sf inst args w tail) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_fn_call (KayoProg.run (__kayo_body_eval_fn_call sf inst args w tail) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_fn_call sf inst args w tail) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_fn_call

theorem eval_fn_call_succ (__k : Nat) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) :
    __kayo_fn_eval_fn_call_fuel (__k + 1) sf inst args w tail = KayoProg.run (__kayo_body_eval_fn_call sf inst args w tail) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_fn_call_fuel
  rw [eval_fn_call_raw_succ]
  cases KayoProg.run (__kayo_body_eval_fn_call sf inst args w tail) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_fn_call_dispatch (__k : Nat) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_fn_call sf inst args w tail) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_fn_call (__kayo_fn_eval_fn_call_fuel __k sf inst args w tail) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_fn_call_raw_succ, eval_fn_call_succ]

theorem eval_fn_call_return_tag (__k : Nat) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_fn_call sf inst args w tail) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_fn_call __v ∧ __kayo_fn_eval_fn_call_fuel __k sf inst args w tail = .ok __v := by
  rw [eval_fn_call_dispatch] at __h
  cases __r : __kayo_fn_eval_fn_call_fuel __k sf inst args w tail <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_fn_call_request_eval {ε : Type} (__k : Nat) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) :
    KayoProg.eval (__kayo_req_eval_fn_call (ε := ε) sf inst args w tail) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_fn_call_fuel __k sf inst args w tail with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_fn_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_fn_call_dispatch]
  cases __kayo_fn_eval_fn_call_fuel __k sf inst args w tail <;> rfl

theorem eval_fn_call_request_run (__k : Nat) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) :
    KayoProg.run (__kayo_req_eval_fn_call (ε := Empty) sf inst args w tail) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_fn_call_fuel __k sf inst args w tail := by
  unfold KayoProg.run
  rw [eval_fn_call_request_eval]
  cases __kayo_fn_eval_fn_call_fuel __k sf inst args w tail <;> rfl


theorem eval_fn_trampoline_zero (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) :
    __kayo_fn_eval_fn_trampoline_fuel 0 sf args caller_m entry = .timeout := rfl

theorem eval_fn_trampoline_raw_succ (__k : Nat) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_fn_trampoline sf args caller_m entry) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_fn_trampoline (KayoProg.run (__kayo_body_eval_fn_trampoline sf args caller_m entry) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_fn_trampoline sf args caller_m entry) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_fn_trampoline

theorem eval_fn_trampoline_succ (__k : Nat) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) :
    __kayo_fn_eval_fn_trampoline_fuel (__k + 1) sf args caller_m entry = KayoProg.run (__kayo_body_eval_fn_trampoline sf args caller_m entry) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_fn_trampoline_fuel
  rw [eval_fn_trampoline_raw_succ]
  cases KayoProg.run (__kayo_body_eval_fn_trampoline sf args caller_m entry) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_fn_trampoline_dispatch (__k : Nat) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_fn_trampoline sf args caller_m entry) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_fn_trampoline (__kayo_fn_eval_fn_trampoline_fuel __k sf args caller_m entry) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_fn_trampoline_raw_succ, eval_fn_trampoline_succ]

theorem eval_fn_trampoline_return_tag (__k : Nat) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_fn_trampoline sf args caller_m entry) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_fn_trampoline __v ∧ __kayo_fn_eval_fn_trampoline_fuel __k sf args caller_m entry = .ok __v := by
  rw [eval_fn_trampoline_dispatch] at __h
  cases __r : __kayo_fn_eval_fn_trampoline_fuel __k sf args caller_m entry <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_fn_trampoline_request_eval {ε : Type} (__k : Nat) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_fn_trampoline (ε := ε) sf args caller_m entry) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_fn_trampoline_fuel __k sf args caller_m entry with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_fn_trampoline KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_fn_trampoline_dispatch]
  cases __kayo_fn_eval_fn_trampoline_fuel __k sf args caller_m entry <;> rfl

theorem eval_fn_trampoline_request_run (__k : Nat) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) :
    KayoProg.run (__kayo_req_eval_fn_trampoline (ε := Empty) sf args caller_m entry) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_fn_trampoline_fuel __k sf args caller_m entry := by
  unfold KayoProg.run
  rw [eval_fn_trampoline_request_eval]
  cases __kayo_fn_eval_fn_trampoline_fuel __k sf args caller_m entry <;> rfl


theorem eval_forall_list_zero (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_forall_list_fuel 0 xs var_n body is_forall w env = .timeout := rfl

theorem eval_forall_list_raw_succ (__k : Nat) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_forall_list xs var_n body is_forall w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_forall_list (KayoProg.run (__kayo_body_eval_forall_list xs var_n body is_forall w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_forall_list xs var_n body is_forall w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_forall_list

theorem eval_forall_list_succ (__k : Nat) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_forall_list_fuel (__k + 1) xs var_n body is_forall w env = KayoProg.run (__kayo_body_eval_forall_list xs var_n body is_forall w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_forall_list_fuel
  rw [eval_forall_list_raw_succ]
  cases KayoProg.run (__kayo_body_eval_forall_list xs var_n body is_forall w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_forall_list_dispatch (__k : Nat) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_forall_list xs var_n body is_forall w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_forall_list (__kayo_fn_eval_forall_list_fuel __k xs var_n body is_forall w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_forall_list_raw_succ, eval_forall_list_succ]

theorem eval_forall_list_return_tag (__k : Nat) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_forall_list xs var_n body is_forall w env) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_forall_list __v ∧ __kayo_fn_eval_forall_list_fuel __k xs var_n body is_forall w env = .ok __v := by
  rw [eval_forall_list_dispatch] at __h
  cases __r : __kayo_fn_eval_forall_list_fuel __k xs var_n body is_forall w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_forall_list_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_forall_list (ε := ε) xs var_n body is_forall w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_forall_list_fuel __k xs var_n body is_forall w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_forall_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_forall_list_dispatch]
  cases __kayo_fn_eval_forall_list_fuel __k xs var_n body is_forall w env <;> rfl

theorem eval_forall_list_request_run (__k : Nat) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_forall_list (ε := Empty) xs var_n body is_forall w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_forall_list_fuel __k xs var_n body is_forall w env := by
  unfold KayoProg.run
  rw [eval_forall_list_request_eval]
  cases __kayo_fn_eval_forall_list_fuel __k xs var_n body is_forall w env <;> rfl


theorem eval_grammar_guard_stmts_zero (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_grammar_guard_stmts_fuel 0 stmts w env = .timeout := rfl

theorem eval_grammar_guard_stmts_raw_succ (__k : Nat) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_grammar_guard_stmts stmts w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_grammar_guard_stmts (KayoProg.run (__kayo_body_eval_grammar_guard_stmts stmts w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_grammar_guard_stmts stmts w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_grammar_guard_stmts

theorem eval_grammar_guard_stmts_succ (__k : Nat) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_grammar_guard_stmts_fuel (__k + 1) stmts w env = KayoProg.run (__kayo_body_eval_grammar_guard_stmts stmts w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_grammar_guard_stmts_fuel
  rw [eval_grammar_guard_stmts_raw_succ]
  cases KayoProg.run (__kayo_body_eval_grammar_guard_stmts stmts w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_grammar_guard_stmts_dispatch (__k : Nat) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_grammar_guard_stmts stmts w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_grammar_guard_stmts (__kayo_fn_eval_grammar_guard_stmts_fuel __k stmts w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_grammar_guard_stmts_raw_succ, eval_grammar_guard_stmts_succ]

theorem eval_grammar_guard_stmts_return_tag (__k : Nat) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_grammar_guard_stmts stmts w env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_eval_grammar_guard_stmts __v ∧ __kayo_fn_eval_grammar_guard_stmts_fuel __k stmts w env = .ok __v := by
  rw [eval_grammar_guard_stmts_dispatch] at __h
  cases __r : __kayo_fn_eval_grammar_guard_stmts_fuel __k stmts w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_grammar_guard_stmts_request_eval {ε : Type} (__k : Nat) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_grammar_guard_stmts (ε := ε) stmts w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_grammar_guard_stmts_fuel __k stmts w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_grammar_guard_stmts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_grammar_guard_stmts_dispatch]
  cases __kayo_fn_eval_grammar_guard_stmts_fuel __k stmts w env <;> rfl

theorem eval_grammar_guard_stmts_request_run (__k : Nat) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_grammar_guard_stmts (ε := Empty) stmts w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_grammar_guard_stmts_fuel __k stmts w env := by
  unfold KayoProg.run
  rw [eval_grammar_guard_stmts_request_eval]
  cases __kayo_fn_eval_grammar_guard_stmts_fuel __k stmts w env <;> rfl


theorem eval_handle_effect_expr_zero (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_handle_effect_expr_fuel 0 inner binds w env = .timeout := rfl

theorem eval_handle_effect_expr_raw_succ (__k : Nat) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_handle_effect_expr inner binds w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_handle_effect_expr (KayoProg.run (__kayo_body_eval_handle_effect_expr inner binds w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_handle_effect_expr inner binds w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_handle_effect_expr

theorem eval_handle_effect_expr_succ (__k : Nat) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_handle_effect_expr_fuel (__k + 1) inner binds w env = KayoProg.run (__kayo_body_eval_handle_effect_expr inner binds w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_handle_effect_expr_fuel
  rw [eval_handle_effect_expr_raw_succ]
  cases KayoProg.run (__kayo_body_eval_handle_effect_expr inner binds w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_handle_effect_expr_dispatch (__k : Nat) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_handle_effect_expr inner binds w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_handle_effect_expr (__kayo_fn_eval_handle_effect_expr_fuel __k inner binds w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_handle_effect_expr_raw_succ, eval_handle_effect_expr_succ]

theorem eval_handle_effect_expr_return_tag (__k : Nat) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_handle_effect_expr inner binds w env) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_handle_effect_expr __v ∧ __kayo_fn_eval_handle_effect_expr_fuel __k inner binds w env = .ok __v := by
  rw [eval_handle_effect_expr_dispatch] at __h
  cases __r : __kayo_fn_eval_handle_effect_expr_fuel __k inner binds w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_handle_effect_expr_request_eval {ε : Type} (__k : Nat) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_handle_effect_expr (ε := ε) inner binds w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_handle_effect_expr_fuel __k inner binds w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_handle_effect_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_handle_effect_expr_dispatch]
  cases __kayo_fn_eval_handle_effect_expr_fuel __k inner binds w env <;> rfl

theorem eval_handle_effect_expr_request_run (__k : Nat) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_handle_effect_expr (ε := Empty) inner binds w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_handle_effect_expr_fuel __k inner binds w env := by
  unfold KayoProg.run
  rw [eval_handle_effect_expr_request_eval]
  cases __kayo_fn_eval_handle_effect_expr_fuel __k inner binds w env <;> rfl


theorem eval_inst_call_zero (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_inst_call_fuel 0 callee ts args w = .timeout := rfl

theorem eval_inst_call_raw_succ (__k : Nat) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_inst_call callee ts args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_inst_call (KayoProg.run (__kayo_body_eval_inst_call callee ts args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_inst_call callee ts args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_inst_call

theorem eval_inst_call_succ (__k : Nat) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_inst_call_fuel (__k + 1) callee ts args w = KayoProg.run (__kayo_body_eval_inst_call callee ts args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_inst_call_fuel
  rw [eval_inst_call_raw_succ]
  cases KayoProg.run (__kayo_body_eval_inst_call callee ts args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_inst_call_dispatch (__k : Nat) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_inst_call callee ts args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_inst_call (__kayo_fn_eval_inst_call_fuel __k callee ts args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_inst_call_raw_succ, eval_inst_call_succ]

theorem eval_inst_call_return_tag (__k : Nat) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_inst_call callee ts args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_inst_call __v ∧ __kayo_fn_eval_inst_call_fuel __k callee ts args w = .ok __v := by
  rw [eval_inst_call_dispatch] at __h
  cases __r : __kayo_fn_eval_inst_call_fuel __k callee ts args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_inst_call_request_eval {ε : Type} (__k : Nat) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_inst_call (ε := ε) callee ts args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_inst_call_fuel __k callee ts args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_inst_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_inst_call_dispatch]
  cases __kayo_fn_eval_inst_call_fuel __k callee ts args w <;> rfl

theorem eval_inst_call_request_run (__k : Nat) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_inst_call (ε := Empty) callee ts args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_inst_call_fuel __k callee ts args w := by
  unfold KayoProg.run
  rw [eval_inst_call_request_eval]
  cases __kayo_fn_eval_inst_call_fuel __k callee ts args w <;> rfl


theorem eval_law_call_zero (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_law_call_fuel 0 lb args w = .timeout := rfl

theorem eval_law_call_raw_succ (__k : Nat) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_law_call lb args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_law_call (KayoProg.run (__kayo_body_eval_law_call lb args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_law_call lb args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_law_call

theorem eval_law_call_succ (__k : Nat) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_law_call_fuel (__k + 1) lb args w = KayoProg.run (__kayo_body_eval_law_call lb args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_law_call_fuel
  rw [eval_law_call_raw_succ]
  cases KayoProg.run (__kayo_body_eval_law_call lb args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_law_call_dispatch (__k : Nat) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_law_call lb args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_law_call (__kayo_fn_eval_law_call_fuel __k lb args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_law_call_raw_succ, eval_law_call_succ]

theorem eval_law_call_return_tag (__k : Nat) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_law_call lb args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_law_call __v ∧ __kayo_fn_eval_law_call_fuel __k lb args w = .ok __v := by
  rw [eval_law_call_dispatch] at __h
  cases __r : __kayo_fn_eval_law_call_fuel __k lb args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_law_call_request_eval {ε : Type} (__k : Nat) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_law_call (ε := ε) lb args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_law_call_fuel __k lb args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_law_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_law_call_dispatch]
  cases __kayo_fn_eval_law_call_fuel __k lb args w <;> rfl

theorem eval_law_call_request_run (__k : Nat) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_law_call (ε := Empty) lb args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_law_call_fuel __k lb args w := by
  unfold KayoProg.run
  rw [eval_law_call_request_eval]
  cases __kayo_fn_eval_law_call_fuel __k lb args w <;> rfl


theorem eval_law_runs_zero (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) :
    __kayo_fn_eval_law_runs_fuel 0 es_l steps pred w = .timeout := rfl

theorem eval_law_runs_raw_succ (__k : Nat) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_law_runs es_l steps pred w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_law_runs (KayoProg.run (__kayo_body_eval_law_runs es_l steps pred w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_law_runs es_l steps pred w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_law_runs

theorem eval_law_runs_succ (__k : Nat) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) :
    __kayo_fn_eval_law_runs_fuel (__k + 1) es_l steps pred w = KayoProg.run (__kayo_body_eval_law_runs es_l steps pred w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_law_runs_fuel
  rw [eval_law_runs_raw_succ]
  cases KayoProg.run (__kayo_body_eval_law_runs es_l steps pred w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_law_runs_dispatch (__k : Nat) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_law_runs es_l steps pred w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_law_runs (__kayo_fn_eval_law_runs_fuel __k es_l steps pred w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_law_runs_raw_succ, eval_law_runs_succ]

theorem eval_law_runs_return_tag (__k : Nat) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_law_runs es_l steps pred w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_law_runs __v ∧ __kayo_fn_eval_law_runs_fuel __k es_l steps pred w = .ok __v := by
  rw [eval_law_runs_dispatch] at __h
  cases __r : __kayo_fn_eval_law_runs_fuel __k es_l steps pred w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_law_runs_request_eval {ε : Type} (__k : Nat) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_law_runs (ε := ε) es_l steps pred w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_law_runs_fuel __k es_l steps pred w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_law_runs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_law_runs_dispatch]
  cases __kayo_fn_eval_law_runs_fuel __k es_l steps pred w <;> rfl

theorem eval_law_runs_request_run (__k : Nat) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_law_runs (ε := Empty) es_l steps pred w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_law_runs_fuel __k es_l steps pred w := by
  unfold KayoProg.run
  rw [eval_law_runs_request_eval]
  cases __kayo_fn_eval_law_runs_fuel __k es_l steps pred w <;> rfl


theorem eval_law_steps_pairs_zero (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) :
    __kayo_fn_eval_law_steps_pairs_fuel 0 steps s1n s2n pred w = .timeout := rfl

theorem eval_law_steps_pairs_raw_succ (__k : Nat) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_law_steps_pairs steps s1n s2n pred w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_law_steps_pairs (KayoProg.run (__kayo_body_eval_law_steps_pairs steps s1n s2n pred w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_law_steps_pairs steps s1n s2n pred w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_law_steps_pairs

theorem eval_law_steps_pairs_succ (__k : Nat) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) :
    __kayo_fn_eval_law_steps_pairs_fuel (__k + 1) steps s1n s2n pred w = KayoProg.run (__kayo_body_eval_law_steps_pairs steps s1n s2n pred w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_law_steps_pairs_fuel
  rw [eval_law_steps_pairs_raw_succ]
  cases KayoProg.run (__kayo_body_eval_law_steps_pairs steps s1n s2n pred w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_law_steps_pairs_dispatch (__k : Nat) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_law_steps_pairs steps s1n s2n pred w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_law_steps_pairs (__kayo_fn_eval_law_steps_pairs_fuel __k steps s1n s2n pred w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_law_steps_pairs_raw_succ, eval_law_steps_pairs_succ]

theorem eval_law_steps_pairs_return_tag (__k : Nat) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_law_steps_pairs steps s1n s2n pred w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_law_steps_pairs __v ∧ __kayo_fn_eval_law_steps_pairs_fuel __k steps s1n s2n pred w = .ok __v := by
  rw [eval_law_steps_pairs_dispatch] at __h
  cases __r : __kayo_fn_eval_law_steps_pairs_fuel __k steps s1n s2n pred w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_law_steps_pairs_request_eval {ε : Type} (__k : Nat) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_law_steps_pairs (ε := ε) steps s1n s2n pred w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_law_steps_pairs_fuel __k steps s1n s2n pred w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_law_steps_pairs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_law_steps_pairs_dispatch]
  cases __kayo_fn_eval_law_steps_pairs_fuel __k steps s1n s2n pred w <;> rfl

theorem eval_law_steps_pairs_request_run (__k : Nat) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_law_steps_pairs (ε := Empty) steps s1n s2n pred w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_law_steps_pairs_fuel __k steps s1n s2n pred w := by
  unfold KayoProg.run
  rw [eval_law_steps_pairs_request_eval]
  cases __kayo_fn_eval_law_steps_pairs_fuel __k steps s1n s2n pred w <;> rfl


theorem eval_list_elems_eff_zero (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_list_elems_eff_fuel 0 es w env effs = .timeout := rfl

theorem eval_list_elems_eff_raw_succ (__k : Nat) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_list_elems_eff es w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_elems_eff (KayoProg.run (__kayo_body_eval_list_elems_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_list_elems_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_list_elems_eff

theorem eval_list_elems_eff_succ (__k : Nat) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_list_elems_eff_fuel (__k + 1) es w env effs = KayoProg.run (__kayo_body_eval_list_elems_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_list_elems_eff_fuel
  rw [eval_list_elems_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_list_elems_eff es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_list_elems_eff_dispatch (__k : Nat) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_elems_eff es w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_elems_eff (__kayo_fn_eval_list_elems_eff_fuel __k es w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_list_elems_eff_raw_succ, eval_list_elems_eff_succ]

theorem eval_list_elems_eff_return_tag (__k : Nat) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_elems_eff es w env effs) = .ok __out) :
    ∃ __v : ((Except EvalFlow (List KVal)) × (KayoMap String KVal)), __out = .ret_eval_list_elems_eff __v ∧ __kayo_fn_eval_list_elems_eff_fuel __k es w env effs = .ok __v := by
  rw [eval_list_elems_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_list_elems_eff_fuel __k es w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_list_elems_eff_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_list_elems_eff (ε := ε) es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_list_elems_eff_fuel __k es w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_list_elems_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_list_elems_eff_dispatch]
  cases __kayo_fn_eval_list_elems_eff_fuel __k es w env effs <;> rfl

theorem eval_list_elems_eff_request_run (__k : Nat) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_list_elems_eff (ε := Empty) es w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_list_elems_eff_fuel __k es w env effs := by
  unfold KayoProg.run
  rw [eval_list_elems_eff_request_eval]
  cases __kayo_fn_eval_list_elems_eff_fuel __k es w env effs <;> rfl


theorem eval_list_filter_loop_zero (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    __kayo_fn_eval_list_filter_loop_fuel 0 xs cl w acc = .timeout := rfl

theorem eval_list_filter_loop_raw_succ (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_list_filter_loop xs cl w acc) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_filter_loop (KayoProg.run (__kayo_body_eval_list_filter_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_list_filter_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_list_filter_loop

theorem eval_list_filter_loop_succ (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    __kayo_fn_eval_list_filter_loop_fuel (__k + 1) xs cl w acc = KayoProg.run (__kayo_body_eval_list_filter_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_list_filter_loop_fuel
  rw [eval_list_filter_loop_raw_succ]
  cases KayoProg.run (__kayo_body_eval_list_filter_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_list_filter_loop_dispatch (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_filter_loop xs cl w acc) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_filter_loop (__kayo_fn_eval_list_filter_loop_fuel __k xs cl w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_list_filter_loop_raw_succ, eval_list_filter_loop_succ]

theorem eval_list_filter_loop_return_tag (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_filter_loop xs cl w acc) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_list_filter_loop __v ∧ __kayo_fn_eval_list_filter_loop_fuel __k xs cl w acc = .ok __v := by
  rw [eval_list_filter_loop_dispatch] at __h
  cases __r : __kayo_fn_eval_list_filter_loop_fuel __k xs cl w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_list_filter_loop_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    KayoProg.eval (__kayo_req_eval_list_filter_loop (ε := ε) xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_list_filter_loop_fuel __k xs cl w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_list_filter_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_list_filter_loop_dispatch]
  cases __kayo_fn_eval_list_filter_loop_fuel __k xs cl w acc <;> rfl

theorem eval_list_filter_loop_request_run (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    KayoProg.run (__kayo_req_eval_list_filter_loop (ε := Empty) xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_list_filter_loop_fuel __k xs cl w acc := by
  unfold KayoProg.run
  rw [eval_list_filter_loop_request_eval]
  cases __kayo_fn_eval_list_filter_loop_fuel __k xs cl w acc <;> rfl


theorem eval_list_filter_map_loop_zero (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    __kayo_fn_eval_list_filter_map_loop_fuel 0 xs cl w acc = .timeout := rfl

theorem eval_list_filter_map_loop_raw_succ (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_list_filter_map_loop xs cl w acc) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_filter_map_loop (KayoProg.run (__kayo_body_eval_list_filter_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_list_filter_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_list_filter_map_loop

theorem eval_list_filter_map_loop_succ (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    __kayo_fn_eval_list_filter_map_loop_fuel (__k + 1) xs cl w acc = KayoProg.run (__kayo_body_eval_list_filter_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_list_filter_map_loop_fuel
  rw [eval_list_filter_map_loop_raw_succ]
  cases KayoProg.run (__kayo_body_eval_list_filter_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_list_filter_map_loop_dispatch (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_filter_map_loop xs cl w acc) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_filter_map_loop (__kayo_fn_eval_list_filter_map_loop_fuel __k xs cl w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_list_filter_map_loop_raw_succ, eval_list_filter_map_loop_succ]

theorem eval_list_filter_map_loop_return_tag (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_filter_map_loop xs cl w acc) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_list_filter_map_loop __v ∧ __kayo_fn_eval_list_filter_map_loop_fuel __k xs cl w acc = .ok __v := by
  rw [eval_list_filter_map_loop_dispatch] at __h
  cases __r : __kayo_fn_eval_list_filter_map_loop_fuel __k xs cl w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_list_filter_map_loop_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    KayoProg.eval (__kayo_req_eval_list_filter_map_loop (ε := ε) xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_list_filter_map_loop_fuel __k xs cl w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_list_filter_map_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_list_filter_map_loop_dispatch]
  cases __kayo_fn_eval_list_filter_map_loop_fuel __k xs cl w acc <;> rfl

theorem eval_list_filter_map_loop_request_run (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    KayoProg.run (__kayo_req_eval_list_filter_map_loop (ε := Empty) xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_list_filter_map_loop_fuel __k xs cl w acc := by
  unfold KayoProg.run
  rw [eval_list_filter_map_loop_request_eval]
  cases __kayo_fn_eval_list_filter_map_loop_fuel __k xs cl w acc <;> rfl


theorem eval_list_fold_loop_zero (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) :
    __kayo_fn_eval_list_fold_loop_fuel 0 xs acc cl w = .timeout := rfl

theorem eval_list_fold_loop_raw_succ (__k : Nat) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_list_fold_loop xs acc cl w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_fold_loop (KayoProg.run (__kayo_body_eval_list_fold_loop xs acc cl w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_list_fold_loop xs acc cl w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_list_fold_loop

theorem eval_list_fold_loop_succ (__k : Nat) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) :
    __kayo_fn_eval_list_fold_loop_fuel (__k + 1) xs acc cl w = KayoProg.run (__kayo_body_eval_list_fold_loop xs acc cl w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_list_fold_loop_fuel
  rw [eval_list_fold_loop_raw_succ]
  cases KayoProg.run (__kayo_body_eval_list_fold_loop xs acc cl w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_list_fold_loop_dispatch (__k : Nat) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_fold_loop xs acc cl w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_fold_loop (__kayo_fn_eval_list_fold_loop_fuel __k xs acc cl w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_list_fold_loop_raw_succ, eval_list_fold_loop_succ]

theorem eval_list_fold_loop_return_tag (__k : Nat) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_fold_loop xs acc cl w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_list_fold_loop __v ∧ __kayo_fn_eval_list_fold_loop_fuel __k xs acc cl w = .ok __v := by
  rw [eval_list_fold_loop_dispatch] at __h
  cases __r : __kayo_fn_eval_list_fold_loop_fuel __k xs acc cl w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_list_fold_loop_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_list_fold_loop (ε := ε) xs acc cl w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_list_fold_loop_fuel __k xs acc cl w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_list_fold_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_list_fold_loop_dispatch]
  cases __kayo_fn_eval_list_fold_loop_fuel __k xs acc cl w <;> rfl

theorem eval_list_fold_loop_request_run (__k : Nat) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_list_fold_loop (ε := Empty) xs acc cl w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_list_fold_loop_fuel __k xs acc cl w := by
  unfold KayoProg.run
  rw [eval_list_fold_loop_request_eval]
  cases __kayo_fn_eval_list_fold_loop_fuel __k xs acc cl w <;> rfl


theorem eval_list_map_loop_zero (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    __kayo_fn_eval_list_map_loop_fuel 0 xs cl w acc = .timeout := rfl

theorem eval_list_map_loop_raw_succ (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_list_map_loop xs cl w acc) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_map_loop (KayoProg.run (__kayo_body_eval_list_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_list_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_list_map_loop

theorem eval_list_map_loop_succ (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    __kayo_fn_eval_list_map_loop_fuel (__k + 1) xs cl w acc = KayoProg.run (__kayo_body_eval_list_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_list_map_loop_fuel
  rw [eval_list_map_loop_raw_succ]
  cases KayoProg.run (__kayo_body_eval_list_map_loop xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_list_map_loop_dispatch (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_map_loop xs cl w acc) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_list_map_loop (__kayo_fn_eval_list_map_loop_fuel __k xs cl w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_list_map_loop_raw_succ, eval_list_map_loop_succ]

theorem eval_list_map_loop_return_tag (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_list_map_loop xs cl w acc) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_list_map_loop __v ∧ __kayo_fn_eval_list_map_loop_fuel __k xs cl w acc = .ok __v := by
  rw [eval_list_map_loop_dispatch] at __h
  cases __r : __kayo_fn_eval_list_map_loop_fuel __k xs cl w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_list_map_loop_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    KayoProg.eval (__kayo_req_eval_list_map_loop (ε := ε) xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_list_map_loop_fuel __k xs cl w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_list_map_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_list_map_loop_dispatch]
  cases __kayo_fn_eval_list_map_loop_fuel __k xs cl w acc <;> rfl

theorem eval_list_map_loop_request_run (__k : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    KayoProg.run (__kayo_req_eval_list_map_loop (ε := Empty) xs cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_list_map_loop_fuel __k xs cl w acc := by
  unfold KayoProg.run
  rw [eval_list_map_loop_request_eval]
  cases __kayo_fn_eval_list_map_loop_fuel __k xs cl w acc <;> rfl


theorem eval_machine_init_eff_zero (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_machine_init_eff_fuel 0 mname ts fs w env effs = .timeout := rfl

theorem eval_machine_init_eff_raw_succ (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_machine_init_eff mname ts fs w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_machine_init_eff (KayoProg.run (__kayo_body_eval_machine_init_eff mname ts fs w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_machine_init_eff mname ts fs w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_machine_init_eff

theorem eval_machine_init_eff_succ (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_machine_init_eff_fuel (__k + 1) mname ts fs w env effs = KayoProg.run (__kayo_body_eval_machine_init_eff mname ts fs w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_machine_init_eff_fuel
  rw [eval_machine_init_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_machine_init_eff mname ts fs w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_machine_init_eff_dispatch (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_machine_init_eff mname ts fs w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_machine_init_eff (__kayo_fn_eval_machine_init_eff_fuel __k mname ts fs w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_machine_init_eff_raw_succ, eval_machine_init_eff_succ]

theorem eval_machine_init_eff_return_tag (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_machine_init_eff mname ts fs w env effs) = .ok __out) :
    ∃ __v : (EvalFlow × (KayoMap String KVal)), __out = .ret_eval_machine_init_eff __v ∧ __kayo_fn_eval_machine_init_eff_fuel __k mname ts fs w env effs = .ok __v := by
  rw [eval_machine_init_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_machine_init_eff_fuel __k mname ts fs w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_machine_init_eff_request_eval {ε : Type} (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_machine_init_eff (ε := ε) mname ts fs w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_machine_init_eff_fuel __k mname ts fs w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_machine_init_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_machine_init_eff_dispatch]
  cases __kayo_fn_eval_machine_init_eff_fuel __k mname ts fs w env effs <;> rfl

theorem eval_machine_init_eff_request_run (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_machine_init_eff (ε := Empty) mname ts fs w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_machine_init_eff_fuel __k mname ts fs w env effs := by
  unfold KayoProg.run
  rw [eval_machine_init_eff_request_eval]
  cases __kayo_fn_eval_machine_init_eff_fuel __k mname ts fs w env effs <;> rfl


theorem eval_machine_or_compose_run_zero (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_machine_or_compose_run_fuel 0 mname ts fm handle_arms w env = .timeout := rfl

theorem eval_machine_or_compose_run_raw_succ (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_machine_or_compose_run mname ts fm handle_arms w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_machine_or_compose_run (KayoProg.run (__kayo_body_eval_machine_or_compose_run mname ts fm handle_arms w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_machine_or_compose_run mname ts fm handle_arms w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_machine_or_compose_run

theorem eval_machine_or_compose_run_succ (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_machine_or_compose_run_fuel (__k + 1) mname ts fm handle_arms w env = KayoProg.run (__kayo_body_eval_machine_or_compose_run mname ts fm handle_arms w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_machine_or_compose_run_fuel
  rw [eval_machine_or_compose_run_raw_succ]
  cases KayoProg.run (__kayo_body_eval_machine_or_compose_run mname ts fm handle_arms w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_machine_or_compose_run_dispatch (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_machine_or_compose_run mname ts fm handle_arms w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_machine_or_compose_run (__kayo_fn_eval_machine_or_compose_run_fuel __k mname ts fm handle_arms w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_machine_or_compose_run_raw_succ, eval_machine_or_compose_run_succ]

theorem eval_machine_or_compose_run_return_tag (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_machine_or_compose_run mname ts fm handle_arms w env) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_machine_or_compose_run __v ∧ __kayo_fn_eval_machine_or_compose_run_fuel __k mname ts fm handle_arms w env = .ok __v := by
  rw [eval_machine_or_compose_run_dispatch] at __h
  cases __r : __kayo_fn_eval_machine_or_compose_run_fuel __k mname ts fm handle_arms w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_machine_or_compose_run_request_eval {ε : Type} (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_machine_or_compose_run (ε := ε) mname ts fm handle_arms w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_machine_or_compose_run_fuel __k mname ts fm handle_arms w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_machine_or_compose_run KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_machine_or_compose_run_dispatch]
  cases __kayo_fn_eval_machine_or_compose_run_fuel __k mname ts fm handle_arms w env <;> rfl

theorem eval_machine_or_compose_run_request_run (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_machine_or_compose_run (ε := Empty) mname ts fm handle_arms w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_machine_or_compose_run_fuel __k mname ts fm handle_arms w env := by
  unfold KayoProg.run
  rw [eval_machine_or_compose_run_request_eval]
  cases __kayo_fn_eval_machine_or_compose_run_fuel __k mname ts fm handle_arms w env <;> rfl


theorem eval_machine_run_eff_zero (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_machine_run_eff_fuel 0 mname ts fs arms w env effs = .timeout := rfl

theorem eval_machine_run_eff_raw_succ (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_machine_run_eff mname ts fs arms w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_machine_run_eff (KayoProg.run (__kayo_body_eval_machine_run_eff mname ts fs arms w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_machine_run_eff mname ts fs arms w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_machine_run_eff

theorem eval_machine_run_eff_succ (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_machine_run_eff_fuel (__k + 1) mname ts fs arms w env effs = KayoProg.run (__kayo_body_eval_machine_run_eff mname ts fs arms w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_machine_run_eff_fuel
  rw [eval_machine_run_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_machine_run_eff mname ts fs arms w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_machine_run_eff_dispatch (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_machine_run_eff mname ts fs arms w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_machine_run_eff (__kayo_fn_eval_machine_run_eff_fuel __k mname ts fs arms w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_machine_run_eff_raw_succ, eval_machine_run_eff_succ]

theorem eval_machine_run_eff_return_tag (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_machine_run_eff mname ts fs arms w env effs) = .ok __out) :
    ∃ __v : (EvalFlow × (KayoMap String KVal)), __out = .ret_eval_machine_run_eff __v ∧ __kayo_fn_eval_machine_run_eff_fuel __k mname ts fs arms w env effs = .ok __v := by
  rw [eval_machine_run_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_machine_run_eff_fuel __k mname ts fs arms w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_machine_run_eff_request_eval {ε : Type} (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_machine_run_eff (ε := ε) mname ts fs arms w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_machine_run_eff_fuel __k mname ts fs arms w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_machine_run_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_machine_run_eff_dispatch]
  cases __kayo_fn_eval_machine_run_eff_fuel __k mname ts fs arms w env effs <;> rfl

theorem eval_machine_run_eff_request_run (__k : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_machine_run_eff (ε := Empty) mname ts fs arms w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_machine_run_eff_fuel __k mname ts fs arms w env effs := by
  unfold KayoProg.run
  rw [eval_machine_run_eff_request_eval]
  cases __kayo_fn_eval_machine_run_eff_fuel __k mname ts fs arms w env effs <;> rfl


theorem eval_map_map_step_pure_zero (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) :
    __kayo_fn_eval_map_map_step_pure_fuel 0 entries cl w new_map outputs = .timeout := rfl

theorem eval_map_map_step_pure_raw_succ (__k : Nat) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_map_map_step_pure entries cl w new_map outputs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_map_map_step_pure (KayoProg.run (__kayo_body_eval_map_map_step_pure entries cl w new_map outputs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_map_map_step_pure entries cl w new_map outputs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_map_map_step_pure

theorem eval_map_map_step_pure_succ (__k : Nat) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) :
    __kayo_fn_eval_map_map_step_pure_fuel (__k + 1) entries cl w new_map outputs = KayoProg.run (__kayo_body_eval_map_map_step_pure entries cl w new_map outputs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_map_map_step_pure_fuel
  rw [eval_map_map_step_pure_raw_succ]
  cases KayoProg.run (__kayo_body_eval_map_map_step_pure entries cl w new_map outputs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_map_map_step_pure_dispatch (__k : Nat) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_map_map_step_pure entries cl w new_map outputs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_map_map_step_pure (__kayo_fn_eval_map_map_step_pure_fuel __k entries cl w new_map outputs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_map_map_step_pure_raw_succ, eval_map_map_step_pure_succ]

theorem eval_map_map_step_pure_return_tag (__k : Nat) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_map_map_step_pure entries cl w new_map outputs) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_map_map_step_pure __v ∧ __kayo_fn_eval_map_map_step_pure_fuel __k entries cl w new_map outputs = .ok __v := by
  rw [eval_map_map_step_pure_dispatch] at __h
  cases __r : __kayo_fn_eval_map_map_step_pure_fuel __k entries cl w new_map outputs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_map_map_step_pure_request_eval {ε : Type} (__k : Nat) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) :
    KayoProg.eval (__kayo_req_eval_map_map_step_pure (ε := ε) entries cl w new_map outputs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_map_map_step_pure_fuel __k entries cl w new_map outputs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_map_map_step_pure KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_map_map_step_pure_dispatch]
  cases __kayo_fn_eval_map_map_step_pure_fuel __k entries cl w new_map outputs <;> rfl

theorem eval_map_map_step_pure_request_run (__k : Nat) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) :
    KayoProg.run (__kayo_req_eval_map_map_step_pure (ε := Empty) entries cl w new_map outputs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_map_map_step_pure_fuel __k entries cl w new_map outputs := by
  unfold KayoProg.run
  rw [eval_map_map_step_pure_request_eval]
  cases __kayo_fn_eval_map_map_step_pure_fuel __k entries cl w new_map outputs <;> rfl


theorem eval_map_reduce_by_key_loop_zero (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    __kayo_fn_eval_map_reduce_by_key_loop_fuel 0 es init_v cl w acc = .timeout := rfl

theorem eval_map_reduce_by_key_loop_raw_succ (__k : Nat) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_map_reduce_by_key_loop es init_v cl w acc) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_map_reduce_by_key_loop (KayoProg.run (__kayo_body_eval_map_reduce_by_key_loop es init_v cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_map_reduce_by_key_loop es init_v cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_map_reduce_by_key_loop

theorem eval_map_reduce_by_key_loop_succ (__k : Nat) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    __kayo_fn_eval_map_reduce_by_key_loop_fuel (__k + 1) es init_v cl w acc = KayoProg.run (__kayo_body_eval_map_reduce_by_key_loop es init_v cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_map_reduce_by_key_loop_fuel
  rw [eval_map_reduce_by_key_loop_raw_succ]
  cases KayoProg.run (__kayo_body_eval_map_reduce_by_key_loop es init_v cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_map_reduce_by_key_loop_dispatch (__k : Nat) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_map_reduce_by_key_loop es init_v cl w acc) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_map_reduce_by_key_loop (__kayo_fn_eval_map_reduce_by_key_loop_fuel __k es init_v cl w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_map_reduce_by_key_loop_raw_succ, eval_map_reduce_by_key_loop_succ]

theorem eval_map_reduce_by_key_loop_return_tag (__k : Nat) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_map_reduce_by_key_loop es init_v cl w acc) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_map_reduce_by_key_loop __v ∧ __kayo_fn_eval_map_reduce_by_key_loop_fuel __k es init_v cl w acc = .ok __v := by
  rw [eval_map_reduce_by_key_loop_dispatch] at __h
  cases __r : __kayo_fn_eval_map_reduce_by_key_loop_fuel __k es init_v cl w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_map_reduce_by_key_loop_request_eval {ε : Type} (__k : Nat) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    KayoProg.eval (__kayo_req_eval_map_reduce_by_key_loop (ε := ε) es init_v cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_map_reduce_by_key_loop_fuel __k es init_v cl w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_map_reduce_by_key_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_map_reduce_by_key_loop_dispatch]
  cases __kayo_fn_eval_map_reduce_by_key_loop_fuel __k es init_v cl w acc <;> rfl

theorem eval_map_reduce_by_key_loop_request_run (__k : Nat) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    KayoProg.run (__kayo_req_eval_map_reduce_by_key_loop (ε := Empty) es init_v cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_map_reduce_by_key_loop_fuel __k es init_v cl w acc := by
  unfold KayoProg.run
  rw [eval_map_reduce_by_key_loop_request_eval]
  cases __kayo_fn_eval_map_reduce_by_key_loop_fuel __k es init_v cl w acc <;> rfl


theorem eval_map_retain_loop_zero (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    __kayo_fn_eval_map_retain_loop_fuel 0 es cl w acc = .timeout := rfl

theorem eval_map_retain_loop_raw_succ (__k : Nat) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_map_retain_loop es cl w acc) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_map_retain_loop (KayoProg.run (__kayo_body_eval_map_retain_loop es cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_map_retain_loop es cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_map_retain_loop

theorem eval_map_retain_loop_succ (__k : Nat) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    __kayo_fn_eval_map_retain_loop_fuel (__k + 1) es cl w acc = KayoProg.run (__kayo_body_eval_map_retain_loop es cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_map_retain_loop_fuel
  rw [eval_map_retain_loop_raw_succ]
  cases KayoProg.run (__kayo_body_eval_map_retain_loop es cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_map_retain_loop_dispatch (__k : Nat) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_map_retain_loop es cl w acc) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_map_retain_loop (__kayo_fn_eval_map_retain_loop_fuel __k es cl w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_map_retain_loop_raw_succ, eval_map_retain_loop_succ]

theorem eval_map_retain_loop_return_tag (__k : Nat) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_map_retain_loop es cl w acc) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_map_retain_loop __v ∧ __kayo_fn_eval_map_retain_loop_fuel __k es cl w acc = .ok __v := by
  rw [eval_map_retain_loop_dispatch] at __h
  cases __r : __kayo_fn_eval_map_retain_loop_fuel __k es cl w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_map_retain_loop_request_eval {ε : Type} (__k : Nat) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    KayoProg.eval (__kayo_req_eval_map_retain_loop (ε := ε) es cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_map_retain_loop_fuel __k es cl w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_map_retain_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_map_retain_loop_dispatch]
  cases __kayo_fn_eval_map_retain_loop_fuel __k es cl w acc <;> rfl

theorem eval_map_retain_loop_request_run (__k : Nat) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    KayoProg.run (__kayo_req_eval_map_retain_loop (ε := Empty) es cl w acc) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_map_retain_loop_fuel __k es cl w acc := by
  unfold KayoProg.run
  rw [eval_map_retain_loop_request_eval]
  cases __kayo_fn_eval_map_retain_loop_fuel __k es cl w acc <;> rfl


theorem eval_match_arms_eff_zero (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_match_arms_eff_fuel 0 arms scr w env effs = .timeout := rfl

theorem eval_match_arms_eff_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_match_arms_eff arms scr w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_match_arms_eff (KayoProg.run (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_match_arms_eff

theorem eval_match_arms_eff_succ (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_match_arms_eff_fuel (__k + 1) arms scr w env effs = KayoProg.run (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_match_arms_eff_fuel
  rw [eval_match_arms_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_match_arms_eff_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_match_arms_eff arms scr w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_match_arms_eff (__kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_match_arms_eff_raw_succ, eval_match_arms_eff_succ]

theorem eval_match_arms_eff_return_tag (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_match_arms_eff arms scr w env effs) = .ok __out) :
    ∃ __v : (EvalFlow × (KayoMap String KVal)), __out = .ret_eval_match_arms_eff __v ∧ __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs = .ok __v := by
  rw [eval_match_arms_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_match_arms_eff_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_match_arms_eff (ε := ε) arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_match_arms_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_match_arms_eff_dispatch]
  cases __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs <;> rfl

theorem eval_match_arms_eff_request_run (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_match_arms_eff (ε := Empty) arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs := by
  unfold KayoProg.run
  rw [eval_match_arms_eff_request_eval]
  cases __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs <;> rfl


theorem eval_pool_map_step_pure_zero (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) :
    __kayo_fn_eval_pool_map_step_pure_fuel 0 pm next_id entries cl w new_items outputs = .timeout := rfl

theorem eval_pool_map_step_pure_raw_succ (__k : Nat) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_pool_map_step_pure (KayoProg.run (__kayo_body_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_pool_map_step_pure

theorem eval_pool_map_step_pure_succ (__k : Nat) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) :
    __kayo_fn_eval_pool_map_step_pure_fuel (__k + 1) pm next_id entries cl w new_items outputs = KayoProg.run (__kayo_body_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_pool_map_step_pure_fuel
  rw [eval_pool_map_step_pure_raw_succ]
  cases KayoProg.run (__kayo_body_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_pool_map_step_pure_dispatch (__k : Nat) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_pool_map_step_pure (__kayo_fn_eval_pool_map_step_pure_fuel __k pm next_id entries cl w new_items outputs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_pool_map_step_pure_raw_succ, eval_pool_map_step_pure_succ]

theorem eval_pool_map_step_pure_return_tag (__k : Nat) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_pool_map_step_pure __v ∧ __kayo_fn_eval_pool_map_step_pure_fuel __k pm next_id entries cl w new_items outputs = .ok __v := by
  rw [eval_pool_map_step_pure_dispatch] at __h
  cases __r : __kayo_fn_eval_pool_map_step_pure_fuel __k pm next_id entries cl w new_items outputs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_pool_map_step_pure_request_eval {ε : Type} (__k : Nat) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) :
    KayoProg.eval (__kayo_req_eval_pool_map_step_pure (ε := ε) pm next_id entries cl w new_items outputs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_pool_map_step_pure_fuel __k pm next_id entries cl w new_items outputs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_pool_map_step_pure KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_pool_map_step_pure_dispatch]
  cases __kayo_fn_eval_pool_map_step_pure_fuel __k pm next_id entries cl w new_items outputs <;> rfl

theorem eval_pool_map_step_pure_request_run (__k : Nat) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) :
    KayoProg.run (__kayo_req_eval_pool_map_step_pure (ε := Empty) pm next_id entries cl w new_items outputs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_pool_map_step_pure_fuel __k pm next_id entries cl w new_items outputs := by
  unfold KayoProg.run
  rw [eval_pool_map_step_pure_request_eval]
  cases __kayo_fn_eval_pool_map_step_pure_fuel __k pm next_id entries cl w new_items outputs <;> rfl


theorem eval_qual_call_dispatch_zero (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_qual_call_dispatch_fuel 0 ns op args w effs = .timeout := rfl

theorem eval_qual_call_dispatch_raw_succ (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_qual_call_dispatch ns op args w effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_qual_call_dispatch (KayoProg.run (__kayo_body_eval_qual_call_dispatch ns op args w effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_qual_call_dispatch ns op args w effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_qual_call_dispatch

theorem eval_qual_call_dispatch_succ (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_qual_call_dispatch_fuel (__k + 1) ns op args w effs = KayoProg.run (__kayo_body_eval_qual_call_dispatch ns op args w effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_qual_call_dispatch_fuel
  rw [eval_qual_call_dispatch_raw_succ]
  cases KayoProg.run (__kayo_body_eval_qual_call_dispatch ns op args w effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_qual_call_dispatch_dispatch (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_qual_call_dispatch ns op args w effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_qual_call_dispatch (__kayo_fn_eval_qual_call_dispatch_fuel __k ns op args w effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_qual_call_dispatch_raw_succ, eval_qual_call_dispatch_succ]

theorem eval_qual_call_dispatch_return_tag (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_qual_call_dispatch ns op args w effs) = .ok __out) :
    ∃ __v : (EvalFlow × (KayoMap String KVal)), __out = .ret_eval_qual_call_dispatch __v ∧ __kayo_fn_eval_qual_call_dispatch_fuel __k ns op args w effs = .ok __v := by
  rw [eval_qual_call_dispatch_dispatch] at __h
  cases __r : __kayo_fn_eval_qual_call_dispatch_fuel __k ns op args w effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_qual_call_dispatch_request_eval {ε : Type} (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_qual_call_dispatch (ε := ε) ns op args w effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_qual_call_dispatch_fuel __k ns op args w effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_qual_call_dispatch KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_qual_call_dispatch_dispatch]
  cases __kayo_fn_eval_qual_call_dispatch_fuel __k ns op args w effs <;> rfl

theorem eval_qual_call_dispatch_request_run (__k : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_qual_call_dispatch (ε := Empty) ns op args w effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_qual_call_dispatch_fuel __k ns op args w effs := by
  unfold KayoProg.run
  rw [eval_qual_call_dispatch_request_eval]
  cases __kayo_fn_eval_qual_call_dispatch_fuel __k ns op args w effs <;> rfl


theorem eval_rule_where_eff_zero (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_rule_where_eff_fuel 0 b w env emitted effs = .timeout := rfl

theorem eval_rule_where_eff_raw_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_rule_where_eff b w env emitted effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_rule_where_eff (KayoProg.run (__kayo_body_eval_rule_where_eff b w env emitted effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_rule_where_eff b w env emitted effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_rule_where_eff

theorem eval_rule_where_eff_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_rule_where_eff_fuel (__k + 1) b w env emitted effs = KayoProg.run (__kayo_body_eval_rule_where_eff b w env emitted effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_rule_where_eff_fuel
  rw [eval_rule_where_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_rule_where_eff b w env emitted effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_rule_where_eff_dispatch (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_rule_where_eff b w env emitted effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_rule_where_eff (__kayo_fn_eval_rule_where_eff_fuel __k b w env emitted effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_rule_where_eff_raw_succ, eval_rule_where_eff_succ]

theorem eval_rule_where_eff_return_tag (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_rule_where_eff b w env emitted effs) = .ok __out) :
    ∃ __v : (WhereOutcome × (KayoMap String KVal)), __out = .ret_eval_rule_where_eff __v ∧ __kayo_fn_eval_rule_where_eff_fuel __k b w env emitted effs = .ok __v := by
  rw [eval_rule_where_eff_dispatch] at __h
  cases __r : __kayo_fn_eval_rule_where_eff_fuel __k b w env emitted effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_rule_where_eff_request_eval {ε : Type} (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_rule_where_eff (ε := ε) b w env emitted effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_rule_where_eff_fuel __k b w env emitted effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_rule_where_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_rule_where_eff_dispatch]
  cases __kayo_fn_eval_rule_where_eff_fuel __k b w env emitted effs <;> rfl

theorem eval_rule_where_eff_request_run (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_rule_where_eff (ε := Empty) b w env emitted effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_rule_where_eff_fuel __k b w env emitted effs := by
  unfold KayoProg.run
  rw [eval_rule_where_eff_request_eval]
  cases __kayo_fn_eval_rule_where_eff_fuel __k b w env emitted effs <;> rfl


theorem eval_self_tail_call_zero (callee : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_self_tail_call_fuel 0 callee args w = .timeout := rfl

theorem eval_self_tail_call_raw_succ (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_self_tail_call callee args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_self_tail_call (KayoProg.run (__kayo_body_eval_self_tail_call callee args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_self_tail_call callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_self_tail_call

theorem eval_self_tail_call_succ (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_self_tail_call_fuel (__k + 1) callee args w = KayoProg.run (__kayo_body_eval_self_tail_call callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_self_tail_call_fuel
  rw [eval_self_tail_call_raw_succ]
  cases KayoProg.run (__kayo_body_eval_self_tail_call callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_self_tail_call_dispatch (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_self_tail_call callee args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_self_tail_call (__kayo_fn_eval_self_tail_call_fuel __k callee args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_self_tail_call_raw_succ, eval_self_tail_call_succ]

theorem eval_self_tail_call_return_tag (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_self_tail_call callee args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_self_tail_call __v ∧ __kayo_fn_eval_self_tail_call_fuel __k callee args w = .ok __v := by
  rw [eval_self_tail_call_dispatch] at __h
  cases __r : __kayo_fn_eval_self_tail_call_fuel __k callee args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_self_tail_call_request_eval {ε : Type} (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_self_tail_call (ε := ε) callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_self_tail_call_fuel __k callee args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_self_tail_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_self_tail_call_dispatch]
  cases __kayo_fn_eval_self_tail_call_fuel __k callee args w <;> rfl

theorem eval_self_tail_call_request_run (__k : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_self_tail_call (ε := Empty) callee args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_self_tail_call_fuel __k callee args w := by
  unfold KayoProg.run
  rw [eval_self_tail_call_request_eval]
  cases __kayo_fn_eval_self_tail_call_fuel __k callee args w <;> rfl


theorem eval_state_expr_zero (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_state_expr_fuel 0 se sm w env = .timeout := rfl

theorem eval_state_expr_raw_succ (__k : Nat) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_state_expr se sm w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_state_expr (KayoProg.run (__kayo_body_eval_state_expr se sm w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_state_expr se sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_state_expr

theorem eval_state_expr_succ (__k : Nat) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_state_expr_fuel (__k + 1) se sm w env = KayoProg.run (__kayo_body_eval_state_expr se sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_state_expr_fuel
  rw [eval_state_expr_raw_succ]
  cases KayoProg.run (__kayo_body_eval_state_expr se sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_state_expr_dispatch (__k : Nat) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_state_expr se sm w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_state_expr (__kayo_fn_eval_state_expr_fuel __k se sm w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_state_expr_raw_succ, eval_state_expr_succ]

theorem eval_state_expr_return_tag (__k : Nat) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_state_expr se sm w env) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_state_expr __v ∧ __kayo_fn_eval_state_expr_fuel __k se sm w env = .ok __v := by
  rw [eval_state_expr_dispatch] at __h
  cases __r : __kayo_fn_eval_state_expr_fuel __k se sm w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_state_expr_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_state_expr (ε := ε) se sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_state_expr_fuel __k se sm w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_state_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_state_expr_dispatch]
  cases __kayo_fn_eval_state_expr_fuel __k se sm w env <;> rfl

theorem eval_state_expr_request_run (__k : Nat) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_state_expr (ε := Empty) se sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_state_expr_fuel __k se sm w env := by
  unfold KayoProg.run
  rw [eval_state_expr_request_eval]
  cases __kayo_fn_eval_state_expr_fuel __k se sm w env <;> rfl


theorem eval_state_match_arms_zero (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_state_match_arms_fuel 0 arms sv sm w env = .timeout := rfl

theorem eval_state_match_arms_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_state_match_arms arms sv sm w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_state_match_arms (KayoProg.run (__kayo_body_eval_state_match_arms arms sv sm w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_state_match_arms arms sv sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_state_match_arms

theorem eval_state_match_arms_succ (__k : Nat) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_state_match_arms_fuel (__k + 1) arms sv sm w env = KayoProg.run (__kayo_body_eval_state_match_arms arms sv sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_state_match_arms_fuel
  rw [eval_state_match_arms_raw_succ]
  cases KayoProg.run (__kayo_body_eval_state_match_arms arms sv sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_state_match_arms_dispatch (__k : Nat) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_state_match_arms arms sv sm w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_state_match_arms (__kayo_fn_eval_state_match_arms_fuel __k arms sv sm w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_state_match_arms_raw_succ, eval_state_match_arms_succ]

theorem eval_state_match_arms_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_state_match_arms arms sv sm w env) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_state_match_arms __v ∧ __kayo_fn_eval_state_match_arms_fuel __k arms sv sm w env = .ok __v := by
  rw [eval_state_match_arms_dispatch] at __h
  cases __r : __kayo_fn_eval_state_match_arms_fuel __k arms sv sm w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_state_match_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_state_match_arms (ε := ε) arms sv sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_state_match_arms_fuel __k arms sv sm w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_state_match_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_state_match_arms_dispatch]
  cases __kayo_fn_eval_state_match_arms_fuel __k arms sv sm w env <;> rfl

theorem eval_state_match_arms_request_run (__k : Nat) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_state_match_arms (ε := Empty) arms sv sm w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_state_match_arms_fuel __k arms sv sm w env := by
  unfold KayoProg.run
  rw [eval_state_match_arms_request_eval]
  cases __kayo_fn_eval_state_match_arms_fuel __k arms sv sm w env <;> rfl


theorem eval_submachine_method_call_zero (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_submachine_method_call_fuel 0 sub_val rname args w = .timeout := rfl

theorem eval_submachine_method_call_raw_succ (__k : Nat) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_submachine_method_call sub_val rname args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_submachine_method_call (KayoProg.run (__kayo_body_eval_submachine_method_call sub_val rname args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_submachine_method_call sub_val rname args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_submachine_method_call

theorem eval_submachine_method_call_succ (__k : Nat) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_submachine_method_call_fuel (__k + 1) sub_val rname args w = KayoProg.run (__kayo_body_eval_submachine_method_call sub_val rname args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_submachine_method_call_fuel
  rw [eval_submachine_method_call_raw_succ]
  cases KayoProg.run (__kayo_body_eval_submachine_method_call sub_val rname args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_submachine_method_call_dispatch (__k : Nat) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_submachine_method_call sub_val rname args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_submachine_method_call (__kayo_fn_eval_submachine_method_call_fuel __k sub_val rname args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_submachine_method_call_raw_succ, eval_submachine_method_call_succ]

theorem eval_submachine_method_call_return_tag (__k : Nat) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_submachine_method_call sub_val rname args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_submachine_method_call __v ∧ __kayo_fn_eval_submachine_method_call_fuel __k sub_val rname args w = .ok __v := by
  rw [eval_submachine_method_call_dispatch] at __h
  cases __r : __kayo_fn_eval_submachine_method_call_fuel __k sub_val rname args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_submachine_method_call_request_eval {ε : Type} (__k : Nat) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_submachine_method_call (ε := ε) sub_val rname args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_submachine_method_call_fuel __k sub_val rname args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_submachine_method_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_submachine_method_call_dispatch]
  cases __kayo_fn_eval_submachine_method_call_fuel __k sub_val rname args w <;> rfl

theorem eval_submachine_method_call_request_run (__k : Nat) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_submachine_method_call (ε := Empty) sub_val rname args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_submachine_method_call_fuel __k sub_val rname args w := by
  unfold KayoProg.run
  rw [eval_submachine_method_call_request_eval]
  cases __kayo_fn_eval_submachine_method_call_fuel __k sub_val rname args w <;> rfl


theorem eval_trace_method_call_zero (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_trace_method_call_fuel 0 rv mname args w = .timeout := rfl

theorem eval_trace_method_call_raw_succ (__k : Nat) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_trace_method_call rv mname args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_trace_method_call (KayoProg.run (__kayo_body_eval_trace_method_call rv mname args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_trace_method_call rv mname args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_trace_method_call

theorem eval_trace_method_call_succ (__k : Nat) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_eval_trace_method_call_fuel (__k + 1) rv mname args w = KayoProg.run (__kayo_body_eval_trace_method_call rv mname args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_trace_method_call_fuel
  rw [eval_trace_method_call_raw_succ]
  cases KayoProg.run (__kayo_body_eval_trace_method_call rv mname args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_trace_method_call_dispatch (__k : Nat) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_trace_method_call rv mname args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_trace_method_call (__kayo_fn_eval_trace_method_call_fuel __k rv mname args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_trace_method_call_raw_succ, eval_trace_method_call_succ]

theorem eval_trace_method_call_return_tag (__k : Nat) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_trace_method_call rv mname args w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_trace_method_call __v ∧ __kayo_fn_eval_trace_method_call_fuel __k rv mname args w = .ok __v := by
  rw [eval_trace_method_call_dispatch] at __h
  cases __r : __kayo_fn_eval_trace_method_call_fuel __k rv mname args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_trace_method_call_request_eval {ε : Type} (__k : Nat) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_trace_method_call (ε := ε) rv mname args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_trace_method_call_fuel __k rv mname args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_trace_method_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_trace_method_call_dispatch]
  cases __kayo_fn_eval_trace_method_call_fuel __k rv mname args w <;> rfl

theorem eval_trace_method_call_request_run (__k : Nat) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_trace_method_call (ε := Empty) rv mname args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_trace_method_call_fuel __k rv mname args w := by
  unfold KayoProg.run
  rw [eval_trace_method_call_request_eval]
  cases __kayo_fn_eval_trace_method_call_fuel __k rv mname args w <;> rfl


theorem eval_where_guard_zero (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_where_guard_fuel 0 b w env = .timeout := rfl

theorem eval_where_guard_raw_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_where_guard b w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_where_guard (KayoProg.run (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_where_guard

theorem eval_where_guard_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_where_guard_fuel (__k + 1) b w env = KayoProg.run (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_where_guard_fuel
  rw [eval_where_guard_raw_succ]
  cases KayoProg.run (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_where_guard_dispatch (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_where_guard b w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_where_guard (__kayo_fn_eval_where_guard_fuel __k b w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_where_guard_raw_succ, eval_where_guard_succ]

theorem eval_where_guard_return_tag (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_where_guard b w env) = .ok __out) :
    ∃ __v : (Except String (Option (KayoMap String KVal))), __out = .ret_eval_where_guard __v ∧ __kayo_fn_eval_where_guard_fuel __k b w env = .ok __v := by
  rw [eval_where_guard_dispatch] at __h
  cases __r : __kayo_fn_eval_where_guard_fuel __k b w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_where_guard_request_eval {ε : Type} (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_where_guard (ε := ε) b w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_where_guard_fuel __k b w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_where_guard KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_where_guard_dispatch]
  cases __kayo_fn_eval_where_guard_fuel __k b w env <;> rfl

theorem eval_where_guard_request_run (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_where_guard (ε := Empty) b w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_where_guard_fuel __k b w env := by
  unfold KayoProg.run
  rw [eval_where_guard_request_eval]
  cases __kayo_fn_eval_where_guard_fuel __k b w env <;> rfl


theorem invoke_effect_handler_zero (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_invoke_effect_handler_fuel 0 h_val op args w = .timeout := rfl

theorem invoke_effect_handler_raw_succ (__k : Nat) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_invoke_effect_handler h_val op args w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_invoke_effect_handler (KayoProg.run (__kayo_body_invoke_effect_handler h_val op args w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_invoke_effect_handler h_val op args w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_invoke_effect_handler

theorem invoke_effect_handler_succ (__k : Nat) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) :
    __kayo_fn_invoke_effect_handler_fuel (__k + 1) h_val op args w = KayoProg.run (__kayo_body_invoke_effect_handler h_val op args w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_invoke_effect_handler_fuel
  rw [invoke_effect_handler_raw_succ]
  cases KayoProg.run (__kayo_body_invoke_effect_handler h_val op args w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem invoke_effect_handler_dispatch (__k : Nat) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_invoke_effect_handler h_val op args w) = tagOutcome kayo_apply_rule_writes_effOut.ret_invoke_effect_handler (__kayo_fn_invoke_effect_handler_fuel __k h_val op args w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [invoke_effect_handler_raw_succ, invoke_effect_handler_succ]

theorem invoke_effect_handler_return_tag (__k : Nat) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_invoke_effect_handler h_val op args w) = .ok __out) :
    ∃ __v : (Except EvalFlow (KVal × KVal)), __out = .ret_invoke_effect_handler __v ∧ __kayo_fn_invoke_effect_handler_fuel __k h_val op args w = .ok __v := by
  rw [invoke_effect_handler_dispatch] at __h
  cases __r : __kayo_fn_invoke_effect_handler_fuel __k h_val op args w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem invoke_effect_handler_request_eval {ε : Type} (__k : Nat) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_invoke_effect_handler (ε := ε) h_val op args w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_invoke_effect_handler_fuel __k h_val op args w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_invoke_effect_handler KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, invoke_effect_handler_dispatch]
  cases __kayo_fn_invoke_effect_handler_fuel __k h_val op args w <;> rfl

theorem invoke_effect_handler_request_run (__k : Nat) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_invoke_effect_handler (ε := Empty) h_val op args w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_invoke_effect_handler_fuel __k h_val op args w := by
  unfold KayoProg.run
  rw [invoke_effect_handler_request_eval]
  cases __kayo_fn_invoke_effect_handler_fuel __k h_val op args w <;> rfl


theorem machine_run_loop_zero (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    __kayo_fn_machine_run_loop_fuel 0 sm steps cur_step handle_arms w env budget = .timeout := rfl

theorem machine_run_loop_raw_succ (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_machine_run_loop sm steps cur_step handle_arms w env budget) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_machine_run_loop (KayoProg.run (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_machine_run_loop

theorem machine_run_loop_succ (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    __kayo_fn_machine_run_loop_fuel (__k + 1) sm steps cur_step handle_arms w env budget = KayoProg.run (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_machine_run_loop_fuel
  rw [machine_run_loop_raw_succ]
  cases KayoProg.run (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem machine_run_loop_dispatch (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_machine_run_loop sm steps cur_step handle_arms w env budget) = tagOutcome kayo_apply_rule_writes_effOut.ret_machine_run_loop (__kayo_fn_machine_run_loop_fuel __k sm steps cur_step handle_arms w env budget) := by
  cases __k with
  | zero => rfl
  | succ k => rw [machine_run_loop_raw_succ, machine_run_loop_succ]

theorem machine_run_loop_return_tag (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_machine_run_loop sm steps cur_step handle_arms w env budget) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_machine_run_loop __v ∧ __kayo_fn_machine_run_loop_fuel __k sm steps cur_step handle_arms w env budget = .ok __v := by
  rw [machine_run_loop_dispatch] at __h
  cases __r : __kayo_fn_machine_run_loop_fuel __k sm steps cur_step handle_arms w env budget <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem machine_run_loop_request_eval {ε : Type} (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    KayoProg.eval (__kayo_req_machine_run_loop (ε := ε) sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_machine_run_loop_fuel __k sm steps cur_step handle_arms w env budget with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_machine_run_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, machine_run_loop_dispatch]
  cases __kayo_fn_machine_run_loop_fuel __k sm steps cur_step handle_arms w env budget <;> rfl

theorem machine_run_loop_request_run (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    KayoProg.run (__kayo_req_machine_run_loop (ε := Empty) sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_machine_run_loop_fuel __k sm steps cur_step handle_arms w env budget := by
  unfold KayoProg.run
  rw [machine_run_loop_request_eval]
  cases __kayo_fn_machine_run_loop_fuel __k sm steps cur_step handle_arms w env budget <;> rfl


theorem obj_apply_guarded_rule_zero (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) :
    __kayo_fn_obj_apply_guarded_rule_fuel 0 r popped end_pos param_env w = .timeout := rfl

theorem obj_apply_guarded_rule_raw_succ (__k : Nat) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_obj_apply_guarded_rule r popped end_pos param_env w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_obj_apply_guarded_rule (KayoProg.run (__kayo_body_obj_apply_guarded_rule r popped end_pos param_env w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_apply_guarded_rule r popped end_pos param_env w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_obj_apply_guarded_rule

theorem obj_apply_guarded_rule_succ (__k : Nat) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) :
    __kayo_fn_obj_apply_guarded_rule_fuel (__k + 1) r popped end_pos param_env w = KayoProg.run (__kayo_body_obj_apply_guarded_rule r popped end_pos param_env w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_obj_apply_guarded_rule_fuel
  rw [obj_apply_guarded_rule_raw_succ]
  cases KayoProg.run (__kayo_body_obj_apply_guarded_rule r popped end_pos param_env w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem obj_apply_guarded_rule_dispatch (__k : Nat) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_apply_guarded_rule r popped end_pos param_env w) = tagOutcome kayo_apply_rule_writes_effOut.ret_obj_apply_guarded_rule (__kayo_fn_obj_apply_guarded_rule_fuel __k r popped end_pos param_env w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_apply_guarded_rule_raw_succ, obj_apply_guarded_rule_succ]

theorem obj_apply_guarded_rule_return_tag (__k : Nat) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_apply_guarded_rule r popped end_pos param_env w) = .ok __out) :
    ∃ __v : (List (KVal × UInt64)), __out = .ret_obj_apply_guarded_rule __v ∧ __kayo_fn_obj_apply_guarded_rule_fuel __k r popped end_pos param_env w = .ok __v := by
  rw [obj_apply_guarded_rule_dispatch] at __h
  cases __r : __kayo_fn_obj_apply_guarded_rule_fuel __k r popped end_pos param_env w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_apply_guarded_rule_request_eval {ε : Type} (__k : Nat) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_obj_apply_guarded_rule (ε := ε) r popped end_pos param_env w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_obj_apply_guarded_rule_fuel __k r popped end_pos param_env w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_apply_guarded_rule KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_apply_guarded_rule_dispatch]
  cases __kayo_fn_obj_apply_guarded_rule_fuel __k r popped end_pos param_env w <;> rfl

theorem obj_apply_guarded_rule_request_run (__k : Nat) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_obj_apply_guarded_rule (ε := Empty) r popped end_pos param_env w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_obj_apply_guarded_rule_fuel __k r popped end_pos param_env w := by
  unfold KayoProg.run
  rw [obj_apply_guarded_rule_request_eval]
  cases __kayo_fn_obj_apply_guarded_rule_fuel __k r popped end_pos param_env w <;> rfl


theorem obj_extend_left_rec_zero (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) :
    __kayo_fn_obj_extend_left_rec_fuel 0 g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st = .timeout := rfl

theorem obj_extend_left_rec_raw_succ (__k : Nat) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_obj_extend_left_rec (KayoProg.run (__kayo_body_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_obj_extend_left_rec

theorem obj_extend_left_rec_succ (__k : Nat) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) :
    __kayo_fn_obj_extend_left_rec_fuel (__k + 1) g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st = KayoProg.run (__kayo_body_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_obj_extend_left_rec_fuel
  rw [obj_extend_left_rec_raw_succ]
  cases KayoProg.run (__kayo_body_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem obj_extend_left_rec_dispatch (__k : Nat) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) = tagOutcome kayo_apply_rule_writes_effOut.ret_obj_extend_left_rec (__kayo_fn_obj_extend_left_rec_fuel __k g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_extend_left_rec_raw_succ, obj_extend_left_rec_succ]

theorem obj_extend_left_rec_return_tag (__k : Nat) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) = .ok __out) :
    ∃ __v : ((List (KVal × UInt64)) × ((KayoSet UInt64) × ((KayoSet UInt64) × GuardMemo))), __out = .ret_obj_extend_left_rec __v ∧ __kayo_fn_obj_extend_left_rec_fuel __k g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st = .ok __v := by
  rw [obj_extend_left_rec_dispatch] at __h
  cases __r : __kayo_fn_obj_extend_left_rec_fuel __k g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_extend_left_rec_request_eval {ε : Type} (__k : Nat) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) :
    KayoProg.eval (__kayo_req_obj_extend_left_rec (ε := ε) g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_obj_extend_left_rec_fuel __k g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_extend_left_rec KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_extend_left_rec_dispatch]
  cases __kayo_fn_obj_extend_left_rec_fuel __k g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st <;> rfl

theorem obj_extend_left_rec_request_run (__k : Nat) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) :
    KayoProg.run (__kayo_req_obj_extend_left_rec (ε := Empty) g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_obj_extend_left_rec_fuel __k g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st := by
  unfold KayoProg.run
  rw [obj_extend_left_rec_request_eval]
  cases __kayo_fn_obj_extend_left_rec_fuel __k g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st <;> rfl


theorem obj_parse_guarded_nt_zero (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    __kayo_fn_obj_parse_guarded_nt_fuel 0 g nt param_vals toks pos w active cur_depth st = .timeout := rfl

theorem obj_parse_guarded_nt_raw_succ (__k : Nat) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_guarded_nt (KayoProg.run (__kayo_body_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_obj_parse_guarded_nt

theorem obj_parse_guarded_nt_succ (__k : Nat) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    __kayo_fn_obj_parse_guarded_nt_fuel (__k + 1) g nt param_vals toks pos w active cur_depth st = KayoProg.run (__kayo_body_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_obj_parse_guarded_nt_fuel
  rw [obj_parse_guarded_nt_raw_succ]
  cases KayoProg.run (__kayo_body_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem obj_parse_guarded_nt_dispatch (__k : Nat) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) = tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_guarded_nt (__kayo_fn_obj_parse_guarded_nt_fuel __k g nt param_vals toks pos w active cur_depth st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_parse_guarded_nt_raw_succ, obj_parse_guarded_nt_succ]

theorem obj_parse_guarded_nt_return_tag (__k : Nat) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) = .ok __out) :
    ∃ __v : ((List (KVal × UInt64)) × GuardMemo), __out = .ret_obj_parse_guarded_nt __v ∧ __kayo_fn_obj_parse_guarded_nt_fuel __k g nt param_vals toks pos w active cur_depth st = .ok __v := by
  rw [obj_parse_guarded_nt_dispatch] at __h
  cases __r : __kayo_fn_obj_parse_guarded_nt_fuel __k g nt param_vals toks pos w active cur_depth st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_parse_guarded_nt_request_eval {ε : Type} (__k : Nat) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    KayoProg.eval (__kayo_req_obj_parse_guarded_nt (ε := ε) g nt param_vals toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_obj_parse_guarded_nt_fuel __k g nt param_vals toks pos w active cur_depth st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_parse_guarded_nt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_parse_guarded_nt_dispatch]
  cases __kayo_fn_obj_parse_guarded_nt_fuel __k g nt param_vals toks pos w active cur_depth st <;> rfl

theorem obj_parse_guarded_nt_request_run (__k : Nat) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    KayoProg.run (__kayo_req_obj_parse_guarded_nt (ε := Empty) g nt param_vals toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_obj_parse_guarded_nt_fuel __k g nt param_vals toks pos w active cur_depth st := by
  unfold KayoProg.run
  rw [obj_parse_guarded_nt_request_eval]
  cases __kayo_fn_obj_parse_guarded_nt_fuel __k g nt param_vals toks pos w active cur_depth st <;> rfl


theorem obj_parse_guarded_seq_zero (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    __kayo_fn_obj_parse_guarded_seq_fuel 0 g cur_params syms binds sym_idx env toks pos w active cur_depth st = .timeout := rfl

theorem obj_parse_guarded_seq_raw_succ (__k : Nat) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_guarded_seq (KayoProg.run (__kayo_body_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_obj_parse_guarded_seq

theorem obj_parse_guarded_seq_succ (__k : Nat) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    __kayo_fn_obj_parse_guarded_seq_fuel (__k + 1) g cur_params syms binds sym_idx env toks pos w active cur_depth st = KayoProg.run (__kayo_body_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_obj_parse_guarded_seq_fuel
  rw [obj_parse_guarded_seq_raw_succ]
  cases KayoProg.run (__kayo_body_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem obj_parse_guarded_seq_dispatch (__k : Nat) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) = tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_guarded_seq (__kayo_fn_obj_parse_guarded_seq_fuel __k g cur_params syms binds sym_idx env toks pos w active cur_depth st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_parse_guarded_seq_raw_succ, obj_parse_guarded_seq_succ]

theorem obj_parse_guarded_seq_return_tag (__k : Nat) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) = .ok __out) :
    ∃ __v : ((List ((List KVal) × UInt64)) × GuardMemo), __out = .ret_obj_parse_guarded_seq __v ∧ __kayo_fn_obj_parse_guarded_seq_fuel __k g cur_params syms binds sym_idx env toks pos w active cur_depth st = .ok __v := by
  rw [obj_parse_guarded_seq_dispatch] at __h
  cases __r : __kayo_fn_obj_parse_guarded_seq_fuel __k g cur_params syms binds sym_idx env toks pos w active cur_depth st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_parse_guarded_seq_request_eval {ε : Type} (__k : Nat) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    KayoProg.eval (__kayo_req_obj_parse_guarded_seq (ε := ε) g cur_params syms binds sym_idx env toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_obj_parse_guarded_seq_fuel __k g cur_params syms binds sym_idx env toks pos w active cur_depth st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_parse_guarded_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_parse_guarded_seq_dispatch]
  cases __kayo_fn_obj_parse_guarded_seq_fuel __k g cur_params syms binds sym_idx env toks pos w active cur_depth st <;> rfl

theorem obj_parse_guarded_seq_request_run (__k : Nat) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    KayoProg.run (__kayo_req_obj_parse_guarded_seq (ε := Empty) g cur_params syms binds sym_idx env toks pos w active cur_depth st) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_obj_parse_guarded_seq_fuel __k g cur_params syms binds sym_idx env toks pos w active cur_depth st := by
  unfold KayoProg.run
  rw [obj_parse_guarded_seq_request_eval]
  cases __kayo_fn_obj_parse_guarded_seq_fuel __k g cur_params syms binds sym_idx env toks pos w active cur_depth st <;> rfl


theorem obj_parse_str_world_zero (g : ObjGrammar) (src : String) (w : EvalWorld) :
    __kayo_fn_obj_parse_str_world_fuel 0 g src w = .timeout := rfl

theorem obj_parse_str_world_raw_succ (__k : Nat) (g : ObjGrammar) (src : String) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_obj_parse_str_world g src w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_str_world (KayoProg.run (__kayo_body_obj_parse_str_world g src w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_parse_str_world g src w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_obj_parse_str_world

theorem obj_parse_str_world_succ (__k : Nat) (g : ObjGrammar) (src : String) (w : EvalWorld) :
    __kayo_fn_obj_parse_str_world_fuel (__k + 1) g src w = KayoProg.run (__kayo_body_obj_parse_str_world g src w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_obj_parse_str_world_fuel
  rw [obj_parse_str_world_raw_succ]
  cases KayoProg.run (__kayo_body_obj_parse_str_world g src w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem obj_parse_str_world_dispatch (__k : Nat) (g : ObjGrammar) (src : String) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_str_world g src w) = tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_str_world (__kayo_fn_obj_parse_str_world_fuel __k g src w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_parse_str_world_raw_succ, obj_parse_str_world_succ]

theorem obj_parse_str_world_return_tag (__k : Nat) (g : ObjGrammar) (src : String) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_str_world g src w) = .ok __out) :
    ∃ __v : (Except String (Option KVal)), __out = .ret_obj_parse_str_world __v ∧ __kayo_fn_obj_parse_str_world_fuel __k g src w = .ok __v := by
  rw [obj_parse_str_world_dispatch] at __h
  cases __r : __kayo_fn_obj_parse_str_world_fuel __k g src w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_parse_str_world_request_eval {ε : Type} (__k : Nat) (g : ObjGrammar) (src : String) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_obj_parse_str_world (ε := ε) g src w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_obj_parse_str_world_fuel __k g src w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_parse_str_world KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_parse_str_world_dispatch]
  cases __kayo_fn_obj_parse_str_world_fuel __k g src w <;> rfl

theorem obj_parse_str_world_request_run (__k : Nat) (g : ObjGrammar) (src : String) (w : EvalWorld) :
    KayoProg.run (__kayo_req_obj_parse_str_world (ε := Empty) g src w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_obj_parse_str_world_fuel __k g src w := by
  unfold KayoProg.run
  rw [obj_parse_str_world_request_eval]
  cases __kayo_fn_obj_parse_str_world_fuel __k g src w <;> rfl


theorem obj_parse_tokens_world_zero (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) :
    __kayo_fn_obj_parse_tokens_world_fuel 0 g toks w = .timeout := rfl

theorem obj_parse_tokens_world_raw_succ (__k : Nat) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_obj_parse_tokens_world g toks w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_tokens_world (KayoProg.run (__kayo_body_obj_parse_tokens_world g toks w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_parse_tokens_world g toks w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_obj_parse_tokens_world

theorem obj_parse_tokens_world_succ (__k : Nat) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) :
    __kayo_fn_obj_parse_tokens_world_fuel (__k + 1) g toks w = KayoProg.run (__kayo_body_obj_parse_tokens_world g toks w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_obj_parse_tokens_world_fuel
  rw [obj_parse_tokens_world_raw_succ]
  cases KayoProg.run (__kayo_body_obj_parse_tokens_world g toks w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem obj_parse_tokens_world_dispatch (__k : Nat) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_tokens_world g toks w) = tagOutcome kayo_apply_rule_writes_effOut.ret_obj_parse_tokens_world (__kayo_fn_obj_parse_tokens_world_fuel __k g toks w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_parse_tokens_world_raw_succ, obj_parse_tokens_world_succ]

theorem obj_parse_tokens_world_return_tag (__k : Nat) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_obj_parse_tokens_world g toks w) = .ok __out) :
    ∃ __v : (Except String (Option KVal)), __out = .ret_obj_parse_tokens_world __v ∧ __kayo_fn_obj_parse_tokens_world_fuel __k g toks w = .ok __v := by
  rw [obj_parse_tokens_world_dispatch] at __h
  cases __r : __kayo_fn_obj_parse_tokens_world_fuel __k g toks w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_parse_tokens_world_request_eval {ε : Type} (__k : Nat) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_obj_parse_tokens_world (ε := ε) g toks w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_obj_parse_tokens_world_fuel __k g toks w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_parse_tokens_world KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_parse_tokens_world_dispatch]
  cases __kayo_fn_obj_parse_tokens_world_fuel __k g toks w <;> rfl

theorem obj_parse_tokens_world_request_run (__k : Nat) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_obj_parse_tokens_world (ε := Empty) g toks w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_obj_parse_tokens_world_fuel __k g toks w := by
  unfold KayoProg.run
  rw [obj_parse_tokens_world_request_eval]
  cases __kayo_fn_obj_parse_tokens_world_fuel __k g toks w <;> rfl


theorem run_fn_body_zero (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    __kayo_fn_run_fn_body_fuel 0 sf w fenv = .timeout := rfl

theorem run_fn_body_raw_succ (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_run_fn_body sf w fenv) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_run_fn_body (KayoProg.run (__kayo_body_run_fn_body sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_run_fn_body sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_run_fn_body

theorem run_fn_body_succ (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    __kayo_fn_run_fn_body_fuel (__k + 1) sf w fenv = KayoProg.run (__kayo_body_run_fn_body sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_run_fn_body_fuel
  rw [run_fn_body_raw_succ]
  cases KayoProg.run (__kayo_body_run_fn_body sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem run_fn_body_dispatch (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_run_fn_body sf w fenv) = tagOutcome kayo_apply_rule_writes_effOut.ret_run_fn_body (__kayo_fn_run_fn_body_fuel __k sf w fenv) := by
  cases __k with
  | zero => rfl
  | succ k => rw [run_fn_body_raw_succ, run_fn_body_succ]

theorem run_fn_body_return_tag (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_run_fn_body sf w fenv) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_run_fn_body __v ∧ __kayo_fn_run_fn_body_fuel __k sf w fenv = .ok __v := by
  rw [run_fn_body_dispatch] at __h
  cases __r : __kayo_fn_run_fn_body_fuel __k sf w fenv <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem run_fn_body_request_eval {ε : Type} (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_run_fn_body (ε := ε) sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_run_fn_body_fuel __k sf w fenv with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_run_fn_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, run_fn_body_dispatch]
  cases __kayo_fn_run_fn_body_fuel __k sf w fenv <;> rfl

theorem run_fn_body_request_run (__k : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_run_fn_body (ε := Empty) sf w fenv) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_run_fn_body_fuel __k sf w fenv := by
  unfold KayoProg.run
  rw [run_fn_body_request_eval]
  cases __kayo_fn_run_fn_body_fuel __k sf w fenv <;> rfl


theorem try_auto_rules_zero (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    __kayo_fn_try_auto_rules_fuel 0 sm rls cur_step w = .timeout := rfl

theorem try_auto_rules_raw_succ (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_try_auto_rules sm rls cur_step w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_try_auto_rules (KayoProg.run (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_try_auto_rules

theorem try_auto_rules_succ (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    __kayo_fn_try_auto_rules_fuel (__k + 1) sm rls cur_step w = KayoProg.run (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_try_auto_rules_fuel
  rw [try_auto_rules_raw_succ]
  cases KayoProg.run (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem try_auto_rules_dispatch (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_try_auto_rules sm rls cur_step w) = tagOutcome kayo_apply_rule_writes_effOut.ret_try_auto_rules (__kayo_fn_try_auto_rules_fuel __k sm rls cur_step w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_auto_rules_raw_succ, try_auto_rules_succ]

theorem try_auto_rules_return_tag (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_try_auto_rules sm rls cur_step w) = .ok __out) :
    ∃ __v : RuleFireResult, __out = .ret_try_auto_rules __v ∧ __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w = .ok __v := by
  rw [try_auto_rules_dispatch] at __h
  cases __r : __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_auto_rules_request_eval {ε : Type} (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_try_auto_rules (ε := ε) sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_auto_rules KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_auto_rules_dispatch]
  cases __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w <;> rfl

theorem try_auto_rules_request_run (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    KayoProg.run (__kayo_req_try_auto_rules (ε := Empty) sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w := by
  unfold KayoProg.run
  rw [try_auto_rules_request_eval]
  cases __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w <;> rfl


theorem try_fire_rule_zero (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) :
    __kayo_fn_try_fire_rule_fuel 0 sm r args cur_step w = .timeout := rfl

theorem try_fire_rule_raw_succ (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_try_fire_rule sm r args cur_step w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_try_fire_rule (KayoProg.run (__kayo_body_try_fire_rule sm r args cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_fire_rule sm r args cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_try_fire_rule

theorem try_fire_rule_succ (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) :
    __kayo_fn_try_fire_rule_fuel (__k + 1) sm r args cur_step w = KayoProg.run (__kayo_body_try_fire_rule sm r args cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_try_fire_rule_fuel
  rw [try_fire_rule_raw_succ]
  cases KayoProg.run (__kayo_body_try_fire_rule sm r args cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem try_fire_rule_dispatch (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_try_fire_rule sm r args cur_step w) = tagOutcome kayo_apply_rule_writes_effOut.ret_try_fire_rule (__kayo_fn_try_fire_rule_fuel __k sm r args cur_step w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_fire_rule_raw_succ, try_fire_rule_succ]

theorem try_fire_rule_return_tag (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_try_fire_rule sm r args cur_step w) = .ok __out) :
    ∃ __v : RuleFireResult, __out = .ret_try_fire_rule __v ∧ __kayo_fn_try_fire_rule_fuel __k sm r args cur_step w = .ok __v := by
  rw [try_fire_rule_dispatch] at __h
  cases __r : __kayo_fn_try_fire_rule_fuel __k sm r args cur_step w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_fire_rule_request_eval {ε : Type} (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_try_fire_rule (ε := ε) sm r args cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_try_fire_rule_fuel __k sm r args cur_step w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_fire_rule KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_fire_rule_dispatch]
  cases __kayo_fn_try_fire_rule_fuel __k sm r args cur_step w <;> rfl

theorem try_fire_rule_request_run (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) :
    KayoProg.run (__kayo_req_try_fire_rule (ε := Empty) sm r args cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_try_fire_rule_fuel __k sm r args cur_step w := by
  unfold KayoProg.run
  rw [try_fire_rule_request_eval]
  cases __kayo_fn_try_fire_rule_fuel __k sm r args cur_step w <;> rfl


theorem try_fire_rule_eff_zero (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    __kayo_fn_try_fire_rule_eff_fuel 0 sm r args cur_step w effs = .timeout := rfl

theorem try_fire_rule_eff_raw_succ (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_try_fire_rule_eff sm r args cur_step w effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_try_fire_rule_eff (KayoProg.run (__kayo_body_try_fire_rule_eff sm r args cur_step w effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_fire_rule_eff sm r args cur_step w effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_try_fire_rule_eff

theorem try_fire_rule_eff_succ (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    __kayo_fn_try_fire_rule_eff_fuel (__k + 1) sm r args cur_step w effs = KayoProg.run (__kayo_body_try_fire_rule_eff sm r args cur_step w effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_try_fire_rule_eff_fuel
  rw [try_fire_rule_eff_raw_succ]
  cases KayoProg.run (__kayo_body_try_fire_rule_eff sm r args cur_step w effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem try_fire_rule_eff_dispatch (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_try_fire_rule_eff sm r args cur_step w effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_try_fire_rule_eff (__kayo_fn_try_fire_rule_eff_fuel __k sm r args cur_step w effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_fire_rule_eff_raw_succ, try_fire_rule_eff_succ]

theorem try_fire_rule_eff_return_tag (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_try_fire_rule_eff sm r args cur_step w effs) = .ok __out) :
    ∃ __v : (RuleFireResult × (KayoMap String KVal)), __out = .ret_try_fire_rule_eff __v ∧ __kayo_fn_try_fire_rule_eff_fuel __k sm r args cur_step w effs = .ok __v := by
  rw [try_fire_rule_eff_dispatch] at __h
  cases __r : __kayo_fn_try_fire_rule_eff_fuel __k sm r args cur_step w effs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_fire_rule_eff_request_eval {ε : Type} (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_try_fire_rule_eff (ε := ε) sm r args cur_step w effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_try_fire_rule_eff_fuel __k sm r args cur_step w effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_fire_rule_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_fire_rule_eff_dispatch]
  cases __kayo_fn_try_fire_rule_eff_fuel __k sm r args cur_step w effs <;> rfl

theorem try_fire_rule_eff_request_run (__k : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_try_fire_rule_eff (ε := Empty) sm r args cur_step w effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_try_fire_rule_eff_fuel __k sm r args cur_step w effs := by
  unfold KayoProg.run
  rw [try_fire_rule_eff_request_eval]
  cases __kayo_fn_try_fire_rule_eff_fuel __k sm r args cur_step w effs <;> rfl


theorem try_run_handle_arms_zero (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_try_run_handle_arms_fuel 0 sm arms cur_step w env = .timeout := rfl

theorem try_run_handle_arms_raw_succ (__k : Nat) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_try_run_handle_arms sm arms cur_step w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_try_run_handle_arms (KayoProg.run (__kayo_body_try_run_handle_arms sm arms cur_step w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_run_handle_arms sm arms cur_step w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_try_run_handle_arms

theorem try_run_handle_arms_succ (__k : Nat) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_try_run_handle_arms_fuel (__k + 1) sm arms cur_step w env = KayoProg.run (__kayo_body_try_run_handle_arms sm arms cur_step w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_try_run_handle_arms_fuel
  rw [try_run_handle_arms_raw_succ]
  cases KayoProg.run (__kayo_body_try_run_handle_arms sm arms cur_step w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem try_run_handle_arms_dispatch (__k : Nat) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_try_run_handle_arms sm arms cur_step w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_try_run_handle_arms (__kayo_fn_try_run_handle_arms_fuel __k sm arms cur_step w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_run_handle_arms_raw_succ, try_run_handle_arms_succ]

theorem try_run_handle_arms_return_tag (__k : Nat) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_try_run_handle_arms sm arms cur_step w env) = .ok __out) :
    ∃ __v : RuleFireResult, __out = .ret_try_run_handle_arms __v ∧ __kayo_fn_try_run_handle_arms_fuel __k sm arms cur_step w env = .ok __v := by
  rw [try_run_handle_arms_dispatch] at __h
  cases __r : __kayo_fn_try_run_handle_arms_fuel __k sm arms cur_step w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_run_handle_arms_request_eval {ε : Type} (__k : Nat) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_try_run_handle_arms (ε := ε) sm arms cur_step w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_try_run_handle_arms_fuel __k sm arms cur_step w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_run_handle_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_run_handle_arms_dispatch]
  cases __kayo_fn_try_run_handle_arms_fuel __k sm arms cur_step w env <;> rfl

theorem try_run_handle_arms_request_run (__k : Nat) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_try_run_handle_arms (ε := Empty) sm arms cur_step w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_try_run_handle_arms_fuel __k sm arms cur_step w env := by
  unfold KayoProg.run
  rw [try_run_handle_arms_request_eval]
  cases __kayo_fn_try_run_handle_arms_fuel __k sm arms cur_step w env <;> rfl


theorem try_temporal_pairs_zero (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_try_temporal_pairs_fuel 0 steps i j n s1n midn s2n wh w env = .timeout := rfl

theorem try_temporal_pairs_raw_succ (__k : Nat) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_try_temporal_pairs steps i j n s1n midn s2n wh w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_try_temporal_pairs (KayoProg.run (__kayo_body_try_temporal_pairs steps i j n s1n midn s2n wh w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_temporal_pairs steps i j n s1n midn s2n wh w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_try_temporal_pairs

theorem try_temporal_pairs_succ (__k : Nat) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_try_temporal_pairs_fuel (__k + 1) steps i j n s1n midn s2n wh w env = KayoProg.run (__kayo_body_try_temporal_pairs steps i j n s1n midn s2n wh w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_try_temporal_pairs_fuel
  rw [try_temporal_pairs_raw_succ]
  cases KayoProg.run (__kayo_body_try_temporal_pairs steps i j n s1n midn s2n wh w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem try_temporal_pairs_dispatch (__k : Nat) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_try_temporal_pairs steps i j n s1n midn s2n wh w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_try_temporal_pairs (__kayo_fn_try_temporal_pairs_fuel __k steps i j n s1n midn s2n wh w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_temporal_pairs_raw_succ, try_temporal_pairs_succ]

theorem try_temporal_pairs_return_tag (__k : Nat) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) (__out : kayo_apply_rule_writes_effOut)
    (__h : runFuel kayo_apply_rule_writes_eff_step __k (.call_try_temporal_pairs steps i j n s1n midn s2n wh w env) = .ok __out) :
    ∃ __v : (Except String (Option (KayoMap String KVal))), __out = .ret_try_temporal_pairs __v ∧ __kayo_fn_try_temporal_pairs_fuel __k steps i j n s1n midn s2n wh w env = .ok __v := by
  rw [try_temporal_pairs_dispatch] at __h
  cases __r : __kayo_fn_try_temporal_pairs_fuel __k steps i j n s1n midn s2n wh w env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_temporal_pairs_request_eval {ε : Type} (__k : Nat) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_try_temporal_pairs (ε := ε) steps i j n s1n midn s2n wh w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_try_temporal_pairs_fuel __k steps i j n s1n midn s2n wh w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_temporal_pairs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_temporal_pairs_dispatch]
  cases __kayo_fn_try_temporal_pairs_fuel __k steps i j n s1n midn s2n wh w env <;> rfl

theorem try_temporal_pairs_request_run (__k : Nat) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_try_temporal_pairs (ε := Empty) steps i j n s1n midn s2n wh w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_try_temporal_pairs_fuel __k steps i j n s1n midn s2n wh w env := by
  unfold KayoProg.run
  rw [try_temporal_pairs_request_eval]
  cases __kayo_fn_try_temporal_pairs_fuel __k steps i j n s1n midn s2n wh w env <;> rfl


end KayoSpec
