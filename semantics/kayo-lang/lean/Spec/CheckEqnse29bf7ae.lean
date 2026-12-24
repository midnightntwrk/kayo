module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_top_items_pipes_zero (items : (List KTopItem)) :
    __kayo_fn_desugar_top_items_pipes_fuel 0 items = .timeout := rfl

theorem desugar_top_items_pipes_raw_succ (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_desugar_top_items_pipes_step (__k + 1) (.call_desugar_top_items_pipes items) =
      tagOutcome kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes (KayoProg.run (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k) kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes

theorem desugar_top_items_pipes_succ (__k : Nat) (items : (List KTopItem)) :
    __kayo_fn_desugar_top_items_pipes_fuel (__k + 1) items = KayoProg.run (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_top_items_pipes_fuel
  rw [desugar_top_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_top_items_pipes items) (runFuel kayo_desugar_top_items_pipes_step __k) <;> rfl

theorem desugar_top_items_pipes_dispatch (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_desugar_top_items_pipes_step __k (.call_desugar_top_items_pipes items) = tagOutcome kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes (__kayo_fn_desugar_top_items_pipes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_top_items_pipes_raw_succ, desugar_top_items_pipes_succ]

theorem desugar_top_items_pipes_return_tag (__k : Nat) (items : (List KTopItem)) (__out : kayo_desugar_top_items_pipesOut)
    (__h : runFuel kayo_desugar_top_items_pipes_step __k (.call_desugar_top_items_pipes items) = .ok __out) :
    ∃ __v : (Except String (List KTopItem)), __out = .ret_desugar_top_items_pipes __v ∧ __kayo_fn_desugar_top_items_pipes_fuel __k items = .ok __v := by
  rw [desugar_top_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_top_items_pipes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_top_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) :
    KayoProg.eval (__kayo_req_desugar_top_items_pipes (ε := ε) items) (runFuel kayo_desugar_top_items_pipes_step __k) =
      match __kayo_fn_desugar_top_items_pipes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_top_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_top_items_pipes_dispatch]
  cases __kayo_fn_desugar_top_items_pipes_fuel __k items <;> rfl

theorem desugar_top_items_pipes_request_run (__k : Nat) (items : (List KTopItem)) :
    KayoProg.run (__kayo_req_desugar_top_items_pipes (ε := Empty) items) (runFuel kayo_desugar_top_items_pipes_step __k) = __kayo_fn_desugar_top_items_pipes_fuel __k items := by
  unfold KayoProg.run
  rw [desugar_top_items_pipes_request_eval]
  cases __kayo_fn_desugar_top_items_pipes_fuel __k items <;> rfl


theorem widen_shape_zero (sh : SubValShape) (env : CheckEnv) :
    __kayo_fn_widen_shape_fuel 0 sh env = .timeout := rfl

theorem widen_shape_raw_succ (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    runFuel kayo_widen_shape_step (__k + 1) (.call_widen_shape sh env) =
      tagOutcome kayo_widen_shapeOut.ret_widen_shape (KayoProg.run (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k) kayo_widen_shapeOut.ret_widen_shape

theorem widen_shape_succ (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    __kayo_fn_widen_shape_fuel (__k + 1) sh env = KayoProg.run (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k) := by
  unfold __kayo_fn_widen_shape_fuel
  rw [widen_shape_raw_succ]
  cases KayoProg.run (__kayo_body_widen_shape sh env) (runFuel kayo_widen_shape_step __k) <;> rfl

theorem widen_shape_dispatch (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    runFuel kayo_widen_shape_step __k (.call_widen_shape sh env) = tagOutcome kayo_widen_shapeOut.ret_widen_shape (__kayo_fn_widen_shape_fuel __k sh env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [widen_shape_raw_succ, widen_shape_succ]

theorem widen_shape_return_tag (__k : Nat) (sh : SubValShape) (env : CheckEnv) (__out : kayo_widen_shapeOut)
    (__h : runFuel kayo_widen_shape_step __k (.call_widen_shape sh env) = .ok __out) :
    ∃ __v : SubValShape, __out = .ret_widen_shape __v ∧ __kayo_fn_widen_shape_fuel __k sh env = .ok __v := by
  rw [widen_shape_dispatch] at __h
  cases __r : __kayo_fn_widen_shape_fuel __k sh env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem widen_shape_request_eval {ε : Type} (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_widen_shape (ε := ε) sh env) (runFuel kayo_widen_shape_step __k) =
      match __kayo_fn_widen_shape_fuel __k sh env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_widen_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, widen_shape_dispatch]
  cases __kayo_fn_widen_shape_fuel __k sh env <;> rfl

theorem widen_shape_request_run (__k : Nat) (sh : SubValShape) (env : CheckEnv) :
    KayoProg.run (__kayo_req_widen_shape (ε := Empty) sh env) (runFuel kayo_widen_shape_step __k) = __kayo_fn_widen_shape_fuel __k sh env := by
  unfold KayoProg.run
  rw [widen_shape_request_eval]
  cases __kayo_fn_widen_shape_fuel __k sh env <;> rfl


theorem v2_nat_at_zero (t : KType) (n : Int) :
    __kayo_fn_v2_nat_at_fuel 0 t n = .timeout := rfl

theorem v2_nat_at_raw_succ (__k : Nat) (t : KType) (n : Int) :
    runFuel kayo_v2_nat_at_step (__k + 1) (.call_v2_nat_at t n) =
      tagOutcome kayo_v2_nat_atOut.ret_v2_nat_at (KayoProg.run (__kayo_body_v2_nat_at t n) (runFuel kayo_v2_nat_at_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_at t n) (runFuel kayo_v2_nat_at_step __k) kayo_v2_nat_atOut.ret_v2_nat_at

theorem v2_nat_at_succ (__k : Nat) (t : KType) (n : Int) :
    __kayo_fn_v2_nat_at_fuel (__k + 1) t n = KayoProg.run (__kayo_body_v2_nat_at t n) (runFuel kayo_v2_nat_at_step __k) := by
  unfold __kayo_fn_v2_nat_at_fuel
  rw [v2_nat_at_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_at t n) (runFuel kayo_v2_nat_at_step __k) <;> rfl

theorem v2_nat_at_dispatch (__k : Nat) (t : KType) (n : Int) :
    runFuel kayo_v2_nat_at_step __k (.call_v2_nat_at t n) = tagOutcome kayo_v2_nat_atOut.ret_v2_nat_at (__kayo_fn_v2_nat_at_fuel __k t n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_at_raw_succ, v2_nat_at_succ]

theorem v2_nat_at_return_tag (__k : Nat) (t : KType) (n : Int) (__out : kayo_v2_nat_atOut)
    (__h : runFuel kayo_v2_nat_at_step __k (.call_v2_nat_at t n) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_nat_at __v ∧ __kayo_fn_v2_nat_at_fuel __k t n = .ok __v := by
  rw [v2_nat_at_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_at_fuel __k t n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_at_request_eval {ε : Type} (__k : Nat) (t : KType) (n : Int) :
    KayoProg.eval (__kayo_req_v2_nat_at (ε := ε) t n) (runFuel kayo_v2_nat_at_step __k) =
      match __kayo_fn_v2_nat_at_fuel __k t n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_at KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_at_dispatch]
  cases __kayo_fn_v2_nat_at_fuel __k t n <;> rfl

theorem v2_nat_at_request_run (__k : Nat) (t : KType) (n : Int) :
    KayoProg.run (__kayo_req_v2_nat_at (ε := Empty) t n) (runFuel kayo_v2_nat_at_step __k) = __kayo_fn_v2_nat_at_fuel __k t n := by
  unfold KayoProg.run
  rw [v2_nat_at_request_eval]
  cases __kayo_fn_v2_nat_at_fuel __k t n <;> rfl


end KayoSpec
