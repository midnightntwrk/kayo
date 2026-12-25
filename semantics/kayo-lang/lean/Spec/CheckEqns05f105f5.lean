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

theorem union_shape_zero (a : SubValShape) (b : SubValShape) (env : CheckEnv) :
    __kayo_fn_union_shape_fuel 0 a b env = .timeout := rfl

theorem union_shape_raw_succ (__k : Nat) (a : SubValShape) (b : SubValShape) (env : CheckEnv) :
    runFuel kayo_union_shape_step (__k + 1) (.call_union_shape a b env) =
      tagOutcome kayo_union_shapeOut.ret_union_shape (KayoProg.run (__kayo_body_union_shape a b env) (runFuel kayo_union_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_union_shape a b env) (runFuel kayo_union_shape_step __k) kayo_union_shapeOut.ret_union_shape

theorem union_shape_succ (__k : Nat) (a : SubValShape) (b : SubValShape) (env : CheckEnv) :
    __kayo_fn_union_shape_fuel (__k + 1) a b env = KayoProg.run (__kayo_body_union_shape a b env) (runFuel kayo_union_shape_step __k) := by
  unfold __kayo_fn_union_shape_fuel
  rw [union_shape_raw_succ]
  cases KayoProg.run (__kayo_body_union_shape a b env) (runFuel kayo_union_shape_step __k) <;> rfl

theorem union_shape_dispatch (__k : Nat) (a : SubValShape) (b : SubValShape) (env : CheckEnv) :
    runFuel kayo_union_shape_step __k (.call_union_shape a b env) = tagOutcome kayo_union_shapeOut.ret_union_shape (__kayo_fn_union_shape_fuel __k a b env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [union_shape_raw_succ, union_shape_succ]

theorem union_shape_return_tag (__k : Nat) (a : SubValShape) (b : SubValShape) (env : CheckEnv) (__out : kayo_union_shapeOut)
    (__h : runFuel kayo_union_shape_step __k (.call_union_shape a b env) = .ok __out) :
    ∃ __v : SubValShape, __out = .ret_union_shape __v ∧ __kayo_fn_union_shape_fuel __k a b env = .ok __v := by
  rw [union_shape_dispatch] at __h
  cases __r : __kayo_fn_union_shape_fuel __k a b env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem union_shape_request_eval {ε : Type} (__k : Nat) (a : SubValShape) (b : SubValShape) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_union_shape (ε := ε) a b env) (runFuel kayo_union_shape_step __k) =
      match __kayo_fn_union_shape_fuel __k a b env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_union_shape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, union_shape_dispatch]
  cases __kayo_fn_union_shape_fuel __k a b env <;> rfl

theorem union_shape_request_run (__k : Nat) (a : SubValShape) (b : SubValShape) (env : CheckEnv) :
    KayoProg.run (__kayo_req_union_shape (ε := Empty) a b env) (runFuel kayo_union_shape_step __k) = __kayo_fn_union_shape_fuel __k a b env := by
  unfold KayoProg.run
  rw [union_shape_request_eval]
  cases __kayo_fn_union_shape_fuel __k a b env <;> rfl


theorem union_shapes_zero (xs : (List SubValShape)) (ys : (List SubValShape)) (env : CheckEnv) :
    __kayo_fn_union_shapes_fuel 0 xs ys env = .timeout := rfl

theorem union_shapes_raw_succ (__k : Nat) (xs : (List SubValShape)) (ys : (List SubValShape)) (env : CheckEnv) :
    runFuel kayo_union_shape_step (__k + 1) (.call_union_shapes xs ys env) =
      tagOutcome kayo_union_shapeOut.ret_union_shapes (KayoProg.run (__kayo_body_union_shapes xs ys env) (runFuel kayo_union_shape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_union_shapes xs ys env) (runFuel kayo_union_shape_step __k) kayo_union_shapeOut.ret_union_shapes

theorem union_shapes_succ (__k : Nat) (xs : (List SubValShape)) (ys : (List SubValShape)) (env : CheckEnv) :
    __kayo_fn_union_shapes_fuel (__k + 1) xs ys env = KayoProg.run (__kayo_body_union_shapes xs ys env) (runFuel kayo_union_shape_step __k) := by
  unfold __kayo_fn_union_shapes_fuel
  rw [union_shapes_raw_succ]
  cases KayoProg.run (__kayo_body_union_shapes xs ys env) (runFuel kayo_union_shape_step __k) <;> rfl

theorem union_shapes_dispatch (__k : Nat) (xs : (List SubValShape)) (ys : (List SubValShape)) (env : CheckEnv) :
    runFuel kayo_union_shape_step __k (.call_union_shapes xs ys env) = tagOutcome kayo_union_shapeOut.ret_union_shapes (__kayo_fn_union_shapes_fuel __k xs ys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [union_shapes_raw_succ, union_shapes_succ]

theorem union_shapes_return_tag (__k : Nat) (xs : (List SubValShape)) (ys : (List SubValShape)) (env : CheckEnv) (__out : kayo_union_shapeOut)
    (__h : runFuel kayo_union_shape_step __k (.call_union_shapes xs ys env) = .ok __out) :
    ∃ __v : (List SubValShape), __out = .ret_union_shapes __v ∧ __kayo_fn_union_shapes_fuel __k xs ys env = .ok __v := by
  rw [union_shapes_dispatch] at __h
  cases __r : __kayo_fn_union_shapes_fuel __k xs ys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem union_shapes_request_eval {ε : Type} (__k : Nat) (xs : (List SubValShape)) (ys : (List SubValShape)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_union_shapes (ε := ε) xs ys env) (runFuel kayo_union_shape_step __k) =
      match __kayo_fn_union_shapes_fuel __k xs ys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_union_shapes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, union_shapes_dispatch]
  cases __kayo_fn_union_shapes_fuel __k xs ys env <;> rfl

theorem union_shapes_request_run (__k : Nat) (xs : (List SubValShape)) (ys : (List SubValShape)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_union_shapes (ε := Empty) xs ys env) (runFuel kayo_union_shape_step __k) = __kayo_fn_union_shapes_fuel __k xs ys env := by
  unfold KayoProg.run
  rw [union_shapes_request_eval]
  cases __kayo_fn_union_shapes_fuel __k xs ys env <;> rfl


theorem try_ok_opt_block_zero (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel 0 b t = .timeout := rfl

theorem try_ok_opt_block_raw_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step (__k + 1) (.call_try_ok_opt_block b t) =
      tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) kayo_try_ok_opt_blockOut.ret_try_ok_opt_block

theorem try_ok_opt_block_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel (__k + 1) b t = KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) := by
  unfold __kayo_fn_try_ok_opt_block_fuel
  rw [try_ok_opt_block_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) <;> rfl

theorem try_ok_opt_block_dispatch (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (__kayo_fn_try_ok_opt_block_fuel __k b t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_opt_block_raw_succ, try_ok_opt_block_succ]

theorem try_ok_opt_block_return_tag (__k : Nat) (b : (Option KBlock)) (t : Bool) (__out : kayo_try_ok_opt_blockOut)
    (__h : runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_opt_block __v ∧ __kayo_fn_try_ok_opt_block_fuel __k b t = .ok __v := by
  rw [try_ok_opt_block_dispatch] at __h
  cases __r : __kayo_fn_try_ok_opt_block_fuel __k b t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_opt_block_request_eval {ε : Type} (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_opt_block (ε := ε) b t) (runFuel kayo_try_ok_opt_block_step __k) =
      match __kayo_fn_try_ok_opt_block_fuel __k b t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_opt_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_opt_block_dispatch]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl

theorem try_ok_opt_block_request_run (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_opt_block (ε := Empty) b t) (runFuel kayo_try_ok_opt_block_step __k) = __kayo_fn_try_ok_opt_block_fuel __k b t := by
  unfold KayoProg.run
  rw [try_ok_opt_block_request_eval]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl


end KayoSpec
