module
public import Spec.Hooks

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem left_out_zero (th : Theory) (p : KorePattern) (q : KorePattern) :
    __kayo_fn_left_out_fuel 0 th p q = .timeout := rfl

theorem left_out_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (q : KorePattern) :
    runFuel kayo_left_out_step (__k + 1) (.call_left_out th p q) =
      tagOutcome kayo_left_outOut.ret_left_out (KayoProg.run (__kayo_body_left_out th p q) (runFuel kayo_left_out_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_left_out th p q) (runFuel kayo_left_out_step __k) kayo_left_outOut.ret_left_out

theorem left_out_succ (__k : Nat) (th : Theory) (p : KorePattern) (q : KorePattern) :
    __kayo_fn_left_out_fuel (__k + 1) th p q = KayoProg.run (__kayo_body_left_out th p q) (runFuel kayo_left_out_step __k) := by
  unfold __kayo_fn_left_out_fuel
  rw [left_out_raw_succ]
  cases KayoProg.run (__kayo_body_left_out th p q) (runFuel kayo_left_out_step __k) <;> rfl

theorem left_out_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (q : KorePattern) :
    runFuel kayo_left_out_step __k (.call_left_out th p q) = tagOutcome kayo_left_outOut.ret_left_out (__kayo_fn_left_out_fuel __k th p q) := by
  cases __k with
  | zero => rfl
  | succ k => rw [left_out_raw_succ, left_out_succ]

theorem left_out_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (q : KorePattern) (__out : kayo_left_outOut)
    (__h : runFuel kayo_left_out_step __k (.call_left_out th p q) = .ok __out) :
    ∃ __v : Bool, __out = .ret_left_out __v ∧ __kayo_fn_left_out_fuel __k th p q = .ok __v := by
  rw [left_out_dispatch] at __h
  cases __r : __kayo_fn_left_out_fuel __k th p q <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem left_out_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (q : KorePattern) :
    KayoProg.eval (__kayo_req_left_out (ε := ε) th p q) (runFuel kayo_left_out_step __k) =
      match __kayo_fn_left_out_fuel __k th p q with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_left_out KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, left_out_dispatch]
  cases __kayo_fn_left_out_fuel __k th p q <;> rfl

theorem left_out_request_run (__k : Nat) (th : Theory) (p : KorePattern) (q : KorePattern) :
    KayoProg.run (__kayo_req_left_out (ε := Empty) th p q) (runFuel kayo_left_out_step __k) = __kayo_fn_left_out_fuel __k th p q := by
  unfold KayoProg.run
  rw [left_out_request_eval]
  cases __kayo_fn_left_out_fuel __k th p q <;> rfl


theorem float_args_zero (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    __kayo_fn_float_args_fuel 0 th xs ys sure = .timeout := rfl

theorem float_args_raw_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    runFuel kayo_float_args_step (__k + 1) (.call_float_args th xs ys sure) =
      tagOutcome kayo_float_argsOut.ret_float_args (KayoProg.run (__kayo_body_float_args th xs ys sure) (runFuel kayo_float_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_float_args th xs ys sure) (runFuel kayo_float_args_step __k) kayo_float_argsOut.ret_float_args

theorem float_args_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    __kayo_fn_float_args_fuel (__k + 1) th xs ys sure = KayoProg.run (__kayo_body_float_args th xs ys sure) (runFuel kayo_float_args_step __k) := by
  unfold __kayo_fn_float_args_fuel
  rw [float_args_raw_succ]
  cases KayoProg.run (__kayo_body_float_args th xs ys sure) (runFuel kayo_float_args_step __k) <;> rfl

theorem float_args_dispatch (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    runFuel kayo_float_args_step __k (.call_float_args th xs ys sure) = tagOutcome kayo_float_argsOut.ret_float_args (__kayo_fn_float_args_fuel __k th xs ys sure) := by
  cases __k with
  | zero => rfl
  | succ k => rw [float_args_raw_succ, float_args_succ]

theorem float_args_return_tag (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) (__out : kayo_float_argsOut)
    (__h : runFuel kayo_float_args_step __k (.call_float_args th xs ys sure) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_float_args __v ∧ __kayo_fn_float_args_fuel __k th xs ys sure = .ok __v := by
  rw [float_args_dispatch] at __h
  cases __r : __kayo_fn_float_args_fuel __k th xs ys sure <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem float_args_request_eval {ε : Type} (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    KayoProg.eval (__kayo_req_float_args (ε := ε) th xs ys sure) (runFuel kayo_float_args_step __k) =
      match __kayo_fn_float_args_fuel __k th xs ys sure with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_float_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, float_args_dispatch]
  cases __kayo_fn_float_args_fuel __k th xs ys sure <;> rfl

theorem float_args_request_run (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    KayoProg.run (__kayo_req_float_args (ε := Empty) th xs ys sure) (runFuel kayo_float_args_step __k) = __kayo_fn_float_args_fuel __k th xs ys sure := by
  unfold KayoProg.run
  rw [float_args_request_eval]
  cases __kayo_fn_float_args_fuel __k th xs ys sure <;> rfl


theorem floats_equal_zero (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_floats_equal_fuel 0 th a b = .timeout := rfl

theorem floats_equal_raw_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_float_args_step (__k + 1) (.call_floats_equal th a b) =
      tagOutcome kayo_float_argsOut.ret_floats_equal (KayoProg.run (__kayo_body_floats_equal th a b) (runFuel kayo_float_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_floats_equal th a b) (runFuel kayo_float_args_step __k) kayo_float_argsOut.ret_floats_equal

theorem floats_equal_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_floats_equal_fuel (__k + 1) th a b = KayoProg.run (__kayo_body_floats_equal th a b) (runFuel kayo_float_args_step __k) := by
  unfold __kayo_fn_floats_equal_fuel
  rw [floats_equal_raw_succ]
  cases KayoProg.run (__kayo_body_floats_equal th a b) (runFuel kayo_float_args_step __k) <;> rfl

theorem floats_equal_dispatch (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_float_args_step __k (.call_floats_equal th a b) = tagOutcome kayo_float_argsOut.ret_floats_equal (__kayo_fn_floats_equal_fuel __k th a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [floats_equal_raw_succ, floats_equal_succ]

theorem floats_equal_return_tag (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) (__out : kayo_float_argsOut)
    (__h : runFuel kayo_float_args_step __k (.call_floats_equal th a b) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_floats_equal __v ∧ __kayo_fn_floats_equal_fuel __k th a b = .ok __v := by
  rw [floats_equal_dispatch] at __h
  cases __r : __kayo_fn_floats_equal_fuel __k th a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem floats_equal_request_eval {ε : Type} (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_floats_equal (ε := ε) th a b) (runFuel kayo_float_args_step __k) =
      match __kayo_fn_floats_equal_fuel __k th a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_floats_equal KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, floats_equal_dispatch]
  cases __kayo_fn_floats_equal_fuel __k th a b <;> rfl

theorem floats_equal_request_run (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_floats_equal (ε := Empty) th a b) (runFuel kayo_float_args_step __k) = __kayo_fn_floats_equal_fuel __k th a b := by
  unfold KayoProg.run
  rw [floats_equal_request_eval]
  cases __kayo_fn_floats_equal_fuel __k th a b <;> rfl


end KayoSpec
