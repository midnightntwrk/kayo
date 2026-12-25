module
public import Spec.Hooks

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem choice_arg_zero (th : Theory) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_choice_arg_fuel 0 th x y = .timeout := rfl

theorem choice_arg_raw_succ (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_choice_arg_step (__k + 1) (.call_choice_arg th x y) =
      tagOutcome kayo_choice_argOut.ret_choice_arg (KayoProg.run (__kayo_body_choice_arg th x y) (runFuel kayo_choice_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_choice_arg th x y) (runFuel kayo_choice_arg_step __k) kayo_choice_argOut.ret_choice_arg

theorem choice_arg_succ (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_choice_arg_fuel (__k + 1) th x y = KayoProg.run (__kayo_body_choice_arg th x y) (runFuel kayo_choice_arg_step __k) := by
  unfold __kayo_fn_choice_arg_fuel
  rw [choice_arg_raw_succ]
  cases KayoProg.run (__kayo_body_choice_arg th x y) (runFuel kayo_choice_arg_step __k) <;> rfl

theorem choice_arg_dispatch (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_choice_arg_step __k (.call_choice_arg th x y) = tagOutcome kayo_choice_argOut.ret_choice_arg (__kayo_fn_choice_arg_fuel __k th x y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [choice_arg_raw_succ, choice_arg_succ]

theorem choice_arg_return_tag (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) (__out : kayo_choice_argOut)
    (__h : runFuel kayo_choice_arg_step __k (.call_choice_arg th x y) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_choice_arg __v ∧ __kayo_fn_choice_arg_fuel __k th x y = .ok __v := by
  rw [choice_arg_dispatch] at __h
  cases __r : __kayo_fn_choice_arg_fuel __k th x y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem choice_arg_request_eval {ε : Type} (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    KayoProg.eval (__kayo_req_choice_arg (ε := ε) th x y) (runFuel kayo_choice_arg_step __k) =
      match __kayo_fn_choice_arg_fuel __k th x y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_choice_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, choice_arg_dispatch]
  cases __kayo_fn_choice_arg_fuel __k th x y <;> rfl

theorem choice_arg_request_run (__k : Nat) (th : Theory) (x : KorePattern) (y : KorePattern) :
    KayoProg.run (__kayo_req_choice_arg (ε := Empty) th x y) (runFuel kayo_choice_arg_step __k) = __kayo_fn_choice_arg_fuel __k th x y := by
  unfold KayoProg.run
  rw [choice_arg_request_eval]
  cases __kayo_fn_choice_arg_fuel __k th x y <;> rfl


theorem choice_args_zero (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    __kayo_fn_choice_args_fuel 0 th xs ys sure = .timeout := rfl

theorem choice_args_raw_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    runFuel kayo_choice_arg_step (__k + 1) (.call_choice_args th xs ys sure) =
      tagOutcome kayo_choice_argOut.ret_choice_args (KayoProg.run (__kayo_body_choice_args th xs ys sure) (runFuel kayo_choice_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_choice_args th xs ys sure) (runFuel kayo_choice_arg_step __k) kayo_choice_argOut.ret_choice_args

theorem choice_args_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    __kayo_fn_choice_args_fuel (__k + 1) th xs ys sure = KayoProg.run (__kayo_body_choice_args th xs ys sure) (runFuel kayo_choice_arg_step __k) := by
  unfold __kayo_fn_choice_args_fuel
  rw [choice_args_raw_succ]
  cases KayoProg.run (__kayo_body_choice_args th xs ys sure) (runFuel kayo_choice_arg_step __k) <;> rfl

theorem choice_args_dispatch (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    runFuel kayo_choice_arg_step __k (.call_choice_args th xs ys sure) = tagOutcome kayo_choice_argOut.ret_choice_args (__kayo_fn_choice_args_fuel __k th xs ys sure) := by
  cases __k with
  | zero => rfl
  | succ k => rw [choice_args_raw_succ, choice_args_succ]

theorem choice_args_return_tag (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) (__out : kayo_choice_argOut)
    (__h : runFuel kayo_choice_arg_step __k (.call_choice_args th xs ys sure) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_choice_args __v ∧ __kayo_fn_choice_args_fuel __k th xs ys sure = .ok __v := by
  rw [choice_args_dispatch] at __h
  cases __r : __kayo_fn_choice_args_fuel __k th xs ys sure <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem choice_args_request_eval {ε : Type} (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    KayoProg.eval (__kayo_req_choice_args (ε := ε) th xs ys sure) (runFuel kayo_choice_arg_step __k) =
      match __kayo_fn_choice_args_fuel __k th xs ys sure with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_choice_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, choice_args_dispatch]
  cases __kayo_fn_choice_args_fuel __k th xs ys sure <;> rfl

theorem choice_args_request_run (__k : Nat) (th : Theory) (xs : (List KorePattern)) (ys : (List KorePattern)) (sure : Bool) :
    KayoProg.run (__kayo_req_choice_args (ε := Empty) th xs ys sure) (runFuel kayo_choice_arg_step __k) = __kayo_fn_choice_args_fuel __k th xs ys sure := by
  unfold KayoProg.run
  rw [choice_args_request_eval]
  cases __kayo_fn_choice_args_fuel __k th xs ys sure <;> rfl


theorem choices_equal_zero (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_choices_equal_fuel 0 th a b = .timeout := rfl

theorem choices_equal_raw_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_choice_arg_step (__k + 1) (.call_choices_equal th a b) =
      tagOutcome kayo_choice_argOut.ret_choices_equal (KayoProg.run (__kayo_body_choices_equal th a b) (runFuel kayo_choice_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_choices_equal th a b) (runFuel kayo_choice_arg_step __k) kayo_choice_argOut.ret_choices_equal

theorem choices_equal_succ (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_choices_equal_fuel (__k + 1) th a b = KayoProg.run (__kayo_body_choices_equal th a b) (runFuel kayo_choice_arg_step __k) := by
  unfold __kayo_fn_choices_equal_fuel
  rw [choices_equal_raw_succ]
  cases KayoProg.run (__kayo_body_choices_equal th a b) (runFuel kayo_choice_arg_step __k) <;> rfl

theorem choices_equal_dispatch (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_choice_arg_step __k (.call_choices_equal th a b) = tagOutcome kayo_choice_argOut.ret_choices_equal (__kayo_fn_choices_equal_fuel __k th a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [choices_equal_raw_succ, choices_equal_succ]

theorem choices_equal_return_tag (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) (__out : kayo_choice_argOut)
    (__h : runFuel kayo_choice_arg_step __k (.call_choices_equal th a b) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_choices_equal __v ∧ __kayo_fn_choices_equal_fuel __k th a b = .ok __v := by
  rw [choices_equal_dispatch] at __h
  cases __r : __kayo_fn_choices_equal_fuel __k th a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem choices_equal_request_eval {ε : Type} (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_choices_equal (ε := ε) th a b) (runFuel kayo_choice_arg_step __k) =
      match __kayo_fn_choices_equal_fuel __k th a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_choices_equal KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, choices_equal_dispatch]
  cases __kayo_fn_choices_equal_fuel __k th a b <;> rfl

theorem choices_equal_request_run (__k : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_choices_equal (ε := Empty) th a b) (runFuel kayo_choice_arg_step __k) = __kayo_fn_choices_equal_fuel __k th a b := by
  unfold KayoProg.run
  rw [choices_equal_request_eval]
  cases __kayo_fn_choices_equal_fuel __k th a b <;> rfl


theorem byte_count_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_byte_count_fuel 0 th p = .timeout := rfl

theorem byte_count_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_byte_count_step (__k + 1) (.call_byte_count th p) =
      tagOutcome kayo_byte_countOut.ret_byte_count (KayoProg.run (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k) kayo_byte_countOut.ret_byte_count

theorem byte_count_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_byte_count_fuel (__k + 1) th p = KayoProg.run (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k) := by
  unfold __kayo_fn_byte_count_fuel
  rw [byte_count_raw_succ]
  cases KayoProg.run (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k) <;> rfl

theorem byte_count_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_byte_count_step __k (.call_byte_count th p) = tagOutcome kayo_byte_countOut.ret_byte_count (__kayo_fn_byte_count_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [byte_count_raw_succ, byte_count_succ]

theorem byte_count_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_byte_countOut)
    (__h : runFuel kayo_byte_count_step __k (.call_byte_count th p) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_byte_count __v ∧ __kayo_fn_byte_count_fuel __k th p = .ok __v := by
  rw [byte_count_dispatch] at __h
  cases __r : __kayo_fn_byte_count_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem byte_count_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_byte_count (ε := ε) th p) (runFuel kayo_byte_count_step __k) =
      match __kayo_fn_byte_count_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_byte_count KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, byte_count_dispatch]
  cases __kayo_fn_byte_count_fuel __k th p <;> rfl

theorem byte_count_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_byte_count (ε := Empty) th p) (runFuel kayo_byte_count_step __k) = __kayo_fn_byte_count_fuel __k th p := by
  unfold KayoProg.run
  rw [byte_count_request_eval]
  cases __kayo_fn_byte_count_fuel __k th p <;> rfl


end KayoSpec
