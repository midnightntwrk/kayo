module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem val_lists_eq_zero (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_val_lists_eq_fuel 0 xs ys = .timeout := rfl

theorem val_lists_eq_raw_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_val_lists_eq_step (__k + 1) (.call_val_lists_eq xs ys) =
      tagOutcome kayo_val_lists_eqOut.ret_val_lists_eq (KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k) kayo_val_lists_eqOut.ret_val_lists_eq

theorem val_lists_eq_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_val_lists_eq_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k) := by
  unfold __kayo_fn_val_lists_eq_fuel
  rw [val_lists_eq_raw_succ]
  cases KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_val_lists_eq_step __k) <;> rfl

theorem val_lists_eq_dispatch (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_val_lists_eq_step __k (.call_val_lists_eq xs ys) = tagOutcome kayo_val_lists_eqOut.ret_val_lists_eq (__kayo_fn_val_lists_eq_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [val_lists_eq_raw_succ, val_lists_eq_succ]

theorem val_lists_eq_return_tag (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) (__out : kayo_val_lists_eqOut)
    (__h : runFuel kayo_val_lists_eq_step __k (.call_val_lists_eq xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_val_lists_eq __v ∧ __kayo_fn_val_lists_eq_fuel __k xs ys = .ok __v := by
  rw [val_lists_eq_dispatch] at __h
  cases __r : __kayo_fn_val_lists_eq_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem val_lists_eq_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.eval (__kayo_req_val_lists_eq (ε := ε) xs ys) (runFuel kayo_val_lists_eq_step __k) =
      match __kayo_fn_val_lists_eq_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_val_lists_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, val_lists_eq_dispatch]
  cases __kayo_fn_val_lists_eq_fuel __k xs ys <;> rfl

theorem val_lists_eq_request_run (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.run (__kayo_req_val_lists_eq (ε := Empty) xs ys) (runFuel kayo_val_lists_eq_step __k) = __kayo_fn_val_lists_eq_fuel __k xs ys := by
  unfold KayoProg.run
  rw [val_lists_eq_request_eval]
  cases __kayo_fn_val_lists_eq_fuel __k xs ys <;> rfl


theorem val_field_maps_eq_zero (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    __kayo_fn_val_field_maps_eq_fuel 0 es other = .timeout := rfl

theorem val_field_maps_eq_raw_succ (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    runFuel kayo_val_lists_eq_step (__k + 1) (.call_val_field_maps_eq es other) =
      tagOutcome kayo_val_lists_eqOut.ret_val_field_maps_eq (KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k) kayo_val_lists_eqOut.ret_val_field_maps_eq

theorem val_field_maps_eq_succ (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    __kayo_fn_val_field_maps_eq_fuel (__k + 1) es other = KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k) := by
  unfold __kayo_fn_val_field_maps_eq_fuel
  rw [val_field_maps_eq_raw_succ]
  cases KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_val_lists_eq_step __k) <;> rfl

theorem val_field_maps_eq_dispatch (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    runFuel kayo_val_lists_eq_step __k (.call_val_field_maps_eq es other) = tagOutcome kayo_val_lists_eqOut.ret_val_field_maps_eq (__kayo_fn_val_field_maps_eq_fuel __k es other) := by
  cases __k with
  | zero => rfl
  | succ k => rw [val_field_maps_eq_raw_succ, val_field_maps_eq_succ]

theorem val_field_maps_eq_return_tag (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) (__out : kayo_val_lists_eqOut)
    (__h : runFuel kayo_val_lists_eq_step __k (.call_val_field_maps_eq es other) = .ok __out) :
    ∃ __v : Bool, __out = .ret_val_field_maps_eq __v ∧ __kayo_fn_val_field_maps_eq_fuel __k es other = .ok __v := by
  rw [val_field_maps_eq_dispatch] at __h
  cases __r : __kayo_fn_val_field_maps_eq_fuel __k es other <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem val_field_maps_eq_request_eval {ε : Type} (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_val_field_maps_eq (ε := ε) es other) (runFuel kayo_val_lists_eq_step __k) =
      match __kayo_fn_val_field_maps_eq_fuel __k es other with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_val_field_maps_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, val_field_maps_eq_dispatch]
  cases __kayo_fn_val_field_maps_eq_fuel __k es other <;> rfl

theorem val_field_maps_eq_request_run (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_val_field_maps_eq (ε := Empty) es other) (runFuel kayo_val_lists_eq_step __k) = __kayo_fn_val_field_maps_eq_fuel __k es other := by
  unfold KayoProg.run
  rw [val_field_maps_eq_request_eval]
  cases __kayo_fn_val_field_maps_eq_fuel __k es other <;> rfl


theorem vals_eq_zero (a : KVal) (b : KVal) :
    __kayo_fn_vals_eq_fuel 0 a b = .timeout := rfl

theorem vals_eq_raw_succ (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_val_lists_eq_step (__k + 1) (.call_vals_eq a b) =
      tagOutcome kayo_val_lists_eqOut.ret_vals_eq (KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k) kayo_val_lists_eqOut.ret_vals_eq

theorem vals_eq_succ (__k : Nat) (a : KVal) (b : KVal) :
    __kayo_fn_vals_eq_fuel (__k + 1) a b = KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k) := by
  unfold __kayo_fn_vals_eq_fuel
  rw [vals_eq_raw_succ]
  cases KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_val_lists_eq_step __k) <;> rfl

theorem vals_eq_dispatch (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_val_lists_eq_step __k (.call_vals_eq a b) = tagOutcome kayo_val_lists_eqOut.ret_vals_eq (__kayo_fn_vals_eq_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [vals_eq_raw_succ, vals_eq_succ]

theorem vals_eq_return_tag (__k : Nat) (a : KVal) (b : KVal) (__out : kayo_val_lists_eqOut)
    (__h : runFuel kayo_val_lists_eq_step __k (.call_vals_eq a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_vals_eq __v ∧ __kayo_fn_vals_eq_fuel __k a b = .ok __v := by
  rw [vals_eq_dispatch] at __h
  cases __r : __kayo_fn_vals_eq_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem vals_eq_request_eval {ε : Type} (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.eval (__kayo_req_vals_eq (ε := ε) a b) (runFuel kayo_val_lists_eq_step __k) =
      match __kayo_fn_vals_eq_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_vals_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, vals_eq_dispatch]
  cases __kayo_fn_vals_eq_fuel __k a b <;> rfl

theorem vals_eq_request_run (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.run (__kayo_req_vals_eq (ε := Empty) a b) (runFuel kayo_val_lists_eq_step __k) = __kayo_fn_vals_eq_fuel __k a b := by
  unfold KayoProg.run
  rw [vals_eq_request_eval]
  cases __kayo_fn_vals_eq_fuel __k a b <;> rfl


theorem obj_lex_loop_zero (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel 0 s idx len lits line_comments block_comments acc fuel = .timeout := rfl

theorem obj_lex_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step (__k + 1) (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) =
      tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) kayo_obj_lex_loopOut.ret_obj_lex_loop

theorem obj_lex_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel (__k + 1) s idx len lits line_comments block_comments acc fuel = KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) := by
  unfold __kayo_fn_obj_lex_loop_fuel
  rw [obj_lex_loop_raw_succ]
  cases KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) <;> rfl

theorem obj_lex_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) = tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (__kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_lex_loop_raw_succ, obj_lex_loop_succ]

theorem obj_lex_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) (__out : kayo_obj_lex_loopOut)
    (__h : runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) = .ok __out) :
    ∃ __v : (Option (List String)), __out = .ret_obj_lex_loop __v ∧ __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel = .ok __v := by
  rw [obj_lex_loop_dispatch] at __h
  cases __r : __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_lex_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_obj_lex_loop (ε := ε) s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) =
      match __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_lex_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_lex_loop_dispatch]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rfl

theorem obj_lex_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_obj_lex_loop (ε := Empty) s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) = __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel := by
  unfold KayoProg.run
  rw [obj_lex_loop_request_eval]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rfl


end KayoSpec
