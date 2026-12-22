module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_ok_field_inits_zero (fs : (List KFieldInit)) (t : Bool) :
    __kayo_fn_try_ok_field_inits_fuel 0 fs t = .timeout := rfl

theorem try_ok_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    runFuel kayo_try_ok_field_inits_step (__k + 1) (.call_try_ok_field_inits fs t) =
      tagOutcome kayo_try_ok_field_initsOut.ret_try_ok_field_inits (KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) kayo_try_ok_field_initsOut.ret_try_ok_field_inits

theorem try_ok_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    __kayo_fn_try_ok_field_inits_fuel (__k + 1) fs t = KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) := by
  unfold __kayo_fn_try_ok_field_inits_fuel
  rw [try_ok_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) <;> rfl

theorem try_ok_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    runFuel kayo_try_ok_field_inits_step __k (.call_try_ok_field_inits fs t) = tagOutcome kayo_try_ok_field_initsOut.ret_try_ok_field_inits (__kayo_fn_try_ok_field_inits_fuel __k fs t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_field_inits_raw_succ, try_ok_field_inits_succ]

theorem try_ok_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (t : Bool) (__out : kayo_try_ok_field_initsOut)
    (__h : runFuel kayo_try_ok_field_inits_step __k (.call_try_ok_field_inits fs t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_field_inits __v ∧ __kayo_fn_try_ok_field_inits_fuel __k fs t = .ok __v := by
  rw [try_ok_field_inits_dispatch] at __h
  cases __r : __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_field_inits (ε := ε) fs t) (runFuel kayo_try_ok_field_inits_step __k) =
      match __kayo_fn_try_ok_field_inits_fuel __k fs t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_field_inits_dispatch]
  cases __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rfl

theorem try_ok_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_field_inits (ε := Empty) fs t) (runFuel kayo_try_ok_field_inits_step __k) = __kayo_fn_try_ok_field_inits_fuel __k fs t := by
  unfold KayoProg.run
  rw [try_ok_field_inits_request_eval]
  cases __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rfl


theorem try_ok_state_expr_zero (se : KStateExpr) :
    __kayo_fn_try_ok_state_expr_fuel 0 se = .timeout := rfl

theorem try_ok_state_expr_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_try_ok_state_expr_step (__k + 1) (.call_try_ok_state_expr se) =
      tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_expr (KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k) kayo_try_ok_state_exprOut.ret_try_ok_state_expr

theorem try_ok_state_expr_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_try_ok_state_expr_fuel (__k + 1) se = KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k) := by
  unfold __kayo_fn_try_ok_state_expr_fuel
  rw [try_ok_state_expr_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_state_expr se) (runFuel kayo_try_ok_state_expr_step __k) <;> rfl

theorem try_ok_state_expr_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_expr se) = tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_expr (__kayo_fn_try_ok_state_expr_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_state_expr_raw_succ, try_ok_state_expr_succ]

theorem try_ok_state_expr_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_try_ok_state_exprOut)
    (__h : runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_expr se) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_state_expr __v ∧ __kayo_fn_try_ok_state_expr_fuel __k se = .ok __v := by
  rw [try_ok_state_expr_dispatch] at __h
  cases __r : __kayo_fn_try_ok_state_expr_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_state_expr_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_try_ok_state_expr (ε := ε) se) (runFuel kayo_try_ok_state_expr_step __k) =
      match __kayo_fn_try_ok_state_expr_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_state_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_state_expr_dispatch]
  cases __kayo_fn_try_ok_state_expr_fuel __k se <;> rfl

theorem try_ok_state_expr_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_try_ok_state_expr (ε := Empty) se) (runFuel kayo_try_ok_state_expr_step __k) = __kayo_fn_try_ok_state_expr_fuel __k se := by
  unfold KayoProg.run
  rw [try_ok_state_expr_request_eval]
  cases __kayo_fn_try_ok_state_expr_fuel __k se <;> rfl


theorem try_ok_state_arms_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_try_ok_state_arms_fuel 0 arms = .timeout := rfl

theorem try_ok_state_arms_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_try_ok_state_expr_step (__k + 1) (.call_try_ok_state_arms arms) =
      tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_arms (KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k) kayo_try_ok_state_exprOut.ret_try_ok_state_arms

theorem try_ok_state_arms_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_try_ok_state_arms_fuel (__k + 1) arms = KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k) := by
  unfold __kayo_fn_try_ok_state_arms_fuel
  rw [try_ok_state_arms_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_state_arms arms) (runFuel kayo_try_ok_state_expr_step __k) <;> rfl

theorem try_ok_state_arms_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_arms arms) = tagOutcome kayo_try_ok_state_exprOut.ret_try_ok_state_arms (__kayo_fn_try_ok_state_arms_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_state_arms_raw_succ, try_ok_state_arms_succ]

theorem try_ok_state_arms_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_try_ok_state_exprOut)
    (__h : runFuel kayo_try_ok_state_expr_step __k (.call_try_ok_state_arms arms) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_state_arms __v ∧ __kayo_fn_try_ok_state_arms_fuel __k arms = .ok __v := by
  rw [try_ok_state_arms_dispatch] at __h
  cases __r : __kayo_fn_try_ok_state_arms_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_state_arms_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_try_ok_state_arms (ε := ε) arms) (runFuel kayo_try_ok_state_expr_step __k) =
      match __kayo_fn_try_ok_state_arms_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_state_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_state_arms_dispatch]
  cases __kayo_fn_try_ok_state_arms_fuel __k arms <;> rfl

theorem try_ok_state_arms_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_try_ok_state_arms (ε := Empty) arms) (runFuel kayo_try_ok_state_expr_step __k) = __kayo_fn_try_ok_state_arms_fuel __k arms := by
  unfold KayoProg.run
  rw [try_ok_state_arms_request_eval]
  cases __kayo_fn_try_ok_state_arms_fuel __k arms <;> rfl


theorem try_ok_tape_diffs_zero (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel 0 ds = .timeout := rfl

theorem try_ok_tape_diffs_raw_succ (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step (__k + 1) (.call_try_ok_tape_diffs ds) =
      tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs

theorem try_ok_tape_diffs_succ (__k : Nat) (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel (__k + 1) ds = KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) := by
  unfold __kayo_fn_try_ok_tape_diffs_fuel
  rw [try_ok_tape_diffs_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) <;> rfl

theorem try_ok_tape_diffs_dispatch (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (__kayo_fn_try_ok_tape_diffs_fuel __k ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tape_diffs_raw_succ, try_ok_tape_diffs_succ]

theorem try_ok_tape_diffs_return_tag (__k : Nat) (ds : (List KTapeDiff)) (__out : kayo_try_ok_tape_diffsOut)
    (__h : runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tape_diffs __v ∧ __kayo_fn_try_ok_tape_diffs_fuel __k ds = .ok __v := by
  rw [try_ok_tape_diffs_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tape_diffs_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.eval (__kayo_req_try_ok_tape_diffs (ε := ε) ds) (runFuel kayo_try_ok_tape_diffs_step __k) =
      match __kayo_fn_try_ok_tape_diffs_fuel __k ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tape_diffs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tape_diffs_dispatch]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl

theorem try_ok_tape_diffs_request_run (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.run (__kayo_req_try_ok_tape_diffs (ε := Empty) ds) (runFuel kayo_try_ok_tape_diffs_step __k) = __kayo_fn_try_ok_tape_diffs_fuel __k ds := by
  unfold KayoProg.run
  rw [try_ok_tape_diffs_request_eval]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl


theorem try_ok_tape_or_inits_zero (xs : (List KTapeOrInit)) :
    __kayo_fn_try_ok_tape_or_inits_fuel 0 xs = .timeout := rfl

theorem try_ok_tape_or_inits_raw_succ (__k : Nat) (xs : (List KTapeOrInit)) :
    runFuel kayo_try_ok_tape_or_inits_step (__k + 1) (.call_try_ok_tape_or_inits xs) =
      tagOutcome kayo_try_ok_tape_or_initsOut.ret_try_ok_tape_or_inits (KayoProg.run (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k) kayo_try_ok_tape_or_initsOut.ret_try_ok_tape_or_inits

theorem try_ok_tape_or_inits_succ (__k : Nat) (xs : (List KTapeOrInit)) :
    __kayo_fn_try_ok_tape_or_inits_fuel (__k + 1) xs = KayoProg.run (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k) := by
  unfold __kayo_fn_try_ok_tape_or_inits_fuel
  rw [try_ok_tape_or_inits_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k) <;> rfl

theorem try_ok_tape_or_inits_dispatch (__k : Nat) (xs : (List KTapeOrInit)) :
    runFuel kayo_try_ok_tape_or_inits_step __k (.call_try_ok_tape_or_inits xs) = tagOutcome kayo_try_ok_tape_or_initsOut.ret_try_ok_tape_or_inits (__kayo_fn_try_ok_tape_or_inits_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tape_or_inits_raw_succ, try_ok_tape_or_inits_succ]

theorem try_ok_tape_or_inits_return_tag (__k : Nat) (xs : (List KTapeOrInit)) (__out : kayo_try_ok_tape_or_initsOut)
    (__h : runFuel kayo_try_ok_tape_or_inits_step __k (.call_try_ok_tape_or_inits xs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tape_or_inits __v ∧ __kayo_fn_try_ok_tape_or_inits_fuel __k xs = .ok __v := by
  rw [try_ok_tape_or_inits_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tape_or_inits_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tape_or_inits_request_eval {ε : Type} (__k : Nat) (xs : (List KTapeOrInit)) :
    KayoProg.eval (__kayo_req_try_ok_tape_or_inits (ε := ε) xs) (runFuel kayo_try_ok_tape_or_inits_step __k) =
      match __kayo_fn_try_ok_tape_or_inits_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tape_or_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tape_or_inits_dispatch]
  cases __kayo_fn_try_ok_tape_or_inits_fuel __k xs <;> rfl

theorem try_ok_tape_or_inits_request_run (__k : Nat) (xs : (List KTapeOrInit)) :
    KayoProg.run (__kayo_req_try_ok_tape_or_inits (ε := Empty) xs) (runFuel kayo_try_ok_tape_or_inits_step __k) = __kayo_fn_try_ok_tape_or_inits_fuel __k xs := by
  unfold KayoProg.run
  rw [try_ok_tape_or_inits_request_eval]
  cases __kayo_fn_try_ok_tape_or_inits_fuel __k xs <;> rfl


end KayoSpec
