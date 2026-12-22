module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_hook_items_pipes_zero (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel 0 hs = .timeout := rfl

theorem desugar_hook_items_pipes_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step (__k + 1) (.call_desugar_hook_items_pipes hs) =
      tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes

theorem desugar_hook_items_pipes_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel (__k + 1) hs = KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_items_pipes_fuel
  rw [desugar_hook_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) <;> rfl

theorem desugar_hook_items_pipes_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (__kayo_fn_desugar_hook_items_pipes_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_items_pipes_raw_succ, desugar_hook_items_pipes_succ]

theorem desugar_hook_items_pipes_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_desugar_hook_items_pipesOut)
    (__h : runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = .ok __out) :
    ∃ __v : (Except String (List KHookItem)), __out = .ret_desugar_hook_items_pipes __v ∧ __kayo_fn_desugar_hook_items_pipes_fuel __k hs = .ok __v := by
  rw [desugar_hook_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_items_pipes_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_desugar_hook_items_pipes (ε := ε) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) =
      match __kayo_fn_desugar_hook_items_pipes_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_items_pipes_dispatch]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl

theorem desugar_hook_items_pipes_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_desugar_hook_items_pipes (ε := Empty) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) = __kayo_fn_desugar_hook_items_pipes_fuel __k hs := by
  unfold KayoProg.run
  rw [desugar_hook_items_pipes_request_eval]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl


theorem desugar_state_match_arms_pipes_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel 0 arms = .timeout := rfl

theorem desugar_state_match_arms_pipes_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_desugar_state_match_arms_pipes_step (__k + 1) (.call_desugar_state_match_arms_pipes arms) =
      tagOutcome kayo_desugar_state_match_arms_pipesOut.ret_desugar_state_match_arms_pipes (KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_match_arms_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_match_arms_pipes_step __k) kayo_desugar_state_match_arms_pipesOut.ret_desugar_state_match_arms_pipes

theorem desugar_state_match_arms_pipes_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel (__k + 1) arms = KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_match_arms_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_match_arms_pipes_fuel
  rw [desugar_state_match_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms) (runFuel kayo_desugar_state_match_arms_pipes_step __k) <;> rfl

theorem desugar_state_match_arms_pipes_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_desugar_state_match_arms_pipes_step __k (.call_desugar_state_match_arms_pipes arms) = tagOutcome kayo_desugar_state_match_arms_pipesOut.ret_desugar_state_match_arms_pipes (__kayo_fn_desugar_state_match_arms_pipes_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_match_arms_pipes_raw_succ, desugar_state_match_arms_pipes_succ]

theorem desugar_state_match_arms_pipes_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_desugar_state_match_arms_pipesOut)
    (__h : runFuel kayo_desugar_state_match_arms_pipes_step __k (.call_desugar_state_match_arms_pipes arms) = .ok __out) :
    ∃ __v : (Except String (List KStateMatchArm)), __out = .ret_desugar_state_match_arms_pipes __v ∧ __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms = .ok __v := by
  rw [desugar_state_match_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_match_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_desugar_state_match_arms_pipes (ε := ε) arms) (runFuel kayo_desugar_state_match_arms_pipes_step __k) =
      match __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_match_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_match_arms_pipes_dispatch]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rfl

theorem desugar_state_match_arms_pipes_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_desugar_state_match_arms_pipes (ε := Empty) arms) (runFuel kayo_desugar_state_match_arms_pipes_step __k) = __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms := by
  unfold KayoProg.run
  rw [desugar_state_match_arms_pipes_request_eval]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms <;> rfl


theorem desugar_state_expr_pipes_zero (se : KStateExpr) :
    __kayo_fn_desugar_state_expr_pipes_fuel 0 se = .timeout := rfl

theorem desugar_state_expr_pipes_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_desugar_state_match_arms_pipes_step (__k + 1) (.call_desugar_state_expr_pipes se) =
      tagOutcome kayo_desugar_state_match_arms_pipesOut.ret_desugar_state_expr_pipes (KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_match_arms_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_match_arms_pipes_step __k) kayo_desugar_state_match_arms_pipesOut.ret_desugar_state_expr_pipes

theorem desugar_state_expr_pipes_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_desugar_state_expr_pipes_fuel (__k + 1) se = KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_match_arms_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_expr_pipes_fuel
  rw [desugar_state_expr_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_expr_pipes se) (runFuel kayo_desugar_state_match_arms_pipes_step __k) <;> rfl

theorem desugar_state_expr_pipes_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_desugar_state_match_arms_pipes_step __k (.call_desugar_state_expr_pipes se) = tagOutcome kayo_desugar_state_match_arms_pipesOut.ret_desugar_state_expr_pipes (__kayo_fn_desugar_state_expr_pipes_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_expr_pipes_raw_succ, desugar_state_expr_pipes_succ]

theorem desugar_state_expr_pipes_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_desugar_state_match_arms_pipesOut)
    (__h : runFuel kayo_desugar_state_match_arms_pipes_step __k (.call_desugar_state_expr_pipes se) = .ok __out) :
    ∃ __v : (Except String KStateExpr), __out = .ret_desugar_state_expr_pipes __v ∧ __kayo_fn_desugar_state_expr_pipes_fuel __k se = .ok __v := by
  rw [desugar_state_expr_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_expr_pipes_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_desugar_state_expr_pipes (ε := ε) se) (runFuel kayo_desugar_state_match_arms_pipes_step __k) =
      match __kayo_fn_desugar_state_expr_pipes_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_expr_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_expr_pipes_dispatch]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rfl

theorem desugar_state_expr_pipes_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_desugar_state_expr_pipes (ε := Empty) se) (runFuel kayo_desugar_state_match_arms_pipes_step __k) = __kayo_fn_desugar_state_expr_pipes_fuel __k se := by
  unfold KayoProg.run
  rw [desugar_state_expr_pipes_request_eval]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se <;> rfl


theorem desugar_tape_diffs_pipes_zero (ds : (List KTapeDiff)) :
    __kayo_fn_desugar_tape_diffs_pipes_fuel 0 ds = .timeout := rfl

theorem desugar_tape_diffs_pipes_raw_succ (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_desugar_tape_diffs_pipes_step (__k + 1) (.call_desugar_tape_diffs_pipes ds) =
      tagOutcome kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes (KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes

theorem desugar_tape_diffs_pipes_succ (__k : Nat) (ds : (List KTapeDiff)) :
    __kayo_fn_desugar_tape_diffs_pipes_fuel (__k + 1) ds = KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) := by
  unfold __kayo_fn_desugar_tape_diffs_pipes_fuel
  rw [desugar_tape_diffs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) <;> rfl

theorem desugar_tape_diffs_pipes_dispatch (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_desugar_tape_diffs_pipes_step __k (.call_desugar_tape_diffs_pipes ds) = tagOutcome kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes (__kayo_fn_desugar_tape_diffs_pipes_fuel __k ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tape_diffs_pipes_raw_succ, desugar_tape_diffs_pipes_succ]

theorem desugar_tape_diffs_pipes_return_tag (__k : Nat) (ds : (List KTapeDiff)) (__out : kayo_desugar_tape_diffs_pipesOut)
    (__h : runFuel kayo_desugar_tape_diffs_pipes_step __k (.call_desugar_tape_diffs_pipes ds) = .ok __out) :
    ∃ __v : (Except String (List KTapeDiff)), __out = .ret_desugar_tape_diffs_pipes __v ∧ __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds = .ok __v := by
  rw [desugar_tape_diffs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tape_diffs_pipes_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.eval (__kayo_req_desugar_tape_diffs_pipes (ε := ε) ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) =
      match __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tape_diffs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tape_diffs_pipes_dispatch]
  cases __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds <;> rfl

theorem desugar_tape_diffs_pipes_request_run (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.run (__kayo_req_desugar_tape_diffs_pipes (ε := Empty) ds) (runFuel kayo_desugar_tape_diffs_pipes_step __k) = __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds := by
  unfold KayoProg.run
  rw [desugar_tape_diffs_pipes_request_eval]
  cases __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds <;> rfl


theorem desugar_tape_or_inits_pipes_zero (xs : (List KTapeOrInit)) :
    __kayo_fn_desugar_tape_or_inits_pipes_fuel 0 xs = .timeout := rfl

theorem desugar_tape_or_inits_pipes_raw_succ (__k : Nat) (xs : (List KTapeOrInit)) :
    runFuel kayo_desugar_tape_or_inits_pipes_step (__k + 1) (.call_desugar_tape_or_inits_pipes xs) =
      tagOutcome kayo_desugar_tape_or_inits_pipesOut.ret_desugar_tape_or_inits_pipes (KayoProg.run (__kayo_body_desugar_tape_or_inits_pipes xs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tape_or_inits_pipes xs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) kayo_desugar_tape_or_inits_pipesOut.ret_desugar_tape_or_inits_pipes

theorem desugar_tape_or_inits_pipes_succ (__k : Nat) (xs : (List KTapeOrInit)) :
    __kayo_fn_desugar_tape_or_inits_pipes_fuel (__k + 1) xs = KayoProg.run (__kayo_body_desugar_tape_or_inits_pipes xs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) := by
  unfold __kayo_fn_desugar_tape_or_inits_pipes_fuel
  rw [desugar_tape_or_inits_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tape_or_inits_pipes xs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) <;> rfl

theorem desugar_tape_or_inits_pipes_dispatch (__k : Nat) (xs : (List KTapeOrInit)) :
    runFuel kayo_desugar_tape_or_inits_pipes_step __k (.call_desugar_tape_or_inits_pipes xs) = tagOutcome kayo_desugar_tape_or_inits_pipesOut.ret_desugar_tape_or_inits_pipes (__kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tape_or_inits_pipes_raw_succ, desugar_tape_or_inits_pipes_succ]

theorem desugar_tape_or_inits_pipes_return_tag (__k : Nat) (xs : (List KTapeOrInit)) (__out : kayo_desugar_tape_or_inits_pipesOut)
    (__h : runFuel kayo_desugar_tape_or_inits_pipes_step __k (.call_desugar_tape_or_inits_pipes xs) = .ok __out) :
    ∃ __v : (Except String (List KTapeOrInit)), __out = .ret_desugar_tape_or_inits_pipes __v ∧ __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs = .ok __v := by
  rw [desugar_tape_or_inits_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tape_or_inits_pipes_request_eval {ε : Type} (__k : Nat) (xs : (List KTapeOrInit)) :
    KayoProg.eval (__kayo_req_desugar_tape_or_inits_pipes (ε := ε) xs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) =
      match __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tape_or_inits_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tape_or_inits_pipes_dispatch]
  cases __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs <;> rfl

theorem desugar_tape_or_inits_pipes_request_run (__k : Nat) (xs : (List KTapeOrInit)) :
    KayoProg.run (__kayo_req_desugar_tape_or_inits_pipes (ε := Empty) xs) (runFuel kayo_desugar_tape_or_inits_pipes_step __k) = __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs := by
  unfold KayoProg.run
  rw [desugar_tape_or_inits_pipes_request_eval]
  cases __kayo_fn_desugar_tape_or_inits_pipes_fuel __k xs <;> rfl


end KayoSpec
