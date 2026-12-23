module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem wilds_zero (n : UInt64) :
    __kayo_fn_wilds_fuel 0 n = .timeout := rfl

theorem wilds_raw_succ (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step (__k + 1) (.call_wilds n) =
      tagOutcome kayo_wildsOut.ret_wilds (KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) kayo_wildsOut.ret_wilds

theorem wilds_succ (__k : Nat) (n : UInt64) :
    __kayo_fn_wilds_fuel (__k + 1) n = KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) := by
  unfold __kayo_fn_wilds_fuel
  rw [wilds_raw_succ]
  cases KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) <;> rfl

theorem wilds_dispatch (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step __k (.call_wilds n) = tagOutcome kayo_wildsOut.ret_wilds (__kayo_fn_wilds_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [wilds_raw_succ, wilds_succ]

theorem wilds_return_tag (__k : Nat) (n : UInt64) (__out : kayo_wildsOut)
    (__h : runFuel kayo_wilds_step __k (.call_wilds n) = .ok __out) :
    ∃ __v : (List MPat), __out = .ret_wilds __v ∧ __kayo_fn_wilds_fuel __k n = .ok __v := by
  rw [wilds_dispatch] at __h
  cases __r : __kayo_fn_wilds_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem wilds_request_eval {ε : Type} (__k : Nat) (n : UInt64) :
    KayoProg.eval (__kayo_req_wilds (ε := ε) n) (runFuel kayo_wilds_step __k) =
      match __kayo_fn_wilds_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_wilds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, wilds_dispatch]
  cases __kayo_fn_wilds_fuel __k n <;> rfl

theorem wilds_request_run (__k : Nat) (n : UInt64) :
    KayoProg.run (__kayo_req_wilds (ε := Empty) n) (runFuel kayo_wilds_step __k) = __kayo_fn_wilds_fuel __k n := by
  unfold KayoProg.run
  rw [wilds_request_eval]
  cases __kayo_fn_wilds_fuel __k n <;> rfl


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


theorem check_guard_expr_refine_zero (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_guard_expr_refine_fuel 0 e env untyped shadowed = .timeout := rfl

theorem check_guard_expr_refine_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_guard_expr_refine_step (__k + 1) (.call_check_guard_expr_refine e env untyped shadowed) =
      tagOutcome kayo_check_guard_expr_refineOut.ret_check_guard_expr_refine (KayoProg.run (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) kayo_check_guard_expr_refineOut.ret_check_guard_expr_refine

theorem check_guard_expr_refine_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_guard_expr_refine_fuel (__k + 1) e env untyped shadowed = KayoProg.run (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) := by
  unfold __kayo_fn_check_guard_expr_refine_fuel
  rw [check_guard_expr_refine_raw_succ]
  cases KayoProg.run (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) <;> rfl

theorem check_guard_expr_refine_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_guard_expr_refine_step __k (.call_check_guard_expr_refine e env untyped shadowed) = tagOutcome kayo_check_guard_expr_refineOut.ret_check_guard_expr_refine (__kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_guard_expr_refine_raw_succ, check_guard_expr_refine_succ]

theorem check_guard_expr_refine_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) (__out : kayo_check_guard_expr_refineOut)
    (__h : runFuel kayo_check_guard_expr_refine_step __k (.call_check_guard_expr_refine e env untyped shadowed) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_guard_expr_refine __v ∧ __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed = .ok __v := by
  rw [check_guard_expr_refine_dispatch] at __h
  cases __r : __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_guard_expr_refine_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_guard_expr_refine (ε := ε) e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) =
      match __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_guard_expr_refine KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_guard_expr_refine_dispatch]
  cases __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed <;> rfl

theorem check_guard_expr_refine_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_guard_expr_refine (ε := Empty) e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) = __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed := by
  unfold KayoProg.run
  rw [check_guard_expr_refine_request_eval]
  cases __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed <;> rfl


end KayoSpec
