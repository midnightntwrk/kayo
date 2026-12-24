module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem kept_result_zero (th : Theory) (fuel : Int) (raw : KorePattern) :
    __kayo_fn_kept_result_fuel 0 th fuel raw = .timeout := rfl

theorem kept_result_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) :
    runFuel kayo_kept_result_step (__k + 1) (.call_kept_result th fuel raw) =
      tagOutcome kayo_kept_resultOut.ret_kept_result (KayoProg.run (__kayo_body_kept_result th fuel raw) (runFuel kayo_kept_result_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_kept_result th fuel raw) (runFuel kayo_kept_result_step __k) kayo_kept_resultOut.ret_kept_result

theorem kept_result_succ (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) :
    __kayo_fn_kept_result_fuel (__k + 1) th fuel raw = KayoProg.run (__kayo_body_kept_result th fuel raw) (runFuel kayo_kept_result_step __k) := by
  unfold __kayo_fn_kept_result_fuel
  rw [kept_result_raw_succ]
  cases KayoProg.run (__kayo_body_kept_result th fuel raw) (runFuel kayo_kept_result_step __k) <;> rfl

theorem kept_result_dispatch (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) :
    runFuel kayo_kept_result_step __k (.call_kept_result th fuel raw) = tagOutcome kayo_kept_resultOut.ret_kept_result (__kayo_fn_kept_result_fuel __k th fuel raw) := by
  cases __k with
  | zero => rfl
  | succ k => rw [kept_result_raw_succ, kept_result_succ]

theorem kept_result_return_tag (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (__out : kayo_kept_resultOut)
    (__h : runFuel kayo_kept_result_step __k (.call_kept_result th fuel raw) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_kept_result __v ∧ __kayo_fn_kept_result_fuel __k th fuel raw = .ok __v := by
  rw [kept_result_dispatch] at __h
  cases __r : __kayo_fn_kept_result_fuel __k th fuel raw <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem kept_result_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) :
    KayoProg.eval (__kayo_req_kept_result (ε := ε) th fuel raw) (runFuel kayo_kept_result_step __k) =
      match __kayo_fn_kept_result_fuel __k th fuel raw with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_kept_result KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, kept_result_dispatch]
  cases __kayo_fn_kept_result_fuel __k th fuel raw <;> rfl

theorem kept_result_request_run (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) :
    KayoProg.run (__kayo_req_kept_result (ε := Empty) th fuel raw) (runFuel kayo_kept_result_step __k) = __kayo_fn_kept_result_fuel __k th fuel raw := by
  unfold KayoProg.run
  rw [kept_result_request_eval]
  cases __kayo_fn_kept_result_fuel __k th fuel raw <;> rfl


theorem unvalued_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_unvalued_fuel 0 th p = .timeout := rfl

theorem unvalued_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unvalued_step (__k + 1) (.call_unvalued th p) =
      tagOutcome kayo_unvaluedOut.ret_unvalued (KayoProg.run (__kayo_body_unvalued th p) (runFuel kayo_unvalued_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unvalued th p) (runFuel kayo_unvalued_step __k) kayo_unvaluedOut.ret_unvalued

theorem unvalued_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_unvalued_fuel (__k + 1) th p = KayoProg.run (__kayo_body_unvalued th p) (runFuel kayo_unvalued_step __k) := by
  unfold __kayo_fn_unvalued_fuel
  rw [unvalued_raw_succ]
  cases KayoProg.run (__kayo_body_unvalued th p) (runFuel kayo_unvalued_step __k) <;> rfl

theorem unvalued_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unvalued_step __k (.call_unvalued th p) = tagOutcome kayo_unvaluedOut.ret_unvalued (__kayo_fn_unvalued_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unvalued_raw_succ, unvalued_succ]

theorem unvalued_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_unvaluedOut)
    (__h : runFuel kayo_unvalued_step __k (.call_unvalued th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_unvalued __v ∧ __kayo_fn_unvalued_fuel __k th p = .ok __v := by
  rw [unvalued_dispatch] at __h
  cases __r : __kayo_fn_unvalued_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unvalued_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unvalued (ε := ε) th p) (runFuel kayo_unvalued_step __k) =
      match __kayo_fn_unvalued_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unvalued KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unvalued_dispatch]
  cases __kayo_fn_unvalued_fuel __k th p <;> rfl

theorem unvalued_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_unvalued (ε := Empty) th p) (runFuel kayo_unvalued_step __k) = __kayo_fn_unvalued_fuel __k th p := by
  unfold KayoProg.run
  rw [unvalued_request_eval]
  cases __kayo_fn_unvalued_fuel __k th p <;> rfl


theorem parts_lost_zero (th : Theory) (start : KorePattern) (v : KorePattern) :
    __kayo_fn_parts_lost_fuel 0 th start v = .timeout := rfl

theorem parts_lost_raw_succ (__k : Nat) (th : Theory) (start : KorePattern) (v : KorePattern) :
    runFuel kayo_parts_lost_step (__k + 1) (.call_parts_lost th start v) =
      tagOutcome kayo_parts_lostOut.ret_parts_lost (KayoProg.run (__kayo_body_parts_lost th start v) (runFuel kayo_parts_lost_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parts_lost th start v) (runFuel kayo_parts_lost_step __k) kayo_parts_lostOut.ret_parts_lost

theorem parts_lost_succ (__k : Nat) (th : Theory) (start : KorePattern) (v : KorePattern) :
    __kayo_fn_parts_lost_fuel (__k + 1) th start v = KayoProg.run (__kayo_body_parts_lost th start v) (runFuel kayo_parts_lost_step __k) := by
  unfold __kayo_fn_parts_lost_fuel
  rw [parts_lost_raw_succ]
  cases KayoProg.run (__kayo_body_parts_lost th start v) (runFuel kayo_parts_lost_step __k) <;> rfl

theorem parts_lost_dispatch (__k : Nat) (th : Theory) (start : KorePattern) (v : KorePattern) :
    runFuel kayo_parts_lost_step __k (.call_parts_lost th start v) = tagOutcome kayo_parts_lostOut.ret_parts_lost (__kayo_fn_parts_lost_fuel __k th start v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parts_lost_raw_succ, parts_lost_succ]

theorem parts_lost_return_tag (__k : Nat) (th : Theory) (start : KorePattern) (v : KorePattern) (__out : kayo_parts_lostOut)
    (__h : runFuel kayo_parts_lost_step __k (.call_parts_lost th start v) = .ok __out) :
    ∃ __v : Bool, __out = .ret_parts_lost __v ∧ __kayo_fn_parts_lost_fuel __k th start v = .ok __v := by
  rw [parts_lost_dispatch] at __h
  cases __r : __kayo_fn_parts_lost_fuel __k th start v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parts_lost_request_eval {ε : Type} (__k : Nat) (th : Theory) (start : KorePattern) (v : KorePattern) :
    KayoProg.eval (__kayo_req_parts_lost (ε := ε) th start v) (runFuel kayo_parts_lost_step __k) =
      match __kayo_fn_parts_lost_fuel __k th start v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parts_lost KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parts_lost_dispatch]
  cases __kayo_fn_parts_lost_fuel __k th start v <;> rfl

theorem parts_lost_request_run (__k : Nat) (th : Theory) (start : KorePattern) (v : KorePattern) :
    KayoProg.run (__kayo_req_parts_lost (ε := Empty) th start v) (runFuel kayo_parts_lost_step __k) = __kayo_fn_parts_lost_fuel __k th start v := by
  unfold KayoProg.run
  rw [parts_lost_request_eval]
  cases __kayo_fn_parts_lost_fuel __k th start v <;> rfl


end KayoSpec
