module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem pat_has_hex_x_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_pat_has_hex_x_fuel 0 s idx len = .timeout := rfl

theorem pat_has_hex_x_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_pat_has_hex_x_step (__k + 1) (.call_pat_has_hex_x s idx len) =
      tagOutcome kayo_pat_has_hex_xOut.ret_pat_has_hex_x (KayoProg.run (__kayo_body_pat_has_hex_x s idx len) (runFuel kayo_pat_has_hex_x_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_has_hex_x s idx len) (runFuel kayo_pat_has_hex_x_step __k) kayo_pat_has_hex_xOut.ret_pat_has_hex_x

theorem pat_has_hex_x_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_pat_has_hex_x_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_pat_has_hex_x s idx len) (runFuel kayo_pat_has_hex_x_step __k) := by
  unfold __kayo_fn_pat_has_hex_x_fuel
  rw [pat_has_hex_x_raw_succ]
  cases KayoProg.run (__kayo_body_pat_has_hex_x s idx len) (runFuel kayo_pat_has_hex_x_step __k) <;> rfl

theorem pat_has_hex_x_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_pat_has_hex_x_step __k (.call_pat_has_hex_x s idx len) = tagOutcome kayo_pat_has_hex_xOut.ret_pat_has_hex_x (__kayo_fn_pat_has_hex_x_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_has_hex_x_raw_succ, pat_has_hex_x_succ]

theorem pat_has_hex_x_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_pat_has_hex_xOut)
    (__h : runFuel kayo_pat_has_hex_x_step __k (.call_pat_has_hex_x s idx len) = .ok __out) :
    ∃ __v : Bool, __out = .ret_pat_has_hex_x __v ∧ __kayo_fn_pat_has_hex_x_fuel __k s idx len = .ok __v := by
  rw [pat_has_hex_x_dispatch] at __h
  cases __r : __kayo_fn_pat_has_hex_x_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_has_hex_x_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_pat_has_hex_x (ε := ε) s idx len) (runFuel kayo_pat_has_hex_x_step __k) =
      match __kayo_fn_pat_has_hex_x_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_has_hex_x KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_has_hex_x_dispatch]
  cases __kayo_fn_pat_has_hex_x_fuel __k s idx len <;> rfl

theorem pat_has_hex_x_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_pat_has_hex_x (ε := Empty) s idx len) (runFuel kayo_pat_has_hex_x_step __k) = __kayo_fn_pat_has_hex_x_fuel __k s idx len := by
  unfold KayoProg.run
  rw [pat_has_hex_x_request_eval]
  cases __kayo_fn_pat_has_hex_x_fuel __k s idx len <;> rfl


theorem scan_digits_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_digits_end_fuel 0 s idx len = .timeout := rfl

theorem scan_digits_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_digits_end_step (__k + 1) (.call_scan_digits_end s idx len) =
      tagOutcome kayo_scan_digits_endOut.ret_scan_digits_end (KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) kayo_scan_digits_endOut.ret_scan_digits_end

theorem scan_digits_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_digits_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) := by
  unfold __kayo_fn_scan_digits_end_fuel
  rw [scan_digits_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_digits_end s idx len) (runFuel kayo_scan_digits_end_step __k) <;> rfl

theorem scan_digits_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_digits_end_step __k (.call_scan_digits_end s idx len) = tagOutcome kayo_scan_digits_endOut.ret_scan_digits_end (__kayo_fn_scan_digits_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_digits_end_raw_succ, scan_digits_end_succ]

theorem scan_digits_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_digits_endOut)
    (__h : runFuel kayo_scan_digits_end_step __k (.call_scan_digits_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_digits_end __v ∧ __kayo_fn_scan_digits_end_fuel __k s idx len = .ok __v := by
  rw [scan_digits_end_dispatch] at __h
  cases __r : __kayo_fn_scan_digits_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_digits_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_digits_end (ε := ε) s idx len) (runFuel kayo_scan_digits_end_step __k) =
      match __kayo_fn_scan_digits_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_digits_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_digits_end_dispatch]
  cases __kayo_fn_scan_digits_end_fuel __k s idx len <;> rfl

theorem scan_digits_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_digits_end (ε := Empty) s idx len) (runFuel kayo_scan_digits_end_step __k) = __kayo_fn_scan_digits_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_digits_end_request_eval]
  cases __kayo_fn_scan_digits_end_fuel __k s idx len <;> rfl


theorem scan_hex_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_hex_end_fuel 0 s idx len = .timeout := rfl

theorem scan_hex_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_hex_end_step (__k + 1) (.call_scan_hex_end s idx len) =
      tagOutcome kayo_scan_hex_endOut.ret_scan_hex_end (KayoProg.run (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k) kayo_scan_hex_endOut.ret_scan_hex_end

theorem scan_hex_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_hex_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k) := by
  unfold __kayo_fn_scan_hex_end_fuel
  rw [scan_hex_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_hex_end s idx len) (runFuel kayo_scan_hex_end_step __k) <;> rfl

theorem scan_hex_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_hex_end_step __k (.call_scan_hex_end s idx len) = tagOutcome kayo_scan_hex_endOut.ret_scan_hex_end (__kayo_fn_scan_hex_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_hex_end_raw_succ, scan_hex_end_succ]

theorem scan_hex_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_hex_endOut)
    (__h : runFuel kayo_scan_hex_end_step __k (.call_scan_hex_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_hex_end __v ∧ __kayo_fn_scan_hex_end_fuel __k s idx len = .ok __v := by
  rw [scan_hex_end_dispatch] at __h
  cases __r : __kayo_fn_scan_hex_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_hex_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_hex_end (ε := ε) s idx len) (runFuel kayo_scan_hex_end_step __k) =
      match __kayo_fn_scan_hex_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_hex_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_hex_end_dispatch]
  cases __kayo_fn_scan_hex_end_fuel __k s idx len <;> rfl

theorem scan_hex_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_hex_end (ε := Empty) s idx len) (runFuel kayo_scan_hex_end_step __k) = __kayo_fn_scan_hex_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_hex_end_request_eval]
  cases __kayo_fn_scan_hex_end_fuel __k s idx len <;> rfl


theorem scan_ident_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_ident_end_fuel 0 s idx len = .timeout := rfl

theorem scan_ident_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_ident_end_step (__k + 1) (.call_scan_ident_end s idx len) =
      tagOutcome kayo_scan_ident_endOut.ret_scan_ident_end (KayoProg.run (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k) kayo_scan_ident_endOut.ret_scan_ident_end

theorem scan_ident_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_ident_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k) := by
  unfold __kayo_fn_scan_ident_end_fuel
  rw [scan_ident_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_ident_end s idx len) (runFuel kayo_scan_ident_end_step __k) <;> rfl

theorem scan_ident_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_ident_end_step __k (.call_scan_ident_end s idx len) = tagOutcome kayo_scan_ident_endOut.ret_scan_ident_end (__kayo_fn_scan_ident_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_ident_end_raw_succ, scan_ident_end_succ]

theorem scan_ident_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_ident_endOut)
    (__h : runFuel kayo_scan_ident_end_step __k (.call_scan_ident_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_ident_end __v ∧ __kayo_fn_scan_ident_end_fuel __k s idx len = .ok __v := by
  rw [scan_ident_end_dispatch] at __h
  cases __r : __kayo_fn_scan_ident_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_ident_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_ident_end (ε := ε) s idx len) (runFuel kayo_scan_ident_end_step __k) =
      match __kayo_fn_scan_ident_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_ident_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_ident_end_dispatch]
  cases __kayo_fn_scan_ident_end_fuel __k s idx len <;> rfl

theorem scan_ident_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_ident_end (ε := Empty) s idx len) (runFuel kayo_scan_ident_end_step __k) = __kayo_fn_scan_ident_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_ident_end_request_eval]
  cases __kayo_fn_scan_ident_end_fuel __k s idx len <;> rfl


theorem obj_lex_loop_zero (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel 0 s idx len lits acc fuel = .timeout := rfl

theorem obj_lex_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step (__k + 1) (.call_obj_lex_loop s idx len lits acc fuel) =
      tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (KayoProg.run (__kayo_body_obj_lex_loop s idx len lits acc fuel) (runFuel kayo_obj_lex_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_lex_loop s idx len lits acc fuel) (runFuel kayo_obj_lex_loop_step __k) kayo_obj_lex_loopOut.ret_obj_lex_loop

theorem obj_lex_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel (__k + 1) s idx len lits acc fuel = KayoProg.run (__kayo_body_obj_lex_loop s idx len lits acc fuel) (runFuel kayo_obj_lex_loop_step __k) := by
  unfold __kayo_fn_obj_lex_loop_fuel
  rw [obj_lex_loop_raw_succ]
  cases KayoProg.run (__kayo_body_obj_lex_loop s idx len lits acc fuel) (runFuel kayo_obj_lex_loop_step __k) <;> rfl

theorem obj_lex_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits acc fuel) = tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (__kayo_fn_obj_lex_loop_fuel __k s idx len lits acc fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_lex_loop_raw_succ, obj_lex_loop_succ]

theorem obj_lex_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) (__out : kayo_obj_lex_loopOut)
    (__h : runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits acc fuel) = .ok __out) :
    ∃ __v : (Option (List String)), __out = .ret_obj_lex_loop __v ∧ __kayo_fn_obj_lex_loop_fuel __k s idx len lits acc fuel = .ok __v := by
  rw [obj_lex_loop_dispatch] at __h
  cases __r : __kayo_fn_obj_lex_loop_fuel __k s idx len lits acc fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_lex_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_obj_lex_loop (ε := ε) s idx len lits acc fuel) (runFuel kayo_obj_lex_loop_step __k) =
      match __kayo_fn_obj_lex_loop_fuel __k s idx len lits acc fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_lex_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_lex_loop_dispatch]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits acc fuel <;> rfl

theorem obj_lex_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (acc : (List String)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_obj_lex_loop (ε := Empty) s idx len lits acc fuel) (runFuel kayo_obj_lex_loop_step __k) = __kayo_fn_obj_lex_loop_fuel __k s idx len lits acc fuel := by
  unfold KayoProg.run
  rw [obj_lex_loop_request_eval]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits acc fuel <;> rfl


end KayoSpec
