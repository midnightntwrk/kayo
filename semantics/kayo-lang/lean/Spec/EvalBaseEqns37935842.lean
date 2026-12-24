module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem scan_ws_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_ws_end_fuel 0 s idx len = .timeout := rfl

theorem scan_ws_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_ws_end_step (__k + 1) (.call_scan_ws_end s idx len) =
      tagOutcome kayo_scan_ws_endOut.ret_scan_ws_end (KayoProg.run (__kayo_body_scan_ws_end s idx len) (runFuel kayo_scan_ws_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_ws_end s idx len) (runFuel kayo_scan_ws_end_step __k) kayo_scan_ws_endOut.ret_scan_ws_end

theorem scan_ws_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_ws_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_ws_end s idx len) (runFuel kayo_scan_ws_end_step __k) := by
  unfold __kayo_fn_scan_ws_end_fuel
  rw [scan_ws_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_ws_end s idx len) (runFuel kayo_scan_ws_end_step __k) <;> rfl

theorem scan_ws_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_ws_end_step __k (.call_scan_ws_end s idx len) = tagOutcome kayo_scan_ws_endOut.ret_scan_ws_end (__kayo_fn_scan_ws_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_ws_end_raw_succ, scan_ws_end_succ]

theorem scan_ws_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_ws_endOut)
    (__h : runFuel kayo_scan_ws_end_step __k (.call_scan_ws_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_ws_end __v ∧ __kayo_fn_scan_ws_end_fuel __k s idx len = .ok __v := by
  rw [scan_ws_end_dispatch] at __h
  cases __r : __kayo_fn_scan_ws_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_ws_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_ws_end (ε := ε) s idx len) (runFuel kayo_scan_ws_end_step __k) =
      match __kayo_fn_scan_ws_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_ws_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_ws_end_dispatch]
  cases __kayo_fn_scan_ws_end_fuel __k s idx len <;> rfl

theorem scan_ws_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_ws_end (ε := Empty) s idx len) (runFuel kayo_scan_ws_end_step __k) = __kayo_fn_scan_ws_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_ws_end_request_eval]
  cases __kayo_fn_scan_ws_end_fuel __k s idx len <;> rfl


theorem obj_lex_loop_zero (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (skip_specs : (List ObjTokSpec)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel 0 s idx len lits skip_specs line_comments block_comments acc fuel = .timeout := rfl

theorem obj_lex_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (skip_specs : (List ObjTokSpec)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step (__k + 1) (.call_obj_lex_loop s idx len lits skip_specs line_comments block_comments acc fuel) =
      tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (KayoProg.run (__kayo_body_obj_lex_loop s idx len lits skip_specs line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_lex_loop s idx len lits skip_specs line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) kayo_obj_lex_loopOut.ret_obj_lex_loop

theorem obj_lex_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (skip_specs : (List ObjTokSpec)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel (__k + 1) s idx len lits skip_specs line_comments block_comments acc fuel = KayoProg.run (__kayo_body_obj_lex_loop s idx len lits skip_specs line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) := by
  unfold __kayo_fn_obj_lex_loop_fuel
  rw [obj_lex_loop_raw_succ]
  cases KayoProg.run (__kayo_body_obj_lex_loop s idx len lits skip_specs line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) <;> rfl

theorem obj_lex_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (skip_specs : (List ObjTokSpec)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits skip_specs line_comments block_comments acc fuel) = tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (__kayo_fn_obj_lex_loop_fuel __k s idx len lits skip_specs line_comments block_comments acc fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_lex_loop_raw_succ, obj_lex_loop_succ]

theorem obj_lex_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (skip_specs : (List ObjTokSpec)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) (__out : kayo_obj_lex_loopOut)
    (__h : runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits skip_specs line_comments block_comments acc fuel) = .ok __out) :
    ∃ __v : (Option (List String)), __out = .ret_obj_lex_loop __v ∧ __kayo_fn_obj_lex_loop_fuel __k s idx len lits skip_specs line_comments block_comments acc fuel = .ok __v := by
  rw [obj_lex_loop_dispatch] at __h
  cases __r : __kayo_fn_obj_lex_loop_fuel __k s idx len lits skip_specs line_comments block_comments acc fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_lex_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (skip_specs : (List ObjTokSpec)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_obj_lex_loop (ε := ε) s idx len lits skip_specs line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) =
      match __kayo_fn_obj_lex_loop_fuel __k s idx len lits skip_specs line_comments block_comments acc fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_lex_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_lex_loop_dispatch]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits skip_specs line_comments block_comments acc fuel <;> rfl

theorem obj_lex_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (skip_specs : (List ObjTokSpec)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_obj_lex_loop (ε := Empty) s idx len lits skip_specs line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) = __kayo_fn_obj_lex_loop_fuel __k s idx len lits skip_specs line_comments block_comments acc fuel := by
  unfold KayoProg.run
  rw [obj_lex_loop_request_eval]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits skip_specs line_comments block_comments acc fuel <;> rfl


theorem remove_one_zero (xs : (List Int)) (n : Int) :
    __kayo_fn_remove_one_fuel 0 xs n = .timeout := rfl

theorem remove_one_raw_succ (__k : Nat) (xs : (List Int)) (n : Int) :
    runFuel kayo_remove_one_step (__k + 1) (.call_remove_one xs n) =
      tagOutcome kayo_remove_oneOut.ret_remove_one (KayoProg.run (__kayo_body_remove_one xs n) (runFuel kayo_remove_one_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_remove_one xs n) (runFuel kayo_remove_one_step __k) kayo_remove_oneOut.ret_remove_one

theorem remove_one_succ (__k : Nat) (xs : (List Int)) (n : Int) :
    __kayo_fn_remove_one_fuel (__k + 1) xs n = KayoProg.run (__kayo_body_remove_one xs n) (runFuel kayo_remove_one_step __k) := by
  unfold __kayo_fn_remove_one_fuel
  rw [remove_one_raw_succ]
  cases KayoProg.run (__kayo_body_remove_one xs n) (runFuel kayo_remove_one_step __k) <;> rfl

theorem remove_one_dispatch (__k : Nat) (xs : (List Int)) (n : Int) :
    runFuel kayo_remove_one_step __k (.call_remove_one xs n) = tagOutcome kayo_remove_oneOut.ret_remove_one (__kayo_fn_remove_one_fuel __k xs n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [remove_one_raw_succ, remove_one_succ]

theorem remove_one_return_tag (__k : Nat) (xs : (List Int)) (n : Int) (__out : kayo_remove_oneOut)
    (__h : runFuel kayo_remove_one_step __k (.call_remove_one xs n) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_remove_one __v ∧ __kayo_fn_remove_one_fuel __k xs n = .ok __v := by
  rw [remove_one_dispatch] at __h
  cases __r : __kayo_fn_remove_one_fuel __k xs n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem remove_one_request_eval {ε : Type} (__k : Nat) (xs : (List Int)) (n : Int) :
    KayoProg.eval (__kayo_req_remove_one (ε := ε) xs n) (runFuel kayo_remove_one_step __k) =
      match __kayo_fn_remove_one_fuel __k xs n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_remove_one KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, remove_one_dispatch]
  cases __kayo_fn_remove_one_fuel __k xs n <;> rfl

theorem remove_one_request_run (__k : Nat) (xs : (List Int)) (n : Int) :
    KayoProg.run (__kayo_req_remove_one (ε := Empty) xs n) (runFuel kayo_remove_one_step __k) = __kayo_fn_remove_one_fuel __k xs n := by
  unfold KayoProg.run
  rw [remove_one_request_eval]
  cases __kayo_fn_remove_one_fuel __k xs n <;> rfl


end KayoSpec
