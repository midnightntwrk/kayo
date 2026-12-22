module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem re_step_drive_zero (has_wb : Bool) (s : String) (len : UInt64) (st : ReStepState) (steps : UInt64) :
    __kayo_fn_re_step_drive_fuel 0 has_wb s len st steps = .timeout := rfl

theorem re_step_drive_raw_succ (__k : Nat) (has_wb : Bool) (s : String) (len : UInt64) (st : ReStepState) (steps : UInt64) :
    runFuel kayo_re_step_drive_step (__k + 1) (.call_re_step_drive has_wb s len st steps) =
      tagOutcome kayo_re_step_driveOut.ret_re_step_drive (KayoProg.run (__kayo_body_re_step_drive has_wb s len st steps) (runFuel kayo_re_step_drive_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_step_drive has_wb s len st steps) (runFuel kayo_re_step_drive_step __k) kayo_re_step_driveOut.ret_re_step_drive

theorem re_step_drive_succ (__k : Nat) (has_wb : Bool) (s : String) (len : UInt64) (st : ReStepState) (steps : UInt64) :
    __kayo_fn_re_step_drive_fuel (__k + 1) has_wb s len st steps = KayoProg.run (__kayo_body_re_step_drive has_wb s len st steps) (runFuel kayo_re_step_drive_step __k) := by
  unfold __kayo_fn_re_step_drive_fuel
  rw [re_step_drive_raw_succ]
  cases KayoProg.run (__kayo_body_re_step_drive has_wb s len st steps) (runFuel kayo_re_step_drive_step __k) <;> rfl

theorem re_step_drive_dispatch (__k : Nat) (has_wb : Bool) (s : String) (len : UInt64) (st : ReStepState) (steps : UInt64) :
    runFuel kayo_re_step_drive_step __k (.call_re_step_drive has_wb s len st steps) = tagOutcome kayo_re_step_driveOut.ret_re_step_drive (__kayo_fn_re_step_drive_fuel __k has_wb s len st steps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_step_drive_raw_succ, re_step_drive_succ]

theorem re_step_drive_return_tag (__k : Nat) (has_wb : Bool) (s : String) (len : UInt64) (st : ReStepState) (steps : UInt64) (__out : kayo_re_step_driveOut)
    (__h : runFuel kayo_re_step_drive_step __k (.call_re_step_drive has_wb s len st steps) = .ok __out) :
    ∃ __v : ReStepRes, __out = .ret_re_step_drive __v ∧ __kayo_fn_re_step_drive_fuel __k has_wb s len st steps = .ok __v := by
  rw [re_step_drive_dispatch] at __h
  cases __r : __kayo_fn_re_step_drive_fuel __k has_wb s len st steps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_step_drive_request_eval {ε : Type} (__k : Nat) (has_wb : Bool) (s : String) (len : UInt64) (st : ReStepState) (steps : UInt64) :
    KayoProg.eval (__kayo_req_re_step_drive (ε := ε) has_wb s len st steps) (runFuel kayo_re_step_drive_step __k) =
      match __kayo_fn_re_step_drive_fuel __k has_wb s len st steps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_step_drive KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_step_drive_dispatch]
  cases __kayo_fn_re_step_drive_fuel __k has_wb s len st steps <;> rfl

theorem re_step_drive_request_run (__k : Nat) (has_wb : Bool) (s : String) (len : UInt64) (st : ReStepState) (steps : UInt64) :
    KayoProg.run (__kayo_req_re_step_drive (ε := Empty) has_wb s len st steps) (runFuel kayo_re_step_drive_step __k) = __kayo_fn_re_step_drive_fuel __k has_wb s len st steps := by
  unfold KayoProg.run
  rw [re_step_drive_request_eval]
  cases __kayo_fn_re_step_drive_fuel __k has_wb s len st steps <;> rfl


theorem re_prefix_drive_zero (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    __kayo_fn_re_prefix_drive_fuel 0 has_wb s start len st steps = .timeout := rfl

theorem re_prefix_drive_raw_succ (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    runFuel kayo_re_prefix_drive_step (__k + 1) (.call_re_prefix_drive has_wb s start len st steps) =
      tagOutcome kayo_re_prefix_driveOut.ret_re_prefix_drive (KayoProg.run (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) kayo_re_prefix_driveOut.ret_re_prefix_drive

theorem re_prefix_drive_succ (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    __kayo_fn_re_prefix_drive_fuel (__k + 1) has_wb s start len st steps = KayoProg.run (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) := by
  unfold __kayo_fn_re_prefix_drive_fuel
  rw [re_prefix_drive_raw_succ]
  cases KayoProg.run (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) <;> rfl

theorem re_prefix_drive_dispatch (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    runFuel kayo_re_prefix_drive_step __k (.call_re_prefix_drive has_wb s start len st steps) = tagOutcome kayo_re_prefix_driveOut.ret_re_prefix_drive (__kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_prefix_drive_raw_succ, re_prefix_drive_succ]

theorem re_prefix_drive_return_tag (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) (__out : kayo_re_prefix_driveOut)
    (__h : runFuel kayo_re_prefix_drive_step __k (.call_re_prefix_drive has_wb s start len st steps) = .ok __out) :
    ∃ __v : RePrefixRes, __out = .ret_re_prefix_drive __v ∧ __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps = .ok __v := by
  rw [re_prefix_drive_dispatch] at __h
  cases __r : __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_prefix_drive_request_eval {ε : Type} (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    KayoProg.eval (__kayo_req_re_prefix_drive (ε := ε) has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) =
      match __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_prefix_drive KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_prefix_drive_dispatch]
  cases __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps <;> rfl

theorem re_prefix_drive_request_run (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    KayoProg.run (__kayo_req_re_prefix_drive (ε := Empty) has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) = __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps := by
  unfold KayoProg.run
  rw [re_prefix_drive_request_eval]
  cases __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps <;> rfl


theorem scan_block_comment_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_block_comment_end_fuel 0 s idx len = .timeout := rfl

theorem scan_block_comment_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_block_comment_end_step (__k + 1) (.call_scan_block_comment_end s idx len) =
      tagOutcome kayo_scan_block_comment_endOut.ret_scan_block_comment_end (KayoProg.run (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k) kayo_scan_block_comment_endOut.ret_scan_block_comment_end

theorem scan_block_comment_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_block_comment_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k) := by
  unfold __kayo_fn_scan_block_comment_end_fuel
  rw [scan_block_comment_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_block_comment_end s idx len) (runFuel kayo_scan_block_comment_end_step __k) <;> rfl

theorem scan_block_comment_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_block_comment_end_step __k (.call_scan_block_comment_end s idx len) = tagOutcome kayo_scan_block_comment_endOut.ret_scan_block_comment_end (__kayo_fn_scan_block_comment_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_block_comment_end_raw_succ, scan_block_comment_end_succ]

theorem scan_block_comment_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_block_comment_endOut)
    (__h : runFuel kayo_scan_block_comment_end_step __k (.call_scan_block_comment_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_block_comment_end __v ∧ __kayo_fn_scan_block_comment_end_fuel __k s idx len = .ok __v := by
  rw [scan_block_comment_end_dispatch] at __h
  cases __r : __kayo_fn_scan_block_comment_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_block_comment_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_block_comment_end (ε := ε) s idx len) (runFuel kayo_scan_block_comment_end_step __k) =
      match __kayo_fn_scan_block_comment_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_block_comment_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_block_comment_end_dispatch]
  cases __kayo_fn_scan_block_comment_end_fuel __k s idx len <;> rfl

theorem scan_block_comment_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_block_comment_end (ε := Empty) s idx len) (runFuel kayo_scan_block_comment_end_step __k) = __kayo_fn_scan_block_comment_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_block_comment_end_request_eval]
  cases __kayo_fn_scan_block_comment_end_fuel __k s idx len <;> rfl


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


end KayoSpec
