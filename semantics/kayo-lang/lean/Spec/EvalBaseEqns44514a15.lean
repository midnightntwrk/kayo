module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem re_parse_drive_zero (pat : String) (len : UInt64) (st : ReParseState) (steps : UInt64) :
    __kayo_fn_re_parse_drive_fuel 0 pat len st steps = .timeout := rfl

theorem re_parse_drive_raw_succ (__k : Nat) (pat : String) (len : UInt64) (st : ReParseState) (steps : UInt64) :
    runFuel kayo_re_parse_drive_step (__k + 1) (.call_re_parse_drive pat len st steps) =
      tagOutcome kayo_re_parse_driveOut.ret_re_parse_drive (KayoProg.run (__kayo_body_re_parse_drive pat len st steps) (runFuel kayo_re_parse_drive_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_drive pat len st steps) (runFuel kayo_re_parse_drive_step __k) kayo_re_parse_driveOut.ret_re_parse_drive

theorem re_parse_drive_succ (__k : Nat) (pat : String) (len : UInt64) (st : ReParseState) (steps : UInt64) :
    __kayo_fn_re_parse_drive_fuel (__k + 1) pat len st steps = KayoProg.run (__kayo_body_re_parse_drive pat len st steps) (runFuel kayo_re_parse_drive_step __k) := by
  unfold __kayo_fn_re_parse_drive_fuel
  rw [re_parse_drive_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_drive pat len st steps) (runFuel kayo_re_parse_drive_step __k) <;> rfl

theorem re_parse_drive_dispatch (__k : Nat) (pat : String) (len : UInt64) (st : ReParseState) (steps : UInt64) :
    runFuel kayo_re_parse_drive_step __k (.call_re_parse_drive pat len st steps) = tagOutcome kayo_re_parse_driveOut.ret_re_parse_drive (__kayo_fn_re_parse_drive_fuel __k pat len st steps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_drive_raw_succ, re_parse_drive_succ]

theorem re_parse_drive_return_tag (__k : Nat) (pat : String) (len : UInt64) (st : ReParseState) (steps : UInt64) (__out : kayo_re_parse_driveOut)
    (__h : runFuel kayo_re_parse_drive_step __k (.call_re_parse_drive pat len st steps) = .ok __out) :
    ∃ __v : ReParseStep, __out = .ret_re_parse_drive __v ∧ __kayo_fn_re_parse_drive_fuel __k pat len st steps = .ok __v := by
  rw [re_parse_drive_dispatch] at __h
  cases __r : __kayo_fn_re_parse_drive_fuel __k pat len st steps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_drive_request_eval {ε : Type} (__k : Nat) (pat : String) (len : UInt64) (st : ReParseState) (steps : UInt64) :
    KayoProg.eval (__kayo_req_re_parse_drive (ε := ε) pat len st steps) (runFuel kayo_re_parse_drive_step __k) =
      match __kayo_fn_re_parse_drive_fuel __k pat len st steps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_drive KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_drive_dispatch]
  cases __kayo_fn_re_parse_drive_fuel __k pat len st steps <;> rfl

theorem re_parse_drive_request_run (__k : Nat) (pat : String) (len : UInt64) (st : ReParseState) (steps : UInt64) :
    KayoProg.run (__kayo_req_re_parse_drive (ε := Empty) pat len st steps) (runFuel kayo_re_parse_drive_step __k) = __kayo_fn_re_parse_drive_fuel __k pat len st steps := by
  unfold KayoProg.run
  rw [re_parse_drive_request_eval]
  cases __kayo_fn_re_parse_drive_fuel __k pat len st steps <;> rfl


theorem re_parse_u64_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    __kayo_fn_re_parse_u64_loop_fuel 0 pat idx len acc saw overflow = .timeout := rfl

theorem re_parse_u64_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    runFuel kayo_re_parse_u64_loop_step (__k + 1) (.call_re_parse_u64_loop pat idx len acc saw overflow) =
      tagOutcome kayo_re_parse_u64_loopOut.ret_re_parse_u64_loop (KayoProg.run (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) kayo_re_parse_u64_loopOut.ret_re_parse_u64_loop

theorem re_parse_u64_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    __kayo_fn_re_parse_u64_loop_fuel (__k + 1) pat idx len acc saw overflow = KayoProg.run (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) := by
  unfold __kayo_fn_re_parse_u64_loop_fuel
  rw [re_parse_u64_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_u64_loop pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) <;> rfl

theorem re_parse_u64_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    runFuel kayo_re_parse_u64_loop_step __k (.call_re_parse_u64_loop pat idx len acc saw overflow) = tagOutcome kayo_re_parse_u64_loopOut.ret_re_parse_u64_loop (__kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_u64_loop_raw_succ, re_parse_u64_loop_succ]

theorem re_parse_u64_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) (__out : kayo_re_parse_u64_loopOut)
    (__h : runFuel kayo_re_parse_u64_loop_step __k (.call_re_parse_u64_loop pat idx len acc saw overflow) = .ok __out) :
    ∃ __v : (Option (UInt64 × (Bool × UInt64))), __out = .ret_re_parse_u64_loop __v ∧ __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow = .ok __v := by
  rw [re_parse_u64_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_u64_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    KayoProg.eval (__kayo_req_re_parse_u64_loop (ε := ε) pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) =
      match __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_u64_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_u64_loop_dispatch]
  cases __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow <;> rfl

theorem re_parse_u64_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (acc : UInt64) (saw : Bool) (overflow : Bool) :
    KayoProg.run (__kayo_req_re_parse_u64_loop (ε := Empty) pat idx len acc saw overflow) (runFuel kayo_re_parse_u64_loop_step __k) = __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow := by
  unfold KayoProg.run
  rw [re_parse_u64_loop_request_eval]
  cases __kayo_fn_re_parse_u64_loop_fuel __k pat idx len acc saw overflow <;> rfl


theorem scan_line_comment_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_line_comment_end_fuel 0 s idx len = .timeout := rfl

theorem scan_line_comment_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_line_comment_end_step (__k + 1) (.call_scan_line_comment_end s idx len) =
      tagOutcome kayo_scan_line_comment_endOut.ret_scan_line_comment_end (KayoProg.run (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k) kayo_scan_line_comment_endOut.ret_scan_line_comment_end

theorem scan_line_comment_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_line_comment_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k) := by
  unfold __kayo_fn_scan_line_comment_end_fuel
  rw [scan_line_comment_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_line_comment_end s idx len) (runFuel kayo_scan_line_comment_end_step __k) <;> rfl

theorem scan_line_comment_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_line_comment_end_step __k (.call_scan_line_comment_end s idx len) = tagOutcome kayo_scan_line_comment_endOut.ret_scan_line_comment_end (__kayo_fn_scan_line_comment_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_line_comment_end_raw_succ, scan_line_comment_end_succ]

theorem scan_line_comment_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_line_comment_endOut)
    (__h : runFuel kayo_scan_line_comment_end_step __k (.call_scan_line_comment_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_line_comment_end __v ∧ __kayo_fn_scan_line_comment_end_fuel __k s idx len = .ok __v := by
  rw [scan_line_comment_end_dispatch] at __h
  cases __r : __kayo_fn_scan_line_comment_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_line_comment_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_line_comment_end (ε := ε) s idx len) (runFuel kayo_scan_line_comment_end_step __k) =
      match __kayo_fn_scan_line_comment_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_line_comment_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_line_comment_end_dispatch]
  cases __kayo_fn_scan_line_comment_end_fuel __k s idx len <;> rfl

theorem scan_line_comment_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_line_comment_end (ε := Empty) s idx len) (runFuel kayo_scan_line_comment_end_step __k) = __kayo_fn_scan_line_comment_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_line_comment_end_request_eval]
  cases __kayo_fn_scan_line_comment_end_fuel __k s idx len <;> rfl


theorem compute_follow_sets_zero (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    __kayo_fn_compute_follow_sets_fuel 0 rules nullable firsts rounds follows = .timeout := rfl

theorem compute_follow_sets_raw_succ (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    runFuel kayo_compute_follow_sets_step (__k + 1) (.call_compute_follow_sets rules nullable firsts rounds follows) =
      tagOutcome kayo_compute_follow_setsOut.ret_compute_follow_sets (KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) kayo_compute_follow_setsOut.ret_compute_follow_sets

theorem compute_follow_sets_succ (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    __kayo_fn_compute_follow_sets_fuel (__k + 1) rules nullable firsts rounds follows = KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) := by
  unfold __kayo_fn_compute_follow_sets_fuel
  rw [compute_follow_sets_raw_succ]
  cases KayoProg.run (__kayo_body_compute_follow_sets rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) <;> rfl

theorem compute_follow_sets_dispatch (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    runFuel kayo_compute_follow_sets_step __k (.call_compute_follow_sets rules nullable firsts rounds follows) = tagOutcome kayo_compute_follow_setsOut.ret_compute_follow_sets (__kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows) := by
  cases __k with
  | zero => rfl
  | succ k => rw [compute_follow_sets_raw_succ, compute_follow_sets_succ]

theorem compute_follow_sets_return_tag (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) (__out : kayo_compute_follow_setsOut)
    (__h : runFuel kayo_compute_follow_sets_step __k (.call_compute_follow_sets rules nullable firsts rounds follows) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (List String))), __out = .ret_compute_follow_sets __v ∧ __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows = .ok __v := by
  rw [compute_follow_sets_dispatch] at __h
  cases __r : __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem compute_follow_sets_request_eval {ε : Type} (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    KayoProg.eval (__kayo_req_compute_follow_sets (ε := ε) rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) =
      match __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_compute_follow_sets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, compute_follow_sets_dispatch]
  cases __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rfl

theorem compute_follow_sets_request_run (__k : Nat) (rules : (List CfgRule)) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (rounds : UInt64) (follows : (KayoMap String (List String))) :
    KayoProg.run (__kayo_req_compute_follow_sets (ε := Empty) rules nullable firsts rounds follows) (runFuel kayo_compute_follow_sets_step __k) = __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows := by
  unfold KayoProg.run
  rw [compute_follow_sets_request_eval]
  cases __kayo_fn_compute_follow_sets_fuel __k rules nullable firsts rounds follows <;> rfl


theorem fw_ctz_loop_zero (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel 0 a = .timeout := rfl

theorem fw_ctz_loop_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step (__k + 1) (.call_fw_ctz_loop a) =
      tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) kayo_fw_ctz_loopOut.ret_fw_ctz_loop

theorem fw_ctz_loop_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) := by
  unfold __kayo_fn_fw_ctz_loop_fuel
  rw [fw_ctz_loop_raw_succ]
  cases KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) <;> rfl

theorem fw_ctz_loop_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (__kayo_fn_fw_ctz_loop_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_ctz_loop_raw_succ, fw_ctz_loop_succ]

theorem fw_ctz_loop_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_ctz_loopOut)
    (__h : runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_ctz_loop __v ∧ __kayo_fn_fw_ctz_loop_fuel __k a = .ok __v := by
  rw [fw_ctz_loop_dispatch] at __h
  cases __r : __kayo_fn_fw_ctz_loop_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_ctz_loop_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_ctz_loop (ε := ε) a) (runFuel kayo_fw_ctz_loop_step __k) =
      match __kayo_fn_fw_ctz_loop_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_ctz_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_ctz_loop_dispatch]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl

theorem fw_ctz_loop_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_ctz_loop (ε := Empty) a) (runFuel kayo_fw_ctz_loop_step __k) = __kayo_fn_fw_ctz_loop_fuel __k a := by
  unfold KayoProg.run
  rw [fw_ctz_loop_request_eval]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl


end KayoSpec
