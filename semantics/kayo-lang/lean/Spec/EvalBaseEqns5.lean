module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem re_skip_named_group_zero (pat : String) (idx : UInt64) (len : UInt64) (saw : Bool) :
    __kayo_fn_re_skip_named_group_fuel 0 pat idx len saw = .timeout := rfl

theorem re_skip_named_group_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (saw : Bool) :
    runFuel kayo_re_skip_named_group_step (__k + 1) (.call_re_skip_named_group pat idx len saw) =
      tagOutcome kayo_re_skip_named_groupOut.ret_re_skip_named_group (KayoProg.run (__kayo_body_re_skip_named_group pat idx len saw) (runFuel kayo_re_skip_named_group_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_skip_named_group pat idx len saw) (runFuel kayo_re_skip_named_group_step __k) kayo_re_skip_named_groupOut.ret_re_skip_named_group

theorem re_skip_named_group_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (saw : Bool) :
    __kayo_fn_re_skip_named_group_fuel (__k + 1) pat idx len saw = KayoProg.run (__kayo_body_re_skip_named_group pat idx len saw) (runFuel kayo_re_skip_named_group_step __k) := by
  unfold __kayo_fn_re_skip_named_group_fuel
  rw [re_skip_named_group_raw_succ]
  cases KayoProg.run (__kayo_body_re_skip_named_group pat idx len saw) (runFuel kayo_re_skip_named_group_step __k) <;> rfl

theorem re_skip_named_group_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (saw : Bool) :
    runFuel kayo_re_skip_named_group_step __k (.call_re_skip_named_group pat idx len saw) = tagOutcome kayo_re_skip_named_groupOut.ret_re_skip_named_group (__kayo_fn_re_skip_named_group_fuel __k pat idx len saw) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_skip_named_group_raw_succ, re_skip_named_group_succ]

theorem re_skip_named_group_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (saw : Bool) (__out : kayo_re_skip_named_groupOut)
    (__h : runFuel kayo_re_skip_named_group_step __k (.call_re_skip_named_group pat idx len saw) = .ok __out) :
    ∃ __v : (Option UInt64), __out = .ret_re_skip_named_group __v ∧ __kayo_fn_re_skip_named_group_fuel __k pat idx len saw = .ok __v := by
  rw [re_skip_named_group_dispatch] at __h
  cases __r : __kayo_fn_re_skip_named_group_fuel __k pat idx len saw <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_skip_named_group_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (saw : Bool) :
    KayoProg.eval (__kayo_req_re_skip_named_group (ε := ε) pat idx len saw) (runFuel kayo_re_skip_named_group_step __k) =
      match __kayo_fn_re_skip_named_group_fuel __k pat idx len saw with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_skip_named_group KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_skip_named_group_dispatch]
  cases __kayo_fn_re_skip_named_group_fuel __k pat idx len saw <;> rfl

theorem re_skip_named_group_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (saw : Bool) :
    KayoProg.run (__kayo_req_re_skip_named_group (ε := Empty) pat idx len saw) (runFuel kayo_re_skip_named_group_step __k) = __kayo_fn_re_skip_named_group_fuel __k pat idx len saw := by
  unfold KayoProg.run
  rw [re_skip_named_group_request_eval]
  cases __kayo_fn_re_skip_named_group_fuel __k pat idx len saw <;> rfl


theorem re_parse_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (ci : Bool) (dot_nl : Bool) (stack : (List ((List Re) × ((Option Re) × (Bool × Bool))))) :
    __kayo_fn_re_parse_loop_fuel 0 pat idx len alts «prefix» last ci dot_nl stack = .timeout := rfl

theorem re_parse_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (ci : Bool) (dot_nl : Bool) (stack : (List ((List Re) × ((Option Re) × (Bool × Bool))))) :
    runFuel kayo_re_parse_loop_step (__k + 1) (.call_re_parse_loop pat idx len alts «prefix» last ci dot_nl stack) =
      tagOutcome kayo_re_parse_loopOut.ret_re_parse_loop (KayoProg.run (__kayo_body_re_parse_loop pat idx len alts «prefix» last ci dot_nl stack) (runFuel kayo_re_parse_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_loop pat idx len alts «prefix» last ci dot_nl stack) (runFuel kayo_re_parse_loop_step __k) kayo_re_parse_loopOut.ret_re_parse_loop

theorem re_parse_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (ci : Bool) (dot_nl : Bool) (stack : (List ((List Re) × ((Option Re) × (Bool × Bool))))) :
    __kayo_fn_re_parse_loop_fuel (__k + 1) pat idx len alts «prefix» last ci dot_nl stack = KayoProg.run (__kayo_body_re_parse_loop pat idx len alts «prefix» last ci dot_nl stack) (runFuel kayo_re_parse_loop_step __k) := by
  unfold __kayo_fn_re_parse_loop_fuel
  rw [re_parse_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_loop pat idx len alts «prefix» last ci dot_nl stack) (runFuel kayo_re_parse_loop_step __k) <;> rfl

theorem re_parse_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (ci : Bool) (dot_nl : Bool) (stack : (List ((List Re) × ((Option Re) × (Bool × Bool))))) :
    runFuel kayo_re_parse_loop_step __k (.call_re_parse_loop pat idx len alts «prefix» last ci dot_nl stack) = tagOutcome kayo_re_parse_loopOut.ret_re_parse_loop (__kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last ci dot_nl stack) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_loop_raw_succ, re_parse_loop_succ]

theorem re_parse_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (ci : Bool) (dot_nl : Bool) (stack : (List ((List Re) × ((Option Re) × (Bool × Bool))))) (__out : kayo_re_parse_loopOut)
    (__h : runFuel kayo_re_parse_loop_step __k (.call_re_parse_loop pat idx len alts «prefix» last ci dot_nl stack) = .ok __out) :
    ∃ __v : (Option Re), __out = .ret_re_parse_loop __v ∧ __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last ci dot_nl stack = .ok __v := by
  rw [re_parse_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last ci dot_nl stack <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (ci : Bool) (dot_nl : Bool) (stack : (List ((List Re) × ((Option Re) × (Bool × Bool))))) :
    KayoProg.eval (__kayo_req_re_parse_loop (ε := ε) pat idx len alts «prefix» last ci dot_nl stack) (runFuel kayo_re_parse_loop_step __k) =
      match __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last ci dot_nl stack with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_loop_dispatch]
  cases __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last ci dot_nl stack <;> rfl

theorem re_parse_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (alts : (List Re)) («prefix» : (Option Re)) (last : (Option Re)) (ci : Bool) (dot_nl : Bool) (stack : (List ((List Re) × ((Option Re) × (Bool × Bool))))) :
    KayoProg.run (__kayo_req_re_parse_loop (ε := Empty) pat idx len alts «prefix» last ci dot_nl stack) (runFuel kayo_re_parse_loop_step __k) = __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last ci dot_nl stack := by
  unfold KayoProg.run
  rw [re_parse_loop_request_eval]
  cases __kayo_fn_re_parse_loop_fuel __k pat idx len alts «prefix» last ci dot_nl stack <;> rfl


theorem re_step_bytes_zero (rs : (List Re)) (has_wb : Bool) (prev_non_ascii : Bool) (prev_w : Bool) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_re_step_bytes_fuel 0 rs has_wb prev_non_ascii prev_w s idx len = .timeout := rfl

theorem re_step_bytes_raw_succ (__k : Nat) (rs : (List Re)) (has_wb : Bool) (prev_non_ascii : Bool) (prev_w : Bool) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_re_step_bytes_step (__k + 1) (.call_re_step_bytes rs has_wb prev_non_ascii prev_w s idx len) =
      tagOutcome kayo_re_step_bytesOut.ret_re_step_bytes (KayoProg.run (__kayo_body_re_step_bytes rs has_wb prev_non_ascii prev_w s idx len) (runFuel kayo_re_step_bytes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_step_bytes rs has_wb prev_non_ascii prev_w s idx len) (runFuel kayo_re_step_bytes_step __k) kayo_re_step_bytesOut.ret_re_step_bytes

theorem re_step_bytes_succ (__k : Nat) (rs : (List Re)) (has_wb : Bool) (prev_non_ascii : Bool) (prev_w : Bool) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_re_step_bytes_fuel (__k + 1) rs has_wb prev_non_ascii prev_w s idx len = KayoProg.run (__kayo_body_re_step_bytes rs has_wb prev_non_ascii prev_w s idx len) (runFuel kayo_re_step_bytes_step __k) := by
  unfold __kayo_fn_re_step_bytes_fuel
  rw [re_step_bytes_raw_succ]
  cases KayoProg.run (__kayo_body_re_step_bytes rs has_wb prev_non_ascii prev_w s idx len) (runFuel kayo_re_step_bytes_step __k) <;> rfl

theorem re_step_bytes_dispatch (__k : Nat) (rs : (List Re)) (has_wb : Bool) (prev_non_ascii : Bool) (prev_w : Bool) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_re_step_bytes_step __k (.call_re_step_bytes rs has_wb prev_non_ascii prev_w s idx len) = tagOutcome kayo_re_step_bytesOut.ret_re_step_bytes (__kayo_fn_re_step_bytes_fuel __k rs has_wb prev_non_ascii prev_w s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_step_bytes_raw_succ, re_step_bytes_succ]

theorem re_step_bytes_return_tag (__k : Nat) (rs : (List Re)) (has_wb : Bool) (prev_non_ascii : Bool) (prev_w : Bool) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_re_step_bytesOut)
    (__h : runFuel kayo_re_step_bytes_step __k (.call_re_step_bytes rs has_wb prev_non_ascii prev_w s idx len) = .ok __out) :
    ∃ __v : Bool, __out = .ret_re_step_bytes __v ∧ __kayo_fn_re_step_bytes_fuel __k rs has_wb prev_non_ascii prev_w s idx len = .ok __v := by
  rw [re_step_bytes_dispatch] at __h
  cases __r : __kayo_fn_re_step_bytes_fuel __k rs has_wb prev_non_ascii prev_w s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_step_bytes_request_eval {ε : Type} (__k : Nat) (rs : (List Re)) (has_wb : Bool) (prev_non_ascii : Bool) (prev_w : Bool) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_re_step_bytes (ε := ε) rs has_wb prev_non_ascii prev_w s idx len) (runFuel kayo_re_step_bytes_step __k) =
      match __kayo_fn_re_step_bytes_fuel __k rs has_wb prev_non_ascii prev_w s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_step_bytes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_step_bytes_dispatch]
  cases __kayo_fn_re_step_bytes_fuel __k rs has_wb prev_non_ascii prev_w s idx len <;> rfl

theorem re_step_bytes_request_run (__k : Nat) (rs : (List Re)) (has_wb : Bool) (prev_non_ascii : Bool) (prev_w : Bool) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_re_step_bytes (ε := Empty) rs has_wb prev_non_ascii prev_w s idx len) (runFuel kayo_re_step_bytes_step __k) = __kayo_fn_re_step_bytes_fuel __k rs has_wb prev_non_ascii prev_w s idx len := by
  unfold KayoProg.run
  rw [re_step_bytes_request_eval]
  cases __kayo_fn_re_step_bytes_fuel __k rs has_wb prev_non_ascii prev_w s idx len <;> rfl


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


end KayoSpec
