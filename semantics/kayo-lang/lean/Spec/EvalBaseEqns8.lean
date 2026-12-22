module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem re_parse_class_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    __kayo_fn_re_parse_class_loop_fuel 0 pat idx len first neg acc has_non_ascii mb_atoms neg_mb = .timeout := rfl

theorem re_parse_class_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    runFuel kayo_re_parse_class_loop_step (__k + 1) (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) =
      tagOutcome kayo_re_parse_class_loopOut.ret_re_parse_class_loop (KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) kayo_re_parse_class_loopOut.ret_re_parse_class_loop

theorem re_parse_class_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    __kayo_fn_re_parse_class_loop_fuel (__k + 1) pat idx len first neg acc has_non_ascii mb_atoms neg_mb = KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) := by
  unfold __kayo_fn_re_parse_class_loop_fuel
  rw [re_parse_class_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) <;> rfl

theorem re_parse_class_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    runFuel kayo_re_parse_class_loop_step __k (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) = tagOutcome kayo_re_parse_class_loopOut.ret_re_parse_class_loop (__kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_class_loop_raw_succ, re_parse_class_loop_succ]

theorem re_parse_class_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) (__out : kayo_re_parse_class_loopOut)
    (__h : runFuel kayo_re_parse_class_loop_step __k (.call_re_parse_class_loop pat idx len first neg acc has_non_ascii mb_atoms neg_mb) = .ok __out) :
    ∃ __v : (Option ((List (UInt8 × UInt8)) × (Bool × ((List Re) × ((List (List UInt8)) × UInt64))))), __out = .ret_re_parse_class_loop __v ∧ __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb = .ok __v := by
  rw [re_parse_class_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_class_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    KayoProg.eval (__kayo_req_re_parse_class_loop (ε := ε) pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) =
      match __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_class_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_class_loop_dispatch]
  cases __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb <;> rfl

theorem re_parse_class_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (first : Bool) (neg : Bool) (acc : (List (UInt8 × UInt8))) (has_non_ascii : Bool) (mb_atoms : (List Re)) (neg_mb : (List (List UInt8))) :
    KayoProg.run (__kayo_req_re_parse_class_loop (ε := Empty) pat idx len first neg acc has_non_ascii mb_atoms neg_mb) (runFuel kayo_re_parse_class_loop_step __k) = __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb := by
  unfold KayoProg.run
  rw [re_parse_class_loop_request_eval]
  cases __kayo_fn_re_parse_class_loop_fuel __k pat idx len first neg acc has_non_ascii mb_atoms neg_mb <;> rfl


theorem re_parse_flags_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    __kayo_fn_re_parse_flags_loop_fuel 0 pat idx len neg saw_any saw_after_neg ci dot_nl = .timeout := rfl

theorem re_parse_flags_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    runFuel kayo_re_parse_flags_loop_step (__k + 1) (.call_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) =
      tagOutcome kayo_re_parse_flags_loopOut.ret_re_parse_flags_loop (KayoProg.run (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) kayo_re_parse_flags_loopOut.ret_re_parse_flags_loop

theorem re_parse_flags_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    __kayo_fn_re_parse_flags_loop_fuel (__k + 1) pat idx len neg saw_any saw_after_neg ci dot_nl = KayoProg.run (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) := by
  unfold __kayo_fn_re_parse_flags_loop_fuel
  rw [re_parse_flags_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) <;> rfl

theorem re_parse_flags_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    runFuel kayo_re_parse_flags_loop_step __k (.call_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) = tagOutcome kayo_re_parse_flags_loopOut.ret_re_parse_flags_loop (__kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_flags_loop_raw_succ, re_parse_flags_loop_succ]

theorem re_parse_flags_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) (__out : kayo_re_parse_flags_loopOut)
    (__h : runFuel kayo_re_parse_flags_loop_step __k (.call_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) = .ok __out) :
    ∃ __v : (Option ReGroupHeader), __out = .ret_re_parse_flags_loop __v ∧ __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl = .ok __v := by
  rw [re_parse_flags_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_flags_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    KayoProg.eval (__kayo_req_re_parse_flags_loop (ε := ε) pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) =
      match __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_flags_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_flags_loop_dispatch]
  cases __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl <;> rfl

theorem re_parse_flags_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    KayoProg.run (__kayo_req_re_parse_flags_loop (ε := Empty) pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) = __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl := by
  unfold KayoProg.run
  rw [re_parse_flags_loop_request_eval]
  cases __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl <;> rfl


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


end KayoSpec
