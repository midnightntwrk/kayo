module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem re_balanced_alt_zero (xs : (List Re)) :
    __kayo_fn_re_balanced_alt_fuel 0 xs = .timeout := rfl

theorem re_balanced_alt_raw_succ (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_alt_step (__k + 1) (.call_re_balanced_alt xs) =
      tagOutcome kayo_re_balanced_altOut.ret_re_balanced_alt (KayoProg.run (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k) kayo_re_balanced_altOut.ret_re_balanced_alt

theorem re_balanced_alt_succ (__k : Nat) (xs : (List Re)) :
    __kayo_fn_re_balanced_alt_fuel (__k + 1) xs = KayoProg.run (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k) := by
  unfold __kayo_fn_re_balanced_alt_fuel
  rw [re_balanced_alt_raw_succ]
  cases KayoProg.run (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k) <;> rfl

theorem re_balanced_alt_dispatch (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_alt_step __k (.call_re_balanced_alt xs) = tagOutcome kayo_re_balanced_altOut.ret_re_balanced_alt (__kayo_fn_re_balanced_alt_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_balanced_alt_raw_succ, re_balanced_alt_succ]

theorem re_balanced_alt_return_tag (__k : Nat) (xs : (List Re)) (__out : kayo_re_balanced_altOut)
    (__h : runFuel kayo_re_balanced_alt_step __k (.call_re_balanced_alt xs) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_balanced_alt __v ∧ __kayo_fn_re_balanced_alt_fuel __k xs = .ok __v := by
  rw [re_balanced_alt_dispatch] at __h
  cases __r : __kayo_fn_re_balanced_alt_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_balanced_alt_request_eval {ε : Type} (__k : Nat) (xs : (List Re)) :
    KayoProg.eval (__kayo_req_re_balanced_alt (ε := ε) xs) (runFuel kayo_re_balanced_alt_step __k) =
      match __kayo_fn_re_balanced_alt_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_balanced_alt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_balanced_alt_dispatch]
  cases __kayo_fn_re_balanced_alt_fuel __k xs <;> rfl

theorem re_balanced_alt_request_run (__k : Nat) (xs : (List Re)) :
    KayoProg.run (__kayo_req_re_balanced_alt (ε := Empty) xs) (runFuel kayo_re_balanced_alt_step __k) = __kayo_fn_re_balanced_alt_fuel __k xs := by
  unfold KayoProg.run
  rw [re_balanced_alt_request_eval]
  cases __kayo_fn_re_balanced_alt_fuel __k xs <;> rfl


theorem re_balanced_seq_zero (xs : (List Re)) :
    __kayo_fn_re_balanced_seq_fuel 0 xs = .timeout := rfl

theorem re_balanced_seq_raw_succ (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_seq_step (__k + 1) (.call_re_balanced_seq xs) =
      tagOutcome kayo_re_balanced_seqOut.ret_re_balanced_seq (KayoProg.run (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k) kayo_re_balanced_seqOut.ret_re_balanced_seq

theorem re_balanced_seq_succ (__k : Nat) (xs : (List Re)) :
    __kayo_fn_re_balanced_seq_fuel (__k + 1) xs = KayoProg.run (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k) := by
  unfold __kayo_fn_re_balanced_seq_fuel
  rw [re_balanced_seq_raw_succ]
  cases KayoProg.run (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k) <;> rfl

theorem re_balanced_seq_dispatch (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_seq_step __k (.call_re_balanced_seq xs) = tagOutcome kayo_re_balanced_seqOut.ret_re_balanced_seq (__kayo_fn_re_balanced_seq_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_balanced_seq_raw_succ, re_balanced_seq_succ]

theorem re_balanced_seq_return_tag (__k : Nat) (xs : (List Re)) (__out : kayo_re_balanced_seqOut)
    (__h : runFuel kayo_re_balanced_seq_step __k (.call_re_balanced_seq xs) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_balanced_seq __v ∧ __kayo_fn_re_balanced_seq_fuel __k xs = .ok __v := by
  rw [re_balanced_seq_dispatch] at __h
  cases __r : __kayo_fn_re_balanced_seq_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_balanced_seq_request_eval {ε : Type} (__k : Nat) (xs : (List Re)) :
    KayoProg.eval (__kayo_req_re_balanced_seq (ε := ε) xs) (runFuel kayo_re_balanced_seq_step __k) =
      match __kayo_fn_re_balanced_seq_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_balanced_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_balanced_seq_dispatch]
  cases __kayo_fn_re_balanced_seq_fuel __k xs <;> rfl

theorem re_balanced_seq_request_run (__k : Nat) (xs : (List Re)) :
    KayoProg.run (__kayo_req_re_balanced_seq (ε := Empty) xs) (runFuel kayo_re_balanced_seq_step __k) = __kayo_fn_re_balanced_seq_fuel __k xs := by
  unfold KayoProg.run
  rw [re_balanced_seq_request_eval]
  cases __kayo_fn_re_balanced_seq_fuel __k xs <;> rfl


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


end KayoSpec
