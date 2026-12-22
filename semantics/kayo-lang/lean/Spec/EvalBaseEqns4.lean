module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem re_repeat_exact_zero (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_exact_fuel 0 a n = .timeout := rfl

theorem re_repeat_exact_raw_succ (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_exact_step (__k + 1) (.call_re_repeat_exact a n) =
      tagOutcome kayo_re_repeat_exactOut.ret_re_repeat_exact (KayoProg.run (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k) kayo_re_repeat_exactOut.ret_re_repeat_exact

theorem re_repeat_exact_succ (__k : Nat) (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_exact_fuel (__k + 1) a n = KayoProg.run (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k) := by
  unfold __kayo_fn_re_repeat_exact_fuel
  rw [re_repeat_exact_raw_succ]
  cases KayoProg.run (__kayo_body_re_repeat_exact a n) (runFuel kayo_re_repeat_exact_step __k) <;> rfl

theorem re_repeat_exact_dispatch (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_exact_step __k (.call_re_repeat_exact a n) = tagOutcome kayo_re_repeat_exactOut.ret_re_repeat_exact (__kayo_fn_re_repeat_exact_fuel __k a n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_repeat_exact_raw_succ, re_repeat_exact_succ]

theorem re_repeat_exact_return_tag (__k : Nat) (a : Re) (n : UInt64) (__out : kayo_re_repeat_exactOut)
    (__h : runFuel kayo_re_repeat_exact_step __k (.call_re_repeat_exact a n) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_repeat_exact __v ∧ __kayo_fn_re_repeat_exact_fuel __k a n = .ok __v := by
  rw [re_repeat_exact_dispatch] at __h
  cases __r : __kayo_fn_re_repeat_exact_fuel __k a n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_repeat_exact_request_eval {ε : Type} (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.eval (__kayo_req_re_repeat_exact (ε := ε) a n) (runFuel kayo_re_repeat_exact_step __k) =
      match __kayo_fn_re_repeat_exact_fuel __k a n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_repeat_exact KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_repeat_exact_dispatch]
  cases __kayo_fn_re_repeat_exact_fuel __k a n <;> rfl

theorem re_repeat_exact_request_run (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.run (__kayo_req_re_repeat_exact (ε := Empty) a n) (runFuel kayo_re_repeat_exact_step __k) = __kayo_fn_re_repeat_exact_fuel __k a n := by
  unfold KayoProg.run
  rw [re_repeat_exact_request_eval]
  cases __kayo_fn_re_repeat_exact_fuel __k a n <;> rfl


theorem re_repeat_opt_zero (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_opt_fuel 0 a n = .timeout := rfl

theorem re_repeat_opt_raw_succ (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_opt_step (__k + 1) (.call_re_repeat_opt a n) =
      tagOutcome kayo_re_repeat_optOut.ret_re_repeat_opt (KayoProg.run (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k) kayo_re_repeat_optOut.ret_re_repeat_opt

theorem re_repeat_opt_succ (__k : Nat) (a : Re) (n : UInt64) :
    __kayo_fn_re_repeat_opt_fuel (__k + 1) a n = KayoProg.run (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k) := by
  unfold __kayo_fn_re_repeat_opt_fuel
  rw [re_repeat_opt_raw_succ]
  cases KayoProg.run (__kayo_body_re_repeat_opt a n) (runFuel kayo_re_repeat_opt_step __k) <;> rfl

theorem re_repeat_opt_dispatch (__k : Nat) (a : Re) (n : UInt64) :
    runFuel kayo_re_repeat_opt_step __k (.call_re_repeat_opt a n) = tagOutcome kayo_re_repeat_optOut.ret_re_repeat_opt (__kayo_fn_re_repeat_opt_fuel __k a n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_repeat_opt_raw_succ, re_repeat_opt_succ]

theorem re_repeat_opt_return_tag (__k : Nat) (a : Re) (n : UInt64) (__out : kayo_re_repeat_optOut)
    (__h : runFuel kayo_re_repeat_opt_step __k (.call_re_repeat_opt a n) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_repeat_opt __v ∧ __kayo_fn_re_repeat_opt_fuel __k a n = .ok __v := by
  rw [re_repeat_opt_dispatch] at __h
  cases __r : __kayo_fn_re_repeat_opt_fuel __k a n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_repeat_opt_request_eval {ε : Type} (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.eval (__kayo_req_re_repeat_opt (ε := ε) a n) (runFuel kayo_re_repeat_opt_step __k) =
      match __kayo_fn_re_repeat_opt_fuel __k a n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_repeat_opt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_repeat_opt_dispatch]
  cases __kayo_fn_re_repeat_opt_fuel __k a n <;> rfl

theorem re_repeat_opt_request_run (__k : Nat) (a : Re) (n : UInt64) :
    KayoProg.run (__kayo_req_re_repeat_opt (ε := Empty) a n) (runFuel kayo_re_repeat_opt_step __k) = __kayo_fn_re_repeat_opt_fuel __k a n := by
  unfold KayoProg.run
  rw [re_repeat_opt_request_eval]
  cases __kayo_fn_re_repeat_opt_fuel __k a n <;> rfl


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
