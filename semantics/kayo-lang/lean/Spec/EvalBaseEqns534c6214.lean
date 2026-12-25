module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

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


theorem same_config_zero (m1 : String) (t1 : (KayoMap String KVal)) (s1 : KVal) (m2 : String) (t2 : (KayoMap String KVal)) (s2 : KVal) :
    __kayo_fn_same_config_fuel 0 m1 t1 s1 m2 t2 s2 = .timeout := rfl

theorem same_config_raw_succ (__k : Nat) (m1 : String) (t1 : (KayoMap String KVal)) (s1 : KVal) (m2 : String) (t2 : (KayoMap String KVal)) (s2 : KVal) :
    runFuel kayo_same_config_step (__k + 1) (.call_same_config m1 t1 s1 m2 t2 s2) =
      tagOutcome kayo_same_configOut.ret_same_config (KayoProg.run (__kayo_body_same_config m1 t1 s1 m2 t2 s2) (runFuel kayo_same_config_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_same_config m1 t1 s1 m2 t2 s2) (runFuel kayo_same_config_step __k) kayo_same_configOut.ret_same_config

theorem same_config_succ (__k : Nat) (m1 : String) (t1 : (KayoMap String KVal)) (s1 : KVal) (m2 : String) (t2 : (KayoMap String KVal)) (s2 : KVal) :
    __kayo_fn_same_config_fuel (__k + 1) m1 t1 s1 m2 t2 s2 = KayoProg.run (__kayo_body_same_config m1 t1 s1 m2 t2 s2) (runFuel kayo_same_config_step __k) := by
  unfold __kayo_fn_same_config_fuel
  rw [same_config_raw_succ]
  cases KayoProg.run (__kayo_body_same_config m1 t1 s1 m2 t2 s2) (runFuel kayo_same_config_step __k) <;> rfl

theorem same_config_dispatch (__k : Nat) (m1 : String) (t1 : (KayoMap String KVal)) (s1 : KVal) (m2 : String) (t2 : (KayoMap String KVal)) (s2 : KVal) :
    runFuel kayo_same_config_step __k (.call_same_config m1 t1 s1 m2 t2 s2) = tagOutcome kayo_same_configOut.ret_same_config (__kayo_fn_same_config_fuel __k m1 t1 s1 m2 t2 s2) := by
  cases __k with
  | zero => rfl
  | succ k => rw [same_config_raw_succ, same_config_succ]

theorem same_config_return_tag (__k : Nat) (m1 : String) (t1 : (KayoMap String KVal)) (s1 : KVal) (m2 : String) (t2 : (KayoMap String KVal)) (s2 : KVal) (__out : kayo_same_configOut)
    (__h : runFuel kayo_same_config_step __k (.call_same_config m1 t1 s1 m2 t2 s2) = .ok __out) :
    ∃ __v : Bool, __out = .ret_same_config __v ∧ __kayo_fn_same_config_fuel __k m1 t1 s1 m2 t2 s2 = .ok __v := by
  rw [same_config_dispatch] at __h
  cases __r : __kayo_fn_same_config_fuel __k m1 t1 s1 m2 t2 s2 <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem same_config_request_eval {ε : Type} (__k : Nat) (m1 : String) (t1 : (KayoMap String KVal)) (s1 : KVal) (m2 : String) (t2 : (KayoMap String KVal)) (s2 : KVal) :
    KayoProg.eval (__kayo_req_same_config (ε := ε) m1 t1 s1 m2 t2 s2) (runFuel kayo_same_config_step __k) =
      match __kayo_fn_same_config_fuel __k m1 t1 s1 m2 t2 s2 with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_same_config KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, same_config_dispatch]
  cases __kayo_fn_same_config_fuel __k m1 t1 s1 m2 t2 s2 <;> rfl

theorem same_config_request_run (__k : Nat) (m1 : String) (t1 : (KayoMap String KVal)) (s1 : KVal) (m2 : String) (t2 : (KayoMap String KVal)) (s2 : KVal) :
    KayoProg.run (__kayo_req_same_config (ε := Empty) m1 t1 s1 m2 t2 s2) (runFuel kayo_same_config_step __k) = __kayo_fn_same_config_fuel __k m1 t1 s1 m2 t2 s2 := by
  unfold KayoProg.run
  rw [same_config_request_eval]
  cases __kayo_fn_same_config_fuel __k m1 t1 s1 m2 t2 s2 <;> rfl


theorem val_field_maps_eq_zero (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    __kayo_fn_val_field_maps_eq_fuel 0 es other = .timeout := rfl

theorem val_field_maps_eq_raw_succ (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    runFuel kayo_same_config_step (__k + 1) (.call_val_field_maps_eq es other) =
      tagOutcome kayo_same_configOut.ret_val_field_maps_eq (KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_same_config_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_val_field_maps_eq es other) (runFuel kayo_same_config_step __k) kayo_same_configOut.ret_val_field_maps_eq

theorem val_field_maps_eq_succ (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    __kayo_fn_val_field_maps_eq_fuel (__k + 1) es other = KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_same_config_step __k) := by
  unfold __kayo_fn_val_field_maps_eq_fuel
  rw [val_field_maps_eq_raw_succ]
  cases KayoProg.run (__kayo_body_val_field_maps_eq es other) (runFuel kayo_same_config_step __k) <;> rfl

theorem val_field_maps_eq_dispatch (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    runFuel kayo_same_config_step __k (.call_val_field_maps_eq es other) = tagOutcome kayo_same_configOut.ret_val_field_maps_eq (__kayo_fn_val_field_maps_eq_fuel __k es other) := by
  cases __k with
  | zero => rfl
  | succ k => rw [val_field_maps_eq_raw_succ, val_field_maps_eq_succ]

theorem val_field_maps_eq_return_tag (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) (__out : kayo_same_configOut)
    (__h : runFuel kayo_same_config_step __k (.call_val_field_maps_eq es other) = .ok __out) :
    ∃ __v : Bool, __out = .ret_val_field_maps_eq __v ∧ __kayo_fn_val_field_maps_eq_fuel __k es other = .ok __v := by
  rw [val_field_maps_eq_dispatch] at __h
  cases __r : __kayo_fn_val_field_maps_eq_fuel __k es other <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem val_field_maps_eq_request_eval {ε : Type} (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_val_field_maps_eq (ε := ε) es other) (runFuel kayo_same_config_step __k) =
      match __kayo_fn_val_field_maps_eq_fuel __k es other with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_val_field_maps_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, val_field_maps_eq_dispatch]
  cases __kayo_fn_val_field_maps_eq_fuel __k es other <;> rfl

theorem val_field_maps_eq_request_run (__k : Nat) (es : (List (String × KVal))) (other : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_val_field_maps_eq (ε := Empty) es other) (runFuel kayo_same_config_step __k) = __kayo_fn_val_field_maps_eq_fuel __k es other := by
  unfold KayoProg.run
  rw [val_field_maps_eq_request_eval]
  cases __kayo_fn_val_field_maps_eq_fuel __k es other <;> rfl


theorem val_lists_eq_zero (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_val_lists_eq_fuel 0 xs ys = .timeout := rfl

theorem val_lists_eq_raw_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_same_config_step (__k + 1) (.call_val_lists_eq xs ys) =
      tagOutcome kayo_same_configOut.ret_val_lists_eq (KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_same_config_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_val_lists_eq xs ys) (runFuel kayo_same_config_step __k) kayo_same_configOut.ret_val_lists_eq

theorem val_lists_eq_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_val_lists_eq_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_same_config_step __k) := by
  unfold __kayo_fn_val_lists_eq_fuel
  rw [val_lists_eq_raw_succ]
  cases KayoProg.run (__kayo_body_val_lists_eq xs ys) (runFuel kayo_same_config_step __k) <;> rfl

theorem val_lists_eq_dispatch (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_same_config_step __k (.call_val_lists_eq xs ys) = tagOutcome kayo_same_configOut.ret_val_lists_eq (__kayo_fn_val_lists_eq_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [val_lists_eq_raw_succ, val_lists_eq_succ]

theorem val_lists_eq_return_tag (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) (__out : kayo_same_configOut)
    (__h : runFuel kayo_same_config_step __k (.call_val_lists_eq xs ys) = .ok __out) :
    ∃ __v : Bool, __out = .ret_val_lists_eq __v ∧ __kayo_fn_val_lists_eq_fuel __k xs ys = .ok __v := by
  rw [val_lists_eq_dispatch] at __h
  cases __r : __kayo_fn_val_lists_eq_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem val_lists_eq_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.eval (__kayo_req_val_lists_eq (ε := ε) xs ys) (runFuel kayo_same_config_step __k) =
      match __kayo_fn_val_lists_eq_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_val_lists_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, val_lists_eq_dispatch]
  cases __kayo_fn_val_lists_eq_fuel __k xs ys <;> rfl

theorem val_lists_eq_request_run (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.run (__kayo_req_val_lists_eq (ε := Empty) xs ys) (runFuel kayo_same_config_step __k) = __kayo_fn_val_lists_eq_fuel __k xs ys := by
  unfold KayoProg.run
  rw [val_lists_eq_request_eval]
  cases __kayo_fn_val_lists_eq_fuel __k xs ys <;> rfl


theorem vals_eq_zero (a : KVal) (b : KVal) :
    __kayo_fn_vals_eq_fuel 0 a b = .timeout := rfl

theorem vals_eq_raw_succ (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_same_config_step (__k + 1) (.call_vals_eq a b) =
      tagOutcome kayo_same_configOut.ret_vals_eq (KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_same_config_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_vals_eq a b) (runFuel kayo_same_config_step __k) kayo_same_configOut.ret_vals_eq

theorem vals_eq_succ (__k : Nat) (a : KVal) (b : KVal) :
    __kayo_fn_vals_eq_fuel (__k + 1) a b = KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_same_config_step __k) := by
  unfold __kayo_fn_vals_eq_fuel
  rw [vals_eq_raw_succ]
  cases KayoProg.run (__kayo_body_vals_eq a b) (runFuel kayo_same_config_step __k) <;> rfl

theorem vals_eq_dispatch (__k : Nat) (a : KVal) (b : KVal) :
    runFuel kayo_same_config_step __k (.call_vals_eq a b) = tagOutcome kayo_same_configOut.ret_vals_eq (__kayo_fn_vals_eq_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [vals_eq_raw_succ, vals_eq_succ]

theorem vals_eq_return_tag (__k : Nat) (a : KVal) (b : KVal) (__out : kayo_same_configOut)
    (__h : runFuel kayo_same_config_step __k (.call_vals_eq a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_vals_eq __v ∧ __kayo_fn_vals_eq_fuel __k a b = .ok __v := by
  rw [vals_eq_dispatch] at __h
  cases __r : __kayo_fn_vals_eq_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem vals_eq_request_eval {ε : Type} (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.eval (__kayo_req_vals_eq (ε := ε) a b) (runFuel kayo_same_config_step __k) =
      match __kayo_fn_vals_eq_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_vals_eq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, vals_eq_dispatch]
  cases __kayo_fn_vals_eq_fuel __k a b <;> rfl

theorem vals_eq_request_run (__k : Nat) (a : KVal) (b : KVal) :
    KayoProg.run (__kayo_req_vals_eq (ε := Empty) a b) (runFuel kayo_same_config_step __k) = __kayo_fn_vals_eq_fuel __k a b := by
  unfold KayoProg.run
  rw [vals_eq_request_eval]
  cases __kayo_fn_vals_eq_fuel __k a b <;> rfl


end KayoSpec
