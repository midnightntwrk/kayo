module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem instantiate_pat_list_zero (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_list_fuel 0 ps env w = .timeout := rfl

theorem instantiate_pat_list_raw_succ (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step (__k + 1) (.call_instantiate_pat_list ps env w) =
      tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat_list (KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k) kayo_instantiate_pat_listOut.ret_instantiate_pat_list

theorem instantiate_pat_list_succ (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_list_fuel (__k + 1) ps env w = KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k) := by
  unfold __kayo_fn_instantiate_pat_list_fuel
  rw [instantiate_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_pat_list_step __k) <;> rfl

theorem instantiate_pat_list_dispatch (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat_list ps env w) = tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat_list (__kayo_fn_instantiate_pat_list_fuel __k ps env w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_pat_list_raw_succ, instantiate_pat_list_succ]

theorem instantiate_pat_list_return_tag (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) (__out : kayo_instantiate_pat_listOut)
    (__h : runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat_list ps env w) = .ok __out) :
    ∃ __v : (Option (List KVal)), __out = .ret_instantiate_pat_list __v ∧ __kayo_fn_instantiate_pat_list_fuel __k ps env w = .ok __v := by
  rw [instantiate_pat_list_dispatch] at __h
  cases __r : __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_pat_list_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.eval (__kayo_req_instantiate_pat_list (ε := ε) ps env w) (runFuel kayo_instantiate_pat_list_step __k) =
      match __kayo_fn_instantiate_pat_list_fuel __k ps env w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_pat_list_dispatch]
  cases __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rfl

theorem instantiate_pat_list_request_run (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.run (__kayo_req_instantiate_pat_list (ε := Empty) ps env w) (runFuel kayo_instantiate_pat_list_step __k) = __kayo_fn_instantiate_pat_list_fuel __k ps env w := by
  unfold KayoProg.run
  rw [instantiate_pat_list_request_eval]
  cases __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rfl


theorem instantiate_field_pats_zero (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    __kayo_fn_instantiate_field_pats_fuel 0 fps env w acc = .timeout := rfl

theorem instantiate_field_pats_raw_succ (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    runFuel kayo_instantiate_pat_list_step (__k + 1) (.call_instantiate_field_pats fps env w acc) =
      tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_field_pats (KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) kayo_instantiate_pat_listOut.ret_instantiate_field_pats

theorem instantiate_field_pats_succ (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    __kayo_fn_instantiate_field_pats_fuel (__k + 1) fps env w acc = KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) := by
  unfold __kayo_fn_instantiate_field_pats_fuel
  rw [instantiate_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) <;> rfl

theorem instantiate_field_pats_dispatch (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_field_pats fps env w acc) = tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_field_pats (__kayo_fn_instantiate_field_pats_fuel __k fps env w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_field_pats_raw_succ, instantiate_field_pats_succ]

theorem instantiate_field_pats_return_tag (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) (__out : kayo_instantiate_pat_listOut)
    (__h : runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_field_pats fps env w acc) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_instantiate_field_pats __v ∧ __kayo_fn_instantiate_field_pats_fuel __k fps env w acc = .ok __v := by
  rw [instantiate_field_pats_dispatch] at __h
  cases __r : __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_field_pats_request_eval {ε : Type} (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_instantiate_field_pats (ε := ε) fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) =
      match __kayo_fn_instantiate_field_pats_fuel __k fps env w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_field_pats_dispatch]
  cases __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rfl

theorem instantiate_field_pats_request_run (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_instantiate_field_pats (ε := Empty) fps env w acc) (runFuel kayo_instantiate_pat_list_step __k) = __kayo_fn_instantiate_field_pats_fuel __k fps env w acc := by
  unfold KayoProg.run
  rw [instantiate_field_pats_request_eval]
  cases __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rfl


theorem instantiate_pat_zero (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_fuel 0 pat env w = .timeout := rfl

theorem instantiate_pat_raw_succ (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step (__k + 1) (.call_instantiate_pat pat env w) =
      tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat (KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k) kayo_instantiate_pat_listOut.ret_instantiate_pat

theorem instantiate_pat_succ (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_fuel (__k + 1) pat env w = KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k) := by
  unfold __kayo_fn_instantiate_pat_fuel
  rw [instantiate_pat_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_pat_list_step __k) <;> rfl

theorem instantiate_pat_dispatch (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat pat env w) = tagOutcome kayo_instantiate_pat_listOut.ret_instantiate_pat (__kayo_fn_instantiate_pat_fuel __k pat env w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_pat_raw_succ, instantiate_pat_succ]

theorem instantiate_pat_return_tag (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) (__out : kayo_instantiate_pat_listOut)
    (__h : runFuel kayo_instantiate_pat_list_step __k (.call_instantiate_pat pat env w) = .ok __out) :
    ∃ __v : (Option KVal), __out = .ret_instantiate_pat __v ∧ __kayo_fn_instantiate_pat_fuel __k pat env w = .ok __v := by
  rw [instantiate_pat_dispatch] at __h
  cases __r : __kayo_fn_instantiate_pat_fuel __k pat env w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.eval (__kayo_req_instantiate_pat (ε := ε) pat env w) (runFuel kayo_instantiate_pat_list_step __k) =
      match __kayo_fn_instantiate_pat_fuel __k pat env w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_pat_dispatch]
  cases __kayo_fn_instantiate_pat_fuel __k pat env w <;> rfl

theorem instantiate_pat_request_run (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.run (__kayo_req_instantiate_pat (ε := Empty) pat env w) (runFuel kayo_instantiate_pat_list_step __k) = __kayo_fn_instantiate_pat_fuel __k pat env w := by
  unfold KayoProg.run
  rw [instantiate_pat_request_eval]
  cases __kayo_fn_instantiate_pat_fuel __k pat env w <;> rfl


theorem check_all_ident_chars_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_check_all_ident_chars_fuel 0 s idx len = .timeout := rfl

theorem check_all_ident_chars_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_check_all_ident_chars_step (__k + 1) (.call_check_all_ident_chars s idx len) =
      tagOutcome kayo_check_all_ident_charsOut.ret_check_all_ident_chars (KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) kayo_check_all_ident_charsOut.ret_check_all_ident_chars

theorem check_all_ident_chars_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_check_all_ident_chars_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) := by
  unfold __kayo_fn_check_all_ident_chars_fuel
  rw [check_all_ident_chars_raw_succ]
  cases KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) <;> rfl

theorem check_all_ident_chars_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_check_all_ident_chars_step __k (.call_check_all_ident_chars s idx len) = tagOutcome kayo_check_all_ident_charsOut.ret_check_all_ident_chars (__kayo_fn_check_all_ident_chars_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_all_ident_chars_raw_succ, check_all_ident_chars_succ]

theorem check_all_ident_chars_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_check_all_ident_charsOut)
    (__h : runFuel kayo_check_all_ident_chars_step __k (.call_check_all_ident_chars s idx len) = .ok __out) :
    ∃ __v : Bool, __out = .ret_check_all_ident_chars __v ∧ __kayo_fn_check_all_ident_chars_fuel __k s idx len = .ok __v := by
  rw [check_all_ident_chars_dispatch] at __h
  cases __r : __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_all_ident_chars_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_check_all_ident_chars (ε := ε) s idx len) (runFuel kayo_check_all_ident_chars_step __k) =
      match __kayo_fn_check_all_ident_chars_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_all_ident_chars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_all_ident_chars_dispatch]
  cases __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rfl

theorem check_all_ident_chars_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_check_all_ident_chars (ε := Empty) s idx len) (runFuel kayo_check_all_ident_chars_step __k) = __kayo_fn_check_all_ident_chars_fuel __k s idx len := by
  unfold KayoProg.run
  rw [check_all_ident_chars_request_eval]
  cases __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rfl


theorem parse_dec_str_loop_zero (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel 0 s idx len radix acc saw_digit = .timeout := rfl

theorem parse_dec_str_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step (__k + 1) (.call_parse_dec_str_loop s idx len radix acc saw_digit) =
      tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop

theorem parse_dec_str_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel (__k + 1) s idx len radix acc saw_digit = KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) := by
  unfold __kayo_fn_parse_dec_str_loop_fuel
  rw [parse_dec_str_loop_raw_succ]
  cases KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) <;> rfl

theorem parse_dec_str_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (__kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_dec_str_loop_raw_succ, parse_dec_str_loop_succ]

theorem parse_dec_str_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) (__out : kayo_parse_dec_str_loopOut)
    (__h : runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_parse_dec_str_loop __v ∧ __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit = .ok __v := by
  rw [parse_dec_str_loop_dispatch] at __h
  cases __r : __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_dec_str_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.eval (__kayo_req_parse_dec_str_loop (ε := ε) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) =
      match __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_dec_str_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_dec_str_loop_dispatch]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl

theorem parse_dec_str_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.run (__kayo_req_parse_dec_str_loop (ε := Empty) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) = __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit := by
  unfold KayoProg.run
  rw [parse_dec_str_loop_request_eval]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl


end KayoSpec
