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


theorem instantiate_field_pats_zero (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    __kayo_fn_instantiate_field_pats_fuel 0 fps env w acc = .timeout := rfl

theorem instantiate_field_pats_raw_succ (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    runFuel kayo_instantiate_field_pats_step (__k + 1) (.call_instantiate_field_pats fps env w acc) =
      tagOutcome kayo_instantiate_field_patsOut.ret_instantiate_field_pats (KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_field_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_field_pats_step __k) kayo_instantiate_field_patsOut.ret_instantiate_field_pats

theorem instantiate_field_pats_succ (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    __kayo_fn_instantiate_field_pats_fuel (__k + 1) fps env w acc = KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_field_pats_step __k) := by
  unfold __kayo_fn_instantiate_field_pats_fuel
  rw [instantiate_field_pats_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_field_pats fps env w acc) (runFuel kayo_instantiate_field_pats_step __k) <;> rfl

theorem instantiate_field_pats_dispatch (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    runFuel kayo_instantiate_field_pats_step __k (.call_instantiate_field_pats fps env w acc) = tagOutcome kayo_instantiate_field_patsOut.ret_instantiate_field_pats (__kayo_fn_instantiate_field_pats_fuel __k fps env w acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_field_pats_raw_succ, instantiate_field_pats_succ]

theorem instantiate_field_pats_return_tag (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) (__out : kayo_instantiate_field_patsOut)
    (__h : runFuel kayo_instantiate_field_pats_step __k (.call_instantiate_field_pats fps env w acc) = .ok __out) :
    ∃ __v : (Option (KayoMap String KVal)), __out = .ret_instantiate_field_pats __v ∧ __kayo_fn_instantiate_field_pats_fuel __k fps env w acc = .ok __v := by
  rw [instantiate_field_pats_dispatch] at __h
  cases __r : __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_field_pats_request_eval {ε : Type} (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_instantiate_field_pats (ε := ε) fps env w acc) (runFuel kayo_instantiate_field_pats_step __k) =
      match __kayo_fn_instantiate_field_pats_fuel __k fps env w acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_field_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_field_pats_dispatch]
  cases __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rfl

theorem instantiate_field_pats_request_run (__k : Nat) (fps : (List KFieldPat)) (env : (KayoMap String KVal)) (w : KWidth) (acc : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_instantiate_field_pats (ε := Empty) fps env w acc) (runFuel kayo_instantiate_field_pats_step __k) = __kayo_fn_instantiate_field_pats_fuel __k fps env w acc := by
  unfold KayoProg.run
  rw [instantiate_field_pats_request_eval]
  cases __kayo_fn_instantiate_field_pats_fuel __k fps env w acc <;> rfl


theorem instantiate_pat_zero (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_fuel 0 pat env w = .timeout := rfl

theorem instantiate_pat_raw_succ (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_field_pats_step (__k + 1) (.call_instantiate_pat pat env w) =
      tagOutcome kayo_instantiate_field_patsOut.ret_instantiate_pat (KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_field_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_field_pats_step __k) kayo_instantiate_field_patsOut.ret_instantiate_pat

theorem instantiate_pat_succ (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_fuel (__k + 1) pat env w = KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_field_pats_step __k) := by
  unfold __kayo_fn_instantiate_pat_fuel
  rw [instantiate_pat_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_pat pat env w) (runFuel kayo_instantiate_field_pats_step __k) <;> rfl

theorem instantiate_pat_dispatch (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_field_pats_step __k (.call_instantiate_pat pat env w) = tagOutcome kayo_instantiate_field_patsOut.ret_instantiate_pat (__kayo_fn_instantiate_pat_fuel __k pat env w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_pat_raw_succ, instantiate_pat_succ]

theorem instantiate_pat_return_tag (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) (__out : kayo_instantiate_field_patsOut)
    (__h : runFuel kayo_instantiate_field_pats_step __k (.call_instantiate_pat pat env w) = .ok __out) :
    ∃ __v : (Option KVal), __out = .ret_instantiate_pat __v ∧ __kayo_fn_instantiate_pat_fuel __k pat env w = .ok __v := by
  rw [instantiate_pat_dispatch] at __h
  cases __r : __kayo_fn_instantiate_pat_fuel __k pat env w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.eval (__kayo_req_instantiate_pat (ε := ε) pat env w) (runFuel kayo_instantiate_field_pats_step __k) =
      match __kayo_fn_instantiate_pat_fuel __k pat env w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_pat_dispatch]
  cases __kayo_fn_instantiate_pat_fuel __k pat env w <;> rfl

theorem instantiate_pat_request_run (__k : Nat) (pat : KPat) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.run (__kayo_req_instantiate_pat (ε := Empty) pat env w) (runFuel kayo_instantiate_field_pats_step __k) = __kayo_fn_instantiate_pat_fuel __k pat env w := by
  unfold KayoProg.run
  rw [instantiate_pat_request_eval]
  cases __kayo_fn_instantiate_pat_fuel __k pat env w <;> rfl


theorem instantiate_pat_list_zero (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_list_fuel 0 ps env w = .timeout := rfl

theorem instantiate_pat_list_raw_succ (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_field_pats_step (__k + 1) (.call_instantiate_pat_list ps env w) =
      tagOutcome kayo_instantiate_field_patsOut.ret_instantiate_pat_list (KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_field_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_field_pats_step __k) kayo_instantiate_field_patsOut.ret_instantiate_pat_list

theorem instantiate_pat_list_succ (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    __kayo_fn_instantiate_pat_list_fuel (__k + 1) ps env w = KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_field_pats_step __k) := by
  unfold __kayo_fn_instantiate_pat_list_fuel
  rw [instantiate_pat_list_raw_succ]
  cases KayoProg.run (__kayo_body_instantiate_pat_list ps env w) (runFuel kayo_instantiate_field_pats_step __k) <;> rfl

theorem instantiate_pat_list_dispatch (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    runFuel kayo_instantiate_field_pats_step __k (.call_instantiate_pat_list ps env w) = tagOutcome kayo_instantiate_field_patsOut.ret_instantiate_pat_list (__kayo_fn_instantiate_pat_list_fuel __k ps env w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [instantiate_pat_list_raw_succ, instantiate_pat_list_succ]

theorem instantiate_pat_list_return_tag (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) (__out : kayo_instantiate_field_patsOut)
    (__h : runFuel kayo_instantiate_field_pats_step __k (.call_instantiate_pat_list ps env w) = .ok __out) :
    ∃ __v : (Option (List KVal)), __out = .ret_instantiate_pat_list __v ∧ __kayo_fn_instantiate_pat_list_fuel __k ps env w = .ok __v := by
  rw [instantiate_pat_list_dispatch] at __h
  cases __r : __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem instantiate_pat_list_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.eval (__kayo_req_instantiate_pat_list (ε := ε) ps env w) (runFuel kayo_instantiate_field_pats_step __k) =
      match __kayo_fn_instantiate_pat_list_fuel __k ps env w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_instantiate_pat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, instantiate_pat_list_dispatch]
  cases __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rfl

theorem instantiate_pat_list_request_run (__k : Nat) (ps : (List KPat)) (env : (KayoMap String KVal)) (w : KWidth) :
    KayoProg.run (__kayo_req_instantiate_pat_list (ε := Empty) ps env w) (runFuel kayo_instantiate_field_pats_step __k) = __kayo_fn_instantiate_pat_list_fuel __k ps env w := by
  unfold KayoProg.run
  rw [instantiate_pat_list_request_eval]
  cases __kayo_fn_instantiate_pat_list_fuel __k ps env w <;> rfl


end KayoSpec
