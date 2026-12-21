module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem scan_str_lit_end_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_str_lit_end_fuel 0 s idx len = .timeout := rfl

theorem scan_str_lit_end_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_str_lit_end_step (__k + 1) (.call_scan_str_lit_end s idx len) =
      tagOutcome kayo_scan_str_lit_endOut.ret_scan_str_lit_end (KayoProg.run (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k) kayo_scan_str_lit_endOut.ret_scan_str_lit_end

theorem scan_str_lit_end_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_scan_str_lit_end_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k) := by
  unfold __kayo_fn_scan_str_lit_end_fuel
  rw [scan_str_lit_end_raw_succ]
  cases KayoProg.run (__kayo_body_scan_str_lit_end s idx len) (runFuel kayo_scan_str_lit_end_step __k) <;> rfl

theorem scan_str_lit_end_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_scan_str_lit_end_step __k (.call_scan_str_lit_end s idx len) = tagOutcome kayo_scan_str_lit_endOut.ret_scan_str_lit_end (__kayo_fn_scan_str_lit_end_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [scan_str_lit_end_raw_succ, scan_str_lit_end_succ]

theorem scan_str_lit_end_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_scan_str_lit_endOut)
    (__h : runFuel kayo_scan_str_lit_end_step __k (.call_scan_str_lit_end s idx len) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_scan_str_lit_end __v ∧ __kayo_fn_scan_str_lit_end_fuel __k s idx len = .ok __v := by
  rw [scan_str_lit_end_dispatch] at __h
  cases __r : __kayo_fn_scan_str_lit_end_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem scan_str_lit_end_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_scan_str_lit_end (ε := ε) s idx len) (runFuel kayo_scan_str_lit_end_step __k) =
      match __kayo_fn_scan_str_lit_end_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_scan_str_lit_end KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, scan_str_lit_end_dispatch]
  cases __kayo_fn_scan_str_lit_end_fuel __k s idx len <;> rfl

theorem scan_str_lit_end_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_scan_str_lit_end (ε := Empty) s idx len) (runFuel kayo_scan_str_lit_end_step __k) = __kayo_fn_scan_str_lit_end_fuel __k s idx len := by
  unfold KayoProg.run
  rw [scan_str_lit_end_request_eval]
  cases __kayo_fn_scan_str_lit_end_fuel __k s idx len <;> rfl


theorem obj_lex_loop_zero (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel 0 s idx len lits line_comments block_comments acc fuel = .timeout := rfl

theorem obj_lex_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step (__k + 1) (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) =
      tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) kayo_obj_lex_loopOut.ret_obj_lex_loop

theorem obj_lex_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    __kayo_fn_obj_lex_loop_fuel (__k + 1) s idx len lits line_comments block_comments acc fuel = KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) := by
  unfold __kayo_fn_obj_lex_loop_fuel
  rw [obj_lex_loop_raw_succ]
  cases KayoProg.run (__kayo_body_obj_lex_loop s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) <;> rfl

theorem obj_lex_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) = tagOutcome kayo_obj_lex_loopOut.ret_obj_lex_loop (__kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [obj_lex_loop_raw_succ, obj_lex_loop_succ]

theorem obj_lex_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) (__out : kayo_obj_lex_loopOut)
    (__h : runFuel kayo_obj_lex_loop_step __k (.call_obj_lex_loop s idx len lits line_comments block_comments acc fuel) = .ok __out) :
    ∃ __v : (Option (List String)), __out = .ret_obj_lex_loop __v ∧ __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel = .ok __v := by
  rw [obj_lex_loop_dispatch] at __h
  cases __r : __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem obj_lex_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_obj_lex_loop (ε := ε) s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) =
      match __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_obj_lex_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, obj_lex_loop_dispatch]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rfl

theorem obj_lex_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (lits : (List String)) (line_comments : Bool) (block_comments : Bool) (acc : (List String)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_obj_lex_loop (ε := Empty) s idx len lits line_comments block_comments acc fuel) (runFuel kayo_obj_lex_loop_step __k) = __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel := by
  unfold KayoProg.run
  rw [obj_lex_loop_request_eval]
  cases __kayo_fn_obj_lex_loop_fuel __k s idx len lits line_comments block_comments acc fuel <;> rfl


theorem lr0_closure_loop_zero (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel 0 queue seen items rules fuel = .timeout := rfl

theorem lr0_closure_loop_raw_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step (__k + 1) (.call_lr0_closure_loop queue seen items rules fuel) =
      tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) kayo_lr0_closure_loopOut.ret_lr0_closure_loop

theorem lr0_closure_loop_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel (__k + 1) queue seen items rules fuel = KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) := by
  unfold __kayo_fn_lr0_closure_loop_fuel
  rw [lr0_closure_loop_raw_succ]
  cases KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) <;> rfl

theorem lr0_closure_loop_dispatch (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules fuel) = tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (__kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lr0_closure_loop_raw_succ, lr0_closure_loop_succ]

theorem lr0_closure_loop_return_tag (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) (__out : kayo_lr0_closure_loopOut)
    (__h : runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules fuel) = .ok __out) :
    ∃ __v : (Except String ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64)))), __out = .ret_lr0_closure_loop __v ∧ __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel = .ok __v := by
  rw [lr0_closure_loop_dispatch] at __h
  cases __r : __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lr0_closure_loop_request_eval {ε : Type} (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_lr0_closure_loop (ε := ε) queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) =
      match __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lr0_closure_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lr0_closure_loop_dispatch]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rfl

theorem lr0_closure_loop_request_run (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_lr0_closure_loop (ε := Empty) queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) = __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel := by
  unfold KayoProg.run
  rw [lr0_closure_loop_request_eval]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rfl


theorem build_lr1_states_loop_zero (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    __kayo_fn_build_lr1_states_loop_fuel 0 cursor sts_in act goto_tbl rules follows tok_prec fuel = .timeout := rfl

theorem build_lr1_states_loop_raw_succ (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    runFuel kayo_build_lr1_states_loop_step (__k + 1) (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) =
      tagOutcome kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop (KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop

theorem build_lr1_states_loop_succ (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    __kayo_fn_build_lr1_states_loop_fuel (__k + 1) cursor sts_in act goto_tbl rules follows tok_prec fuel = KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) := by
  unfold __kayo_fn_build_lr1_states_loop_fuel
  rw [build_lr1_states_loop_raw_succ]
  cases KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) <;> rfl

theorem build_lr1_states_loop_dispatch (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    runFuel kayo_build_lr1_states_loop_step __k (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) = tagOutcome kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop (__kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [build_lr1_states_loop_raw_succ, build_lr1_states_loop_succ]

theorem build_lr1_states_loop_return_tag (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) (__out : kayo_build_lr1_states_loopOut)
    (__h : runFuel kayo_build_lr1_states_loop_step __k (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules follows tok_prec fuel) = .ok __out) :
    ∃ __v : (Except String LrTable), __out = .ret_build_lr1_states_loop __v ∧ __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel = .ok __v := by
  rw [build_lr1_states_loop_dispatch] at __h
  cases __r : __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem build_lr1_states_loop_request_eval {ε : Type} (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_build_lr1_states_loop (ε := ε) cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) =
      match __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_build_lr1_states_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, build_lr1_states_loop_dispatch]
  cases __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel <;> rfl

theorem build_lr1_states_loop_request_run (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    KayoProg.run (__kayo_req_build_lr1_states_loop (ε := Empty) cursor sts_in act goto_tbl rules follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) = __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel := by
  unfold KayoProg.run
  rw [build_lr1_states_loop_request_eval]
  cases __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules follows tok_prec fuel <;> rfl


end KayoSpec
