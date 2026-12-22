module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem compute_nullable_and_first_zero (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    __kayo_fn_compute_nullable_and_first_fuel 0 rules rounds nullable firsts = .timeout := rfl

theorem compute_nullable_and_first_raw_succ (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    runFuel kayo_compute_nullable_and_first_step (__k + 1) (.call_compute_nullable_and_first rules rounds nullable firsts) =
      tagOutcome kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first (KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first

theorem compute_nullable_and_first_succ (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    __kayo_fn_compute_nullable_and_first_fuel (__k + 1) rules rounds nullable firsts = KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) := by
  unfold __kayo_fn_compute_nullable_and_first_fuel
  rw [compute_nullable_and_first_raw_succ]
  cases KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) <;> rfl

theorem compute_nullable_and_first_dispatch (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    runFuel kayo_compute_nullable_and_first_step __k (.call_compute_nullable_and_first rules rounds nullable firsts) = tagOutcome kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first (__kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [compute_nullable_and_first_raw_succ, compute_nullable_and_first_succ]

theorem compute_nullable_and_first_return_tag (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (__out : kayo_compute_nullable_and_firstOut)
    (__h : runFuel kayo_compute_nullable_and_first_step __k (.call_compute_nullable_and_first rules rounds nullable firsts) = .ok __out) :
    ∃ __v : ((KayoSet String) × (KayoMap String (List String))), __out = .ret_compute_nullable_and_first __v ∧ __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts = .ok __v := by
  rw [compute_nullable_and_first_dispatch] at __h
  cases __r : __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem compute_nullable_and_first_request_eval {ε : Type} (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    KayoProg.eval (__kayo_req_compute_nullable_and_first (ε := ε) rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) =
      match __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_compute_nullable_and_first KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, compute_nullable_and_first_dispatch]
  cases __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rfl

theorem compute_nullable_and_first_request_run (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    KayoProg.run (__kayo_req_compute_nullable_and_first (ε := Empty) rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) = __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts := by
  unfold KayoProg.run
  rw [compute_nullable_and_first_request_eval]
  cases __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rfl


theorem lr1_parse_loop_zero (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    __kayo_fn_lr1_parse_loop_fuel 0 tbl g toks pos st_stack val_stack fuel = .timeout := rfl

theorem lr1_parse_loop_raw_succ (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    runFuel kayo_lr1_parse_loop_step (__k + 1) (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) =
      tagOutcome kayo_lr1_parse_loopOut.ret_lr1_parse_loop (KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) kayo_lr1_parse_loopOut.ret_lr1_parse_loop

theorem lr1_parse_loop_succ (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    __kayo_fn_lr1_parse_loop_fuel (__k + 1) tbl g toks pos st_stack val_stack fuel = KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) := by
  unfold __kayo_fn_lr1_parse_loop_fuel
  rw [lr1_parse_loop_raw_succ]
  cases KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) <;> rfl

theorem lr1_parse_loop_dispatch (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    runFuel kayo_lr1_parse_loop_step __k (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) = tagOutcome kayo_lr1_parse_loopOut.ret_lr1_parse_loop (__kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lr1_parse_loop_raw_succ, lr1_parse_loop_succ]

theorem lr1_parse_loop_return_tag (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) (__out : kayo_lr1_parse_loopOut)
    (__h : runFuel kayo_lr1_parse_loop_step __k (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) = .ok __out) :
    ∃ __v : (Option KVal), __out = .ret_lr1_parse_loop __v ∧ __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel = .ok __v := by
  rw [lr1_parse_loop_dispatch] at __h
  cases __r : __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lr1_parse_loop_request_eval {ε : Type} (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_lr1_parse_loop (ε := ε) tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) =
      match __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lr1_parse_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lr1_parse_loop_dispatch]
  cases __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rfl

theorem lr1_parse_loop_request_run (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_lr1_parse_loop (ε := Empty) tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) = __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel := by
  unfold KayoProg.run
  rw [lr1_parse_loop_request_eval]
  cases __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rfl


end KayoSpec
