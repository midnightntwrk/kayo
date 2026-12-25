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

theorem build_lr1_states_loop_zero (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    __kayo_fn_build_lr1_states_loop_fuel 0 cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel = .timeout := rfl

theorem build_lr1_states_loop_raw_succ (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    runFuel kayo_build_lr1_states_loop_step (__k + 1) (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) =
      tagOutcome kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop (KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop

theorem build_lr1_states_loop_succ (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    __kayo_fn_build_lr1_states_loop_fuel (__k + 1) cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel = KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) := by
  unfold __kayo_fn_build_lr1_states_loop_fuel
  rw [build_lr1_states_loop_raw_succ]
  cases KayoProg.run (__kayo_body_build_lr1_states_loop cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) <;> rfl

theorem build_lr1_states_loop_dispatch (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    runFuel kayo_build_lr1_states_loop_step __k (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) = tagOutcome kayo_build_lr1_states_loopOut.ret_build_lr1_states_loop (__kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [build_lr1_states_loop_raw_succ, build_lr1_states_loop_succ]

theorem build_lr1_states_loop_return_tag (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) (__out : kayo_build_lr1_states_loopOut)
    (__h : runFuel kayo_build_lr1_states_loop_step __k (.call_build_lr1_states_loop cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) = .ok __out) :
    ∃ __v : (Except String LrTable), __out = .ret_build_lr1_states_loop __v ∧ __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel = .ok __v := by
  rw [build_lr1_states_loop_dispatch] at __h
  cases __r : __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem build_lr1_states_loop_request_eval {ε : Type} (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_build_lr1_states_loop (ε := ε) cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) =
      match __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_build_lr1_states_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, build_lr1_states_loop_dispatch]
  cases __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel <;> rfl

theorem build_lr1_states_loop_request_run (__k : Nat) (cursor : UInt64) (sts_in : (List ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64))))) (act : (KayoMap (UInt64 × String) LrAction)) (goto_tbl : (KayoMap (UInt64 × String) UInt64)) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (follows : (KayoMap String (List String))) (tok_prec : (KayoMap String (Int × String))) (fuel : UInt64) :
    KayoProg.run (__kayo_req_build_lr1_states_loop (ε := Empty) cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel) (runFuel kayo_build_lr1_states_loop_step __k) = __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel := by
  unfold KayoProg.run
  rw [build_lr1_states_loop_request_eval]
  cases __kayo_fn_build_lr1_states_loop_fuel __k cursor sts_in act goto_tbl rules by_lhs follows tok_prec fuel <;> rfl


theorem mangle_name_from_zero (x : String) (start : UInt64) (pos : UInt64) :
    __kayo_fn_mangle_name_from_fuel 0 x start pos = .timeout := rfl

theorem mangle_name_from_raw_succ (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    runFuel kayo_mangle_name_from_step (__k + 1) (.call_mangle_name_from x start pos) =
      tagOutcome kayo_mangle_name_fromOut.ret_mangle_name_from (KayoProg.run (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k) kayo_mangle_name_fromOut.ret_mangle_name_from

theorem mangle_name_from_succ (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    __kayo_fn_mangle_name_from_fuel (__k + 1) x start pos = KayoProg.run (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k) := by
  unfold __kayo_fn_mangle_name_from_fuel
  rw [mangle_name_from_raw_succ]
  cases KayoProg.run (__kayo_body_mangle_name_from x start pos) (runFuel kayo_mangle_name_from_step __k) <;> rfl

theorem mangle_name_from_dispatch (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    runFuel kayo_mangle_name_from_step __k (.call_mangle_name_from x start pos) = tagOutcome kayo_mangle_name_fromOut.ret_mangle_name_from (__kayo_fn_mangle_name_from_fuel __k x start pos) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mangle_name_from_raw_succ, mangle_name_from_succ]

theorem mangle_name_from_return_tag (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) (__out : kayo_mangle_name_fromOut)
    (__h : runFuel kayo_mangle_name_from_step __k (.call_mangle_name_from x start pos) = .ok __out) :
    ∃ __v : String, __out = .ret_mangle_name_from __v ∧ __kayo_fn_mangle_name_from_fuel __k x start pos = .ok __v := by
  rw [mangle_name_from_dispatch] at __h
  cases __r : __kayo_fn_mangle_name_from_fuel __k x start pos <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mangle_name_from_request_eval {ε : Type} (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    KayoProg.eval (__kayo_req_mangle_name_from (ε := ε) x start pos) (runFuel kayo_mangle_name_from_step __k) =
      match __kayo_fn_mangle_name_from_fuel __k x start pos with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mangle_name_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mangle_name_from_dispatch]
  cases __kayo_fn_mangle_name_from_fuel __k x start pos <;> rfl

theorem mangle_name_from_request_run (__k : Nat) (x : String) (start : UInt64) (pos : UInt64) :
    KayoProg.run (__kayo_req_mangle_name_from (ε := Empty) x start pos) (runFuel kayo_mangle_name_from_step __k) = __kayo_fn_mangle_name_from_fuel __k x start pos := by
  unfold KayoProg.run
  rw [mangle_name_from_request_eval]
  cases __kayo_fn_mangle_name_from_fuel __k x start pos <;> rfl


theorem lr0_closure_loop_zero (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel 0 queue seen items rules by_lhs fuel = .timeout := rfl

theorem lr0_closure_loop_raw_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step (__k + 1) (.call_lr0_closure_loop queue seen items rules by_lhs fuel) =
      tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules by_lhs fuel) (runFuel kayo_lr0_closure_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lr0_closure_loop queue seen items rules by_lhs fuel) (runFuel kayo_lr0_closure_loop_step __k) kayo_lr0_closure_loopOut.ret_lr0_closure_loop

theorem lr0_closure_loop_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel (__k + 1) queue seen items rules by_lhs fuel = KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules by_lhs fuel) (runFuel kayo_lr0_closure_loop_step __k) := by
  unfold __kayo_fn_lr0_closure_loop_fuel
  rw [lr0_closure_loop_raw_succ]
  cases KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules by_lhs fuel) (runFuel kayo_lr0_closure_loop_step __k) <;> rfl

theorem lr0_closure_loop_dispatch (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules by_lhs fuel) = tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (__kayo_fn_lr0_closure_loop_fuel __k queue seen items rules by_lhs fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lr0_closure_loop_raw_succ, lr0_closure_loop_succ]

theorem lr0_closure_loop_return_tag (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (fuel : UInt64) (__out : kayo_lr0_closure_loopOut)
    (__h : runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules by_lhs fuel) = .ok __out) :
    ∃ __v : (Except String ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64)))), __out = .ret_lr0_closure_loop __v ∧ __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules by_lhs fuel = .ok __v := by
  rw [lr0_closure_loop_dispatch] at __h
  cases __r : __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules by_lhs fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lr0_closure_loop_request_eval {ε : Type} (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_lr0_closure_loop (ε := ε) queue seen items rules by_lhs fuel) (runFuel kayo_lr0_closure_loop_step __k) =
      match __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules by_lhs fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lr0_closure_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lr0_closure_loop_dispatch]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules by_lhs fuel <;> rfl

theorem lr0_closure_loop_request_run (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (by_lhs : (KayoMap String (List UInt64))) (fuel : UInt64) :
    KayoProg.run (__kayo_req_lr0_closure_loop (ε := Empty) queue seen items rules by_lhs fuel) (runFuel kayo_lr0_closure_loop_step __k) = __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules by_lhs fuel := by
  unfold KayoProg.run
  rw [lr0_closure_loop_request_eval]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules by_lhs fuel <;> rfl


end KayoSpec
