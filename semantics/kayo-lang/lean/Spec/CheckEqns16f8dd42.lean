module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem desugar_hook_items_pipes_zero (hs : (List KHookItem)) (cs : NatScope) :
    __kayo_fn_desugar_hook_items_pipes_fuel 0 hs cs = .timeout := rfl

theorem desugar_hook_items_pipes_raw_succ (__k : Nat) (hs : (List KHookItem)) (cs : NatScope) :
    runFuel kayo_desugar_hook_items_pipes_step (__k + 1) (.call_desugar_hook_items_pipes hs cs) =
      tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (KayoProg.run (__kayo_body_desugar_hook_items_pipes hs cs) (runFuel kayo_desugar_hook_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_items_pipes hs cs) (runFuel kayo_desugar_hook_items_pipes_step __k) kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes

theorem desugar_hook_items_pipes_succ (__k : Nat) (hs : (List KHookItem)) (cs : NatScope) :
    __kayo_fn_desugar_hook_items_pipes_fuel (__k + 1) hs cs = KayoProg.run (__kayo_body_desugar_hook_items_pipes hs cs) (runFuel kayo_desugar_hook_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_items_pipes_fuel
  rw [desugar_hook_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_items_pipes hs cs) (runFuel kayo_desugar_hook_items_pipes_step __k) <;> rfl

theorem desugar_hook_items_pipes_dispatch (__k : Nat) (hs : (List KHookItem)) (cs : NatScope) :
    runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs cs) = tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (__kayo_fn_desugar_hook_items_pipes_fuel __k hs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_items_pipes_raw_succ, desugar_hook_items_pipes_succ]

theorem desugar_hook_items_pipes_return_tag (__k : Nat) (hs : (List KHookItem)) (cs : NatScope) (__out : kayo_desugar_hook_items_pipesOut)
    (__h : runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs cs) = .ok __out) :
    ∃ __v : (Except String (List KHookItem)), __out = .ret_desugar_hook_items_pipes __v ∧ __kayo_fn_desugar_hook_items_pipes_fuel __k hs cs = .ok __v := by
  rw [desugar_hook_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_items_pipes_fuel __k hs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_items_pipes_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_hook_items_pipes (ε := ε) hs cs) (runFuel kayo_desugar_hook_items_pipes_step __k) =
      match __kayo_fn_desugar_hook_items_pipes_fuel __k hs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_items_pipes_dispatch]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs cs <;> rfl

theorem desugar_hook_items_pipes_request_run (__k : Nat) (hs : (List KHookItem)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_hook_items_pipes (ε := Empty) hs cs) (runFuel kayo_desugar_hook_items_pipes_step __k) = __kayo_fn_desugar_hook_items_pipes_fuel __k hs cs := by
  unfold KayoProg.run
  rw [desugar_hook_items_pipes_request_eval]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs cs <;> rfl


theorem v2_nat_in_range_zero (t : KType) (min : Int) (bounds : (KayoMap String Int)) :
    __kayo_fn_v2_nat_in_range_fuel 0 t min bounds = .timeout := rfl

theorem v2_nat_in_range_raw_succ (__k : Nat) (t : KType) (min : Int) (bounds : (KayoMap String Int)) :
    runFuel kayo_v2_nat_in_range_step (__k + 1) (.call_v2_nat_in_range t min bounds) =
      tagOutcome kayo_v2_nat_in_rangeOut.ret_v2_nat_in_range (KayoProg.run (__kayo_body_v2_nat_in_range t min bounds) (runFuel kayo_v2_nat_in_range_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_in_range t min bounds) (runFuel kayo_v2_nat_in_range_step __k) kayo_v2_nat_in_rangeOut.ret_v2_nat_in_range

theorem v2_nat_in_range_succ (__k : Nat) (t : KType) (min : Int) (bounds : (KayoMap String Int)) :
    __kayo_fn_v2_nat_in_range_fuel (__k + 1) t min bounds = KayoProg.run (__kayo_body_v2_nat_in_range t min bounds) (runFuel kayo_v2_nat_in_range_step __k) := by
  unfold __kayo_fn_v2_nat_in_range_fuel
  rw [v2_nat_in_range_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_in_range t min bounds) (runFuel kayo_v2_nat_in_range_step __k) <;> rfl

theorem v2_nat_in_range_dispatch (__k : Nat) (t : KType) (min : Int) (bounds : (KayoMap String Int)) :
    runFuel kayo_v2_nat_in_range_step __k (.call_v2_nat_in_range t min bounds) = tagOutcome kayo_v2_nat_in_rangeOut.ret_v2_nat_in_range (__kayo_fn_v2_nat_in_range_fuel __k t min bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_in_range_raw_succ, v2_nat_in_range_succ]

theorem v2_nat_in_range_return_tag (__k : Nat) (t : KType) (min : Int) (bounds : (KayoMap String Int)) (__out : kayo_v2_nat_in_rangeOut)
    (__h : runFuel kayo_v2_nat_in_range_step __k (.call_v2_nat_in_range t min bounds) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_nat_in_range __v ∧ __kayo_fn_v2_nat_in_range_fuel __k t min bounds = .ok __v := by
  rw [v2_nat_in_range_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_in_range_fuel __k t min bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_in_range_request_eval {ε : Type} (__k : Nat) (t : KType) (min : Int) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_nat_in_range (ε := ε) t min bounds) (runFuel kayo_v2_nat_in_range_step __k) =
      match __kayo_fn_v2_nat_in_range_fuel __k t min bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_in_range KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_in_range_dispatch]
  cases __kayo_fn_v2_nat_in_range_fuel __k t min bounds <;> rfl

theorem v2_nat_in_range_request_run (__k : Nat) (t : KType) (min : Int) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_nat_in_range (ε := Empty) t min bounds) (runFuel kayo_v2_nat_in_range_step __k) = __kayo_fn_v2_nat_in_range_fuel __k t min bounds := by
  unfold KayoProg.run
  rw [v2_nat_in_range_request_eval]
  cases __kayo_fn_v2_nat_in_range_fuel __k t min bounds <;> rfl


end KayoSpec
