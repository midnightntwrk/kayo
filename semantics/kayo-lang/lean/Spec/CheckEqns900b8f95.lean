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

theorem try_ok_fn_zero (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    __kayo_fn_try_ok_fn_fuel 0 attrs req body = .timeout := rfl

theorem try_ok_fn_raw_succ (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    runFuel kayo_try_ok_fn_step (__k + 1) (.call_try_ok_fn attrs req body) =
      tagOutcome kayo_try_ok_fnOut.ret_try_ok_fn (KayoProg.run (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k) kayo_try_ok_fnOut.ret_try_ok_fn

theorem try_ok_fn_succ (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    __kayo_fn_try_ok_fn_fuel (__k + 1) attrs req body = KayoProg.run (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k) := by
  unfold __kayo_fn_try_ok_fn_fuel
  rw [try_ok_fn_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k) <;> rfl

theorem try_ok_fn_dispatch (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    runFuel kayo_try_ok_fn_step __k (.call_try_ok_fn attrs req body) = tagOutcome kayo_try_ok_fnOut.ret_try_ok_fn (__kayo_fn_try_ok_fn_fuel __k attrs req body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_fn_raw_succ, try_ok_fn_succ]

theorem try_ok_fn_return_tag (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (__out : kayo_try_ok_fnOut)
    (__h : runFuel kayo_try_ok_fn_step __k (.call_try_ok_fn attrs req body) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_fn __v ∧ __kayo_fn_try_ok_fn_fuel __k attrs req body = .ok __v := by
  rw [try_ok_fn_dispatch] at __h
  cases __r : __kayo_fn_try_ok_fn_fuel __k attrs req body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_fn_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    KayoProg.eval (__kayo_req_try_ok_fn (ε := ε) attrs req body) (runFuel kayo_try_ok_fn_step __k) =
      match __kayo_fn_try_ok_fn_fuel __k attrs req body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_fn KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_fn_dispatch]
  cases __kayo_fn_try_ok_fn_fuel __k attrs req body <;> rfl

theorem try_ok_fn_request_run (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    KayoProg.run (__kayo_req_try_ok_fn (ε := Empty) attrs req body) (runFuel kayo_try_ok_fn_step __k) = __kayo_fn_try_ok_fn_fuel __k attrs req body := by
  unfold KayoProg.run
  rw [try_ok_fn_request_eval]
  cases __kayo_fn_try_ok_fn_fuel __k attrs req body <;> rfl


theorem desugar_top_items_pipes_zero (items : (List KTopItem)) (cs : NatScope) :
    __kayo_fn_desugar_top_items_pipes_fuel 0 items cs = .timeout := rfl

theorem desugar_top_items_pipes_raw_succ (__k : Nat) (items : (List KTopItem)) (cs : NatScope) :
    runFuel kayo_desugar_top_items_pipes_step (__k + 1) (.call_desugar_top_items_pipes items cs) =
      tagOutcome kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes (KayoProg.run (__kayo_body_desugar_top_items_pipes items cs) (runFuel kayo_desugar_top_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_top_items_pipes items cs) (runFuel kayo_desugar_top_items_pipes_step __k) kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes

theorem desugar_top_items_pipes_succ (__k : Nat) (items : (List KTopItem)) (cs : NatScope) :
    __kayo_fn_desugar_top_items_pipes_fuel (__k + 1) items cs = KayoProg.run (__kayo_body_desugar_top_items_pipes items cs) (runFuel kayo_desugar_top_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_top_items_pipes_fuel
  rw [desugar_top_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_top_items_pipes items cs) (runFuel kayo_desugar_top_items_pipes_step __k) <;> rfl

theorem desugar_top_items_pipes_dispatch (__k : Nat) (items : (List KTopItem)) (cs : NatScope) :
    runFuel kayo_desugar_top_items_pipes_step __k (.call_desugar_top_items_pipes items cs) = tagOutcome kayo_desugar_top_items_pipesOut.ret_desugar_top_items_pipes (__kayo_fn_desugar_top_items_pipes_fuel __k items cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_top_items_pipes_raw_succ, desugar_top_items_pipes_succ]

theorem desugar_top_items_pipes_return_tag (__k : Nat) (items : (List KTopItem)) (cs : NatScope) (__out : kayo_desugar_top_items_pipesOut)
    (__h : runFuel kayo_desugar_top_items_pipes_step __k (.call_desugar_top_items_pipes items cs) = .ok __out) :
    ∃ __v : (Except String (List KTopItem)), __out = .ret_desugar_top_items_pipes __v ∧ __kayo_fn_desugar_top_items_pipes_fuel __k items cs = .ok __v := by
  rw [desugar_top_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_top_items_pipes_fuel __k items cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_top_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_top_items_pipes (ε := ε) items cs) (runFuel kayo_desugar_top_items_pipes_step __k) =
      match __kayo_fn_desugar_top_items_pipes_fuel __k items cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_top_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_top_items_pipes_dispatch]
  cases __kayo_fn_desugar_top_items_pipes_fuel __k items cs <;> rfl

theorem desugar_top_items_pipes_request_run (__k : Nat) (items : (List KTopItem)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_top_items_pipes (ε := Empty) items cs) (runFuel kayo_desugar_top_items_pipes_step __k) = __kayo_fn_desugar_top_items_pipes_fuel __k items cs := by
  unfold KayoProg.run
  rw [desugar_top_items_pipes_request_eval]
  cases __kayo_fn_desugar_top_items_pipes_fuel __k items cs <;> rfl


end KayoSpec
