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

theorem conflicting_type_zero (t : KType) :
    __kayo_fn_conflicting_type_fuel 0 t = .timeout := rfl

theorem conflicting_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step (__k + 1) (.call_conflicting_type t) =
      tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) kayo_conflicting_typeOut.ret_conflicting_type

theorem conflicting_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_conflicting_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) := by
  unfold __kayo_fn_conflicting_type_fuel
  rw [conflicting_type_raw_succ]
  cases KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) <;> rfl

theorem conflicting_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (__kayo_fn_conflicting_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [conflicting_type_raw_succ, conflicting_type_succ]

theorem conflicting_type_return_tag (__k : Nat) (t : KType) (__out : kayo_conflicting_typeOut)
    (__h : runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_conflicting_type __v ∧ __kayo_fn_conflicting_type_fuel __k t = .ok __v := by
  rw [conflicting_type_dispatch] at __h
  cases __r : __kayo_fn_conflicting_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem conflicting_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_conflicting_type (ε := ε) t) (runFuel kayo_conflicting_type_step __k) =
      match __kayo_fn_conflicting_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_conflicting_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, conflicting_type_dispatch]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl

theorem conflicting_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_conflicting_type (ε := Empty) t) (runFuel kayo_conflicting_type_step __k) = __kayo_fn_conflicting_type_fuel __k t := by
  unfold KayoProg.run
  rw [conflicting_type_request_eval]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl


theorem check_state_expr_parity_zero (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel 0 se = .timeout := rfl

theorem check_state_expr_parity_raw_succ (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_expr_parity_step (__k + 1) (.call_check_state_expr_parity se) =
      tagOutcome kayo_check_state_expr_parityOut.ret_check_state_expr_parity (KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k) kayo_check_state_expr_parityOut.ret_check_state_expr_parity

theorem check_state_expr_parity_succ (__k : Nat) (se : KStateExpr) :
    __kayo_fn_check_state_expr_parity_fuel (__k + 1) se = KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k) := by
  unfold __kayo_fn_check_state_expr_parity_fuel
  rw [check_state_expr_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_expr_parity se) (runFuel kayo_check_state_expr_parity_step __k) <;> rfl

theorem check_state_expr_parity_dispatch (__k : Nat) (se : KStateExpr) :
    runFuel kayo_check_state_expr_parity_step __k (.call_check_state_expr_parity se) = tagOutcome kayo_check_state_expr_parityOut.ret_check_state_expr_parity (__kayo_fn_check_state_expr_parity_fuel __k se) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_expr_parity_raw_succ, check_state_expr_parity_succ]

theorem check_state_expr_parity_return_tag (__k : Nat) (se : KStateExpr) (__out : kayo_check_state_expr_parityOut)
    (__h : runFuel kayo_check_state_expr_parity_step __k (.call_check_state_expr_parity se) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_expr_parity __v ∧ __kayo_fn_check_state_expr_parity_fuel __k se = .ok __v := by
  rw [check_state_expr_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_expr_parity_fuel __k se <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_expr_parity_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) :
    KayoProg.eval (__kayo_req_check_state_expr_parity (ε := ε) se) (runFuel kayo_check_state_expr_parity_step __k) =
      match __kayo_fn_check_state_expr_parity_fuel __k se with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_expr_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_expr_parity_dispatch]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl

theorem check_state_expr_parity_request_run (__k : Nat) (se : KStateExpr) :
    KayoProg.run (__kayo_req_check_state_expr_parity (ε := Empty) se) (runFuel kayo_check_state_expr_parity_step __k) = __kayo_fn_check_state_expr_parity_fuel __k se := by
  unfold KayoProg.run
  rw [check_state_expr_parity_request_eval]
  cases __kayo_fn_check_state_expr_parity_fuel __k se <;> rfl


theorem check_state_match_arms_parity_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel 0 arms = .timeout := rfl

theorem check_state_match_arms_parity_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_expr_parity_step (__k + 1) (.call_check_state_match_arms_parity arms) =
      tagOutcome kayo_check_state_expr_parityOut.ret_check_state_match_arms_parity (KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k) kayo_check_state_expr_parityOut.ret_check_state_match_arms_parity

theorem check_state_match_arms_parity_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_check_state_match_arms_parity_fuel (__k + 1) arms = KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k) := by
  unfold __kayo_fn_check_state_match_arms_parity_fuel
  rw [check_state_match_arms_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_state_match_arms_parity arms) (runFuel kayo_check_state_expr_parity_step __k) <;> rfl

theorem check_state_match_arms_parity_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_check_state_expr_parity_step __k (.call_check_state_match_arms_parity arms) = tagOutcome kayo_check_state_expr_parityOut.ret_check_state_match_arms_parity (__kayo_fn_check_state_match_arms_parity_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_state_match_arms_parity_raw_succ, check_state_match_arms_parity_succ]

theorem check_state_match_arms_parity_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_check_state_expr_parityOut)
    (__h : runFuel kayo_check_state_expr_parity_step __k (.call_check_state_match_arms_parity arms) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_state_match_arms_parity __v ∧ __kayo_fn_check_state_match_arms_parity_fuel __k arms = .ok __v := by
  rw [check_state_match_arms_parity_dispatch] at __h
  cases __r : __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_state_match_arms_parity_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_check_state_match_arms_parity (ε := ε) arms) (runFuel kayo_check_state_expr_parity_step __k) =
      match __kayo_fn_check_state_match_arms_parity_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_state_match_arms_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_state_match_arms_parity_dispatch]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl

theorem check_state_match_arms_parity_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_check_state_match_arms_parity (ε := Empty) arms) (runFuel kayo_check_state_expr_parity_step __k) = __kayo_fn_check_state_match_arms_parity_fuel __k arms := by
  unfold KayoProg.run
  rw [check_state_match_arms_parity_request_eval]
  cases __kayo_fn_check_state_match_arms_parity_fuel __k arms <;> rfl


theorem resolve_opt_type_zero (t : (Option KType)) (cs : NatScope) :
    __kayo_fn_resolve_opt_type_fuel 0 t cs = .timeout := rfl

theorem resolve_opt_type_raw_succ (__k : Nat) (t : (Option KType)) (cs : NatScope) :
    runFuel kayo_resolve_opt_type_step (__k + 1) (.call_resolve_opt_type t cs) =
      tagOutcome kayo_resolve_opt_typeOut.ret_resolve_opt_type (KayoProg.run (__kayo_body_resolve_opt_type t cs) (runFuel kayo_resolve_opt_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_opt_type t cs) (runFuel kayo_resolve_opt_type_step __k) kayo_resolve_opt_typeOut.ret_resolve_opt_type

theorem resolve_opt_type_succ (__k : Nat) (t : (Option KType)) (cs : NatScope) :
    __kayo_fn_resolve_opt_type_fuel (__k + 1) t cs = KayoProg.run (__kayo_body_resolve_opt_type t cs) (runFuel kayo_resolve_opt_type_step __k) := by
  unfold __kayo_fn_resolve_opt_type_fuel
  rw [resolve_opt_type_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_opt_type t cs) (runFuel kayo_resolve_opt_type_step __k) <;> rfl

theorem resolve_opt_type_dispatch (__k : Nat) (t : (Option KType)) (cs : NatScope) :
    runFuel kayo_resolve_opt_type_step __k (.call_resolve_opt_type t cs) = tagOutcome kayo_resolve_opt_typeOut.ret_resolve_opt_type (__kayo_fn_resolve_opt_type_fuel __k t cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_opt_type_raw_succ, resolve_opt_type_succ]

theorem resolve_opt_type_return_tag (__k : Nat) (t : (Option KType)) (cs : NatScope) (__out : kayo_resolve_opt_typeOut)
    (__h : runFuel kayo_resolve_opt_type_step __k (.call_resolve_opt_type t cs) = .ok __out) :
    ∃ __v : (Except String (Option KType)), __out = .ret_resolve_opt_type __v ∧ __kayo_fn_resolve_opt_type_fuel __k t cs = .ok __v := by
  rw [resolve_opt_type_dispatch] at __h
  cases __r : __kayo_fn_resolve_opt_type_fuel __k t cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_opt_type_request_eval {ε : Type} (__k : Nat) (t : (Option KType)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_opt_type (ε := ε) t cs) (runFuel kayo_resolve_opt_type_step __k) =
      match __kayo_fn_resolve_opt_type_fuel __k t cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_opt_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_opt_type_dispatch]
  cases __kayo_fn_resolve_opt_type_fuel __k t cs <;> rfl

theorem resolve_opt_type_request_run (__k : Nat) (t : (Option KType)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_opt_type (ε := Empty) t cs) (runFuel kayo_resolve_opt_type_step __k) = __kayo_fn_resolve_opt_type_fuel __k t cs := by
  unfold KayoProg.run
  rw [resolve_opt_type_request_eval]
  cases __kayo_fn_resolve_opt_type_fuel __k t cs <;> rfl


end KayoSpec
