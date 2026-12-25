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


theorem v2_normal_type_zero (t : KType) :
    __kayo_fn_v2_normal_type_fuel 0 t = .timeout := rfl

theorem v2_normal_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_normal_type_step (__k + 1) (.call_v2_normal_type t) =
      tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_type (KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) kayo_v2_normal_typeOut.ret_v2_normal_type

theorem v2_normal_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_normal_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) := by
  unfold __kayo_fn_v2_normal_type_fuel
  rw [v2_normal_type_raw_succ]
  cases KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) <;> rfl

theorem v2_normal_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_normal_type_step __k (.call_v2_normal_type t) = tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_type (__kayo_fn_v2_normal_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_normal_type_raw_succ, v2_normal_type_succ]

theorem v2_normal_type_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_normal_typeOut)
    (__h : runFuel kayo_v2_normal_type_step __k (.call_v2_normal_type t) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_normal_type __v ∧ __kayo_fn_v2_normal_type_fuel __k t = .ok __v := by
  rw [v2_normal_type_dispatch] at __h
  cases __r : __kayo_fn_v2_normal_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_normal_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_normal_type (ε := ε) t) (runFuel kayo_v2_normal_type_step __k) =
      match __kayo_fn_v2_normal_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_normal_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_normal_type_dispatch]
  cases __kayo_fn_v2_normal_type_fuel __k t <;> rfl

theorem v2_normal_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_normal_type (ε := Empty) t) (runFuel kayo_v2_normal_type_step __k) = __kayo_fn_v2_normal_type_fuel __k t := by
  unfold KayoProg.run
  rw [v2_normal_type_request_eval]
  cases __kayo_fn_v2_normal_type_fuel __k t <;> rfl


theorem v2_normal_types_zero (ts : KTypeList) :
    __kayo_fn_v2_normal_types_fuel 0 ts = .timeout := rfl

theorem v2_normal_types_raw_succ (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_normal_type_step (__k + 1) (.call_v2_normal_types ts) =
      tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_types (KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) kayo_v2_normal_typeOut.ret_v2_normal_types

theorem v2_normal_types_succ (__k : Nat) (ts : KTypeList) :
    __kayo_fn_v2_normal_types_fuel (__k + 1) ts = KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) := by
  unfold __kayo_fn_v2_normal_types_fuel
  rw [v2_normal_types_raw_succ]
  cases KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) <;> rfl

theorem v2_normal_types_dispatch (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_normal_type_step __k (.call_v2_normal_types ts) = tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_types (__kayo_fn_v2_normal_types_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_normal_types_raw_succ, v2_normal_types_succ]

theorem v2_normal_types_return_tag (__k : Nat) (ts : KTypeList) (__out : kayo_v2_normal_typeOut)
    (__h : runFuel kayo_v2_normal_type_step __k (.call_v2_normal_types ts) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_normal_types __v ∧ __kayo_fn_v2_normal_types_fuel __k ts = .ok __v := by
  rw [v2_normal_types_dispatch] at __h
  cases __r : __kayo_fn_v2_normal_types_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_normal_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) :
    KayoProg.eval (__kayo_req_v2_normal_types (ε := ε) ts) (runFuel kayo_v2_normal_type_step __k) =
      match __kayo_fn_v2_normal_types_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_normal_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_normal_types_dispatch]
  cases __kayo_fn_v2_normal_types_fuel __k ts <;> rfl

theorem v2_normal_types_request_run (__k : Nat) (ts : KTypeList) :
    KayoProg.run (__kayo_req_v2_normal_types (ε := Empty) ts) (runFuel kayo_v2_normal_type_step __k) = __kayo_fn_v2_normal_types_fuel __k ts := by
  unfold KayoProg.run
  rw [v2_normal_types_request_eval]
  cases __kayo_fn_v2_normal_types_fuel __k ts <;> rfl


end KayoSpec
