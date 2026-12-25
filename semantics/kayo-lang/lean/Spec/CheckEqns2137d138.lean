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

theorem resolve_params_zero (ps : (List KParam)) (cs : NatScope) :
    __kayo_fn_resolve_params_fuel 0 ps cs = .timeout := rfl

theorem resolve_params_raw_succ (__k : Nat) (ps : (List KParam)) (cs : NatScope) :
    runFuel kayo_resolve_params_step (__k + 1) (.call_resolve_params ps cs) =
      tagOutcome kayo_resolve_paramsOut.ret_resolve_params (KayoProg.run (__kayo_body_resolve_params ps cs) (runFuel kayo_resolve_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_params ps cs) (runFuel kayo_resolve_params_step __k) kayo_resolve_paramsOut.ret_resolve_params

theorem resolve_params_succ (__k : Nat) (ps : (List KParam)) (cs : NatScope) :
    __kayo_fn_resolve_params_fuel (__k + 1) ps cs = KayoProg.run (__kayo_body_resolve_params ps cs) (runFuel kayo_resolve_params_step __k) := by
  unfold __kayo_fn_resolve_params_fuel
  rw [resolve_params_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_params ps cs) (runFuel kayo_resolve_params_step __k) <;> rfl

theorem resolve_params_dispatch (__k : Nat) (ps : (List KParam)) (cs : NatScope) :
    runFuel kayo_resolve_params_step __k (.call_resolve_params ps cs) = tagOutcome kayo_resolve_paramsOut.ret_resolve_params (__kayo_fn_resolve_params_fuel __k ps cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_params_raw_succ, resolve_params_succ]

theorem resolve_params_return_tag (__k : Nat) (ps : (List KParam)) (cs : NatScope) (__out : kayo_resolve_paramsOut)
    (__h : runFuel kayo_resolve_params_step __k (.call_resolve_params ps cs) = .ok __out) :
    ∃ __v : (Except String (List KParam)), __out = .ret_resolve_params __v ∧ __kayo_fn_resolve_params_fuel __k ps cs = .ok __v := by
  rw [resolve_params_dispatch] at __h
  cases __r : __kayo_fn_resolve_params_fuel __k ps cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_params_request_eval {ε : Type} (__k : Nat) (ps : (List KParam)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_params (ε := ε) ps cs) (runFuel kayo_resolve_params_step __k) =
      match __kayo_fn_resolve_params_fuel __k ps cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_params_dispatch]
  cases __kayo_fn_resolve_params_fuel __k ps cs <;> rfl

theorem resolve_params_request_run (__k : Nat) (ps : (List KParam)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_params (ε := Empty) ps cs) (runFuel kayo_resolve_params_step __k) = __kayo_fn_resolve_params_fuel __k ps cs := by
  unfold KayoProg.run
  rw [resolve_params_request_eval]
  cases __kayo_fn_resolve_params_fuel __k ps cs <;> rfl


theorem v2_requal_type_zero (t : KType) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_type_fuel 0 t ren = .timeout := rfl

theorem v2_requal_type_raw_succ (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step (__k + 1) (.call_v2_requal_type t ren) =
      tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_type (KayoProg.run (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k) kayo_v2_requal_typeOut.ret_v2_requal_type

theorem v2_requal_type_succ (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_type_fuel (__k + 1) t ren = KayoProg.run (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k) := by
  unfold __kayo_fn_v2_requal_type_fuel
  rw [v2_requal_type_raw_succ]
  cases KayoProg.run (__kayo_body_v2_requal_type t ren) (runFuel kayo_v2_requal_type_step __k) <;> rfl

theorem v2_requal_type_dispatch (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step __k (.call_v2_requal_type t ren) = tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_type (__kayo_fn_v2_requal_type_fuel __k t ren) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_requal_type_raw_succ, v2_requal_type_succ]

theorem v2_requal_type_return_tag (__k : Nat) (t : KType) (ren : (KayoMap String String)) (__out : kayo_v2_requal_typeOut)
    (__h : runFuel kayo_v2_requal_type_step __k (.call_v2_requal_type t ren) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_requal_type __v ∧ __kayo_fn_v2_requal_type_fuel __k t ren = .ok __v := by
  rw [v2_requal_type_dispatch] at __h
  cases __r : __kayo_fn_v2_requal_type_fuel __k t ren <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_requal_type_request_eval {ε : Type} (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    KayoProg.eval (__kayo_req_v2_requal_type (ε := ε) t ren) (runFuel kayo_v2_requal_type_step __k) =
      match __kayo_fn_v2_requal_type_fuel __k t ren with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_requal_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_requal_type_dispatch]
  cases __kayo_fn_v2_requal_type_fuel __k t ren <;> rfl

theorem v2_requal_type_request_run (__k : Nat) (t : KType) (ren : (KayoMap String String)) :
    KayoProg.run (__kayo_req_v2_requal_type (ε := Empty) t ren) (runFuel kayo_v2_requal_type_step __k) = __kayo_fn_v2_requal_type_fuel __k t ren := by
  unfold KayoProg.run
  rw [v2_requal_type_request_eval]
  cases __kayo_fn_v2_requal_type_fuel __k t ren <;> rfl


theorem v2_requal_types_zero (ts : KTypeList) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_types_fuel 0 ts ren = .timeout := rfl

theorem v2_requal_types_raw_succ (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step (__k + 1) (.call_v2_requal_types ts ren) =
      tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_types (KayoProg.run (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k) kayo_v2_requal_typeOut.ret_v2_requal_types

theorem v2_requal_types_succ (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    __kayo_fn_v2_requal_types_fuel (__k + 1) ts ren = KayoProg.run (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k) := by
  unfold __kayo_fn_v2_requal_types_fuel
  rw [v2_requal_types_raw_succ]
  cases KayoProg.run (__kayo_body_v2_requal_types ts ren) (runFuel kayo_v2_requal_type_step __k) <;> rfl

theorem v2_requal_types_dispatch (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    runFuel kayo_v2_requal_type_step __k (.call_v2_requal_types ts ren) = tagOutcome kayo_v2_requal_typeOut.ret_v2_requal_types (__kayo_fn_v2_requal_types_fuel __k ts ren) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_requal_types_raw_succ, v2_requal_types_succ]

theorem v2_requal_types_return_tag (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) (__out : kayo_v2_requal_typeOut)
    (__h : runFuel kayo_v2_requal_type_step __k (.call_v2_requal_types ts ren) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_requal_types __v ∧ __kayo_fn_v2_requal_types_fuel __k ts ren = .ok __v := by
  rw [v2_requal_types_dispatch] at __h
  cases __r : __kayo_fn_v2_requal_types_fuel __k ts ren <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_requal_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    KayoProg.eval (__kayo_req_v2_requal_types (ε := ε) ts ren) (runFuel kayo_v2_requal_type_step __k) =
      match __kayo_fn_v2_requal_types_fuel __k ts ren with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_requal_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_requal_types_dispatch]
  cases __kayo_fn_v2_requal_types_fuel __k ts ren <;> rfl

theorem v2_requal_types_request_run (__k : Nat) (ts : KTypeList) (ren : (KayoMap String String)) :
    KayoProg.run (__kayo_req_v2_requal_types (ε := Empty) ts ren) (runFuel kayo_v2_requal_type_step __k) = __kayo_fn_v2_requal_types_fuel __k ts ren := by
  unfold KayoProg.run
  rw [v2_requal_types_request_eval]
  cases __kayo_fn_v2_requal_types_fuel __k ts ren <;> rfl


end KayoSpec
