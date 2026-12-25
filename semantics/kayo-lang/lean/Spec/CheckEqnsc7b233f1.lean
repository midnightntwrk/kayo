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

theorem pattern_machine_zero (pat : KPat) :
    __kayo_fn_pattern_machine_fuel 0 pat = .timeout := rfl

theorem pattern_machine_raw_succ (__k : Nat) (pat : KPat) :
    runFuel kayo_pattern_machine_step (__k + 1) (.call_pattern_machine pat) =
      tagOutcome kayo_pattern_machineOut.ret_pattern_machine (KayoProg.run (__kayo_body_pattern_machine pat) (runFuel kayo_pattern_machine_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pattern_machine pat) (runFuel kayo_pattern_machine_step __k) kayo_pattern_machineOut.ret_pattern_machine

theorem pattern_machine_succ (__k : Nat) (pat : KPat) :
    __kayo_fn_pattern_machine_fuel (__k + 1) pat = KayoProg.run (__kayo_body_pattern_machine pat) (runFuel kayo_pattern_machine_step __k) := by
  unfold __kayo_fn_pattern_machine_fuel
  rw [pattern_machine_raw_succ]
  cases KayoProg.run (__kayo_body_pattern_machine pat) (runFuel kayo_pattern_machine_step __k) <;> rfl

theorem pattern_machine_dispatch (__k : Nat) (pat : KPat) :
    runFuel kayo_pattern_machine_step __k (.call_pattern_machine pat) = tagOutcome kayo_pattern_machineOut.ret_pattern_machine (__kayo_fn_pattern_machine_fuel __k pat) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pattern_machine_raw_succ, pattern_machine_succ]

theorem pattern_machine_return_tag (__k : Nat) (pat : KPat) (__out : kayo_pattern_machineOut)
    (__h : runFuel kayo_pattern_machine_step __k (.call_pattern_machine pat) = .ok __out) :
    ∃ __v : String, __out = .ret_pattern_machine __v ∧ __kayo_fn_pattern_machine_fuel __k pat = .ok __v := by
  rw [pattern_machine_dispatch] at __h
  cases __r : __kayo_fn_pattern_machine_fuel __k pat <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pattern_machine_request_eval {ε : Type} (__k : Nat) (pat : KPat) :
    KayoProg.eval (__kayo_req_pattern_machine (ε := ε) pat) (runFuel kayo_pattern_machine_step __k) =
      match __kayo_fn_pattern_machine_fuel __k pat with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pattern_machine KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pattern_machine_dispatch]
  cases __kayo_fn_pattern_machine_fuel __k pat <;> rfl

theorem pattern_machine_request_run (__k : Nat) (pat : KPat) :
    KayoProg.run (__kayo_req_pattern_machine (ε := Empty) pat) (runFuel kayo_pattern_machine_step __k) = __kayo_fn_pattern_machine_fuel __k pat := by
  unfold KayoProg.run
  rw [pattern_machine_request_eval]
  cases __kayo_fn_pattern_machine_fuel __k pat <;> rfl


theorem without_generic_traces_zero (t : KType) :
    __kayo_fn_without_generic_traces_fuel 0 t = .timeout := rfl

theorem without_generic_traces_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_without_generic_traces_step (__k + 1) (.call_without_generic_traces t) =
      tagOutcome kayo_without_generic_tracesOut.ret_without_generic_traces (KayoProg.run (__kayo_body_without_generic_traces t) (runFuel kayo_without_generic_traces_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_without_generic_traces t) (runFuel kayo_without_generic_traces_step __k) kayo_without_generic_tracesOut.ret_without_generic_traces

theorem without_generic_traces_succ (__k : Nat) (t : KType) :
    __kayo_fn_without_generic_traces_fuel (__k + 1) t = KayoProg.run (__kayo_body_without_generic_traces t) (runFuel kayo_without_generic_traces_step __k) := by
  unfold __kayo_fn_without_generic_traces_fuel
  rw [without_generic_traces_raw_succ]
  cases KayoProg.run (__kayo_body_without_generic_traces t) (runFuel kayo_without_generic_traces_step __k) <;> rfl

theorem without_generic_traces_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_without_generic_traces_step __k (.call_without_generic_traces t) = tagOutcome kayo_without_generic_tracesOut.ret_without_generic_traces (__kayo_fn_without_generic_traces_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [without_generic_traces_raw_succ, without_generic_traces_succ]

theorem without_generic_traces_return_tag (__k : Nat) (t : KType) (__out : kayo_without_generic_tracesOut)
    (__h : runFuel kayo_without_generic_traces_step __k (.call_without_generic_traces t) = .ok __out) :
    ∃ __v : KType, __out = .ret_without_generic_traces __v ∧ __kayo_fn_without_generic_traces_fuel __k t = .ok __v := by
  rw [without_generic_traces_dispatch] at __h
  cases __r : __kayo_fn_without_generic_traces_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem without_generic_traces_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_without_generic_traces (ε := ε) t) (runFuel kayo_without_generic_traces_step __k) =
      match __kayo_fn_without_generic_traces_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_without_generic_traces KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, without_generic_traces_dispatch]
  cases __kayo_fn_without_generic_traces_fuel __k t <;> rfl

theorem without_generic_traces_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_without_generic_traces (ε := Empty) t) (runFuel kayo_without_generic_traces_step __k) = __kayo_fn_without_generic_traces_fuel __k t := by
  unfold KayoProg.run
  rw [without_generic_traces_request_eval]
  cases __kayo_fn_without_generic_traces_fuel __k t <;> rfl


theorem resolve_state_typed_zero (s : KStateExpr) (vs : (List KVariantDecl)) (env : CheckEnv) :
    __kayo_fn_resolve_state_typed_fuel 0 s vs env = .timeout := rfl

theorem resolve_state_typed_raw_succ (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) (env : CheckEnv) :
    runFuel kayo_resolve_state_typed_step (__k + 1) (.call_resolve_state_typed s vs env) =
      tagOutcome kayo_resolve_state_typedOut.ret_resolve_state_typed (KayoProg.run (__kayo_body_resolve_state_typed s vs env) (runFuel kayo_resolve_state_typed_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_state_typed s vs env) (runFuel kayo_resolve_state_typed_step __k) kayo_resolve_state_typedOut.ret_resolve_state_typed

theorem resolve_state_typed_succ (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) (env : CheckEnv) :
    __kayo_fn_resolve_state_typed_fuel (__k + 1) s vs env = KayoProg.run (__kayo_body_resolve_state_typed s vs env) (runFuel kayo_resolve_state_typed_step __k) := by
  unfold __kayo_fn_resolve_state_typed_fuel
  rw [resolve_state_typed_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_state_typed s vs env) (runFuel kayo_resolve_state_typed_step __k) <;> rfl

theorem resolve_state_typed_dispatch (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) (env : CheckEnv) :
    runFuel kayo_resolve_state_typed_step __k (.call_resolve_state_typed s vs env) = tagOutcome kayo_resolve_state_typedOut.ret_resolve_state_typed (__kayo_fn_resolve_state_typed_fuel __k s vs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_state_typed_raw_succ, resolve_state_typed_succ]

theorem resolve_state_typed_return_tag (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) (env : CheckEnv) (__out : kayo_resolve_state_typedOut)
    (__h : runFuel kayo_resolve_state_typed_step __k (.call_resolve_state_typed s vs env) = .ok __out) :
    ∃ __v : KStateExpr, __out = .ret_resolve_state_typed __v ∧ __kayo_fn_resolve_state_typed_fuel __k s vs env = .ok __v := by
  rw [resolve_state_typed_dispatch] at __h
  cases __r : __kayo_fn_resolve_state_typed_fuel __k s vs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_state_typed_request_eval {ε : Type} (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_state_typed (ε := ε) s vs env) (runFuel kayo_resolve_state_typed_step __k) =
      match __kayo_fn_resolve_state_typed_fuel __k s vs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_state_typed KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_state_typed_dispatch]
  cases __kayo_fn_resolve_state_typed_fuel __k s vs env <;> rfl

theorem resolve_state_typed_request_run (__k : Nat) (s : KStateExpr) (vs : (List KVariantDecl)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_state_typed (ε := Empty) s vs env) (runFuel kayo_resolve_state_typed_step __k) = __kayo_fn_resolve_state_typed_fuel __k s vs env := by
  unfold KayoProg.run
  rw [resolve_state_typed_request_eval]
  cases __kayo_fn_resolve_state_typed_fuel __k s vs env <;> rfl


theorem v2_is_nat_form_zero (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_form_fuel 0 t consts = .timeout := rfl

theorem v2_is_nat_form_raw_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_form_step (__k + 1) (.call_v2_is_nat_form t consts) =
      tagOutcome kayo_v2_is_nat_formOut.ret_v2_is_nat_form (KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) kayo_v2_is_nat_formOut.ret_v2_is_nat_form

theorem v2_is_nat_form_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_form_fuel (__k + 1) t consts = KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) := by
  unfold __kayo_fn_v2_is_nat_form_fuel
  rw [v2_is_nat_form_raw_succ]
  cases KayoProg.run (__kayo_body_v2_is_nat_form t consts) (runFuel kayo_v2_is_nat_form_step __k) <;> rfl

theorem v2_is_nat_form_dispatch (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_form_step __k (.call_v2_is_nat_form t consts) = tagOutcome kayo_v2_is_nat_formOut.ret_v2_is_nat_form (__kayo_fn_v2_is_nat_form_fuel __k t consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_is_nat_form_raw_succ, v2_is_nat_form_succ]

theorem v2_is_nat_form_return_tag (__k : Nat) (t : KType) (consts : (KayoMap String Int)) (__out : kayo_v2_is_nat_formOut)
    (__h : runFuel kayo_v2_is_nat_form_step __k (.call_v2_is_nat_form t consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_is_nat_form __v ∧ __kayo_fn_v2_is_nat_form_fuel __k t consts = .ok __v := by
  rw [v2_is_nat_form_dispatch] at __h
  cases __r : __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_is_nat_form_request_eval {ε : Type} (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_is_nat_form (ε := ε) t consts) (runFuel kayo_v2_is_nat_form_step __k) =
      match __kayo_fn_v2_is_nat_form_fuel __k t consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_is_nat_form KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_is_nat_form_dispatch]
  cases __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rfl

theorem v2_is_nat_form_request_run (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_is_nat_form (ε := Empty) t consts) (runFuel kayo_v2_is_nat_form_step __k) = __kayo_fn_v2_is_nat_form_fuel __k t consts := by
  unfold KayoProg.run
  rw [v2_is_nat_form_request_eval]
  cases __kayo_fn_v2_is_nat_form_fuel __k t consts <;> rfl


end KayoSpec
