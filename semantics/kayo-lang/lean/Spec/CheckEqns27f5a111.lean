module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_types_zero (names : (List String)) (args : (List KType)) :
    __kayo_fn_bind_types_fuel 0 names args = .timeout := rfl

theorem bind_types_raw_succ (__k : Nat) (names : (List String)) (args : (List KType)) :
    runFuel kayo_bind_types_step (__k + 1) (.call_bind_types names args) =
      tagOutcome kayo_bind_typesOut.ret_bind_types (KayoProg.run (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k) kayo_bind_typesOut.ret_bind_types

theorem bind_types_succ (__k : Nat) (names : (List String)) (args : (List KType)) :
    __kayo_fn_bind_types_fuel (__k + 1) names args = KayoProg.run (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k) := by
  unfold __kayo_fn_bind_types_fuel
  rw [bind_types_raw_succ]
  cases KayoProg.run (__kayo_body_bind_types names args) (runFuel kayo_bind_types_step __k) <;> rfl

theorem bind_types_dispatch (__k : Nat) (names : (List String)) (args : (List KType)) :
    runFuel kayo_bind_types_step __k (.call_bind_types names args) = tagOutcome kayo_bind_typesOut.ret_bind_types (__kayo_fn_bind_types_fuel __k names args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_types_raw_succ, bind_types_succ]

theorem bind_types_return_tag (__k : Nat) (names : (List String)) (args : (List KType)) (__out : kayo_bind_typesOut)
    (__h : runFuel kayo_bind_types_step __k (.call_bind_types names args) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_bind_types __v ∧ __kayo_fn_bind_types_fuel __k names args = .ok __v := by
  rw [bind_types_dispatch] at __h
  cases __r : __kayo_fn_bind_types_fuel __k names args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_types_request_eval {ε : Type} (__k : Nat) (names : (List String)) (args : (List KType)) :
    KayoProg.eval (__kayo_req_bind_types (ε := ε) names args) (runFuel kayo_bind_types_step __k) =
      match __kayo_fn_bind_types_fuel __k names args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_types_dispatch]
  cases __kayo_fn_bind_types_fuel __k names args <;> rfl

theorem bind_types_request_run (__k : Nat) (names : (List String)) (args : (List KType)) :
    KayoProg.run (__kayo_req_bind_types (ε := Empty) names args) (runFuel kayo_bind_types_step __k) = __kayo_fn_bind_types_fuel __k names args := by
  unfold KayoProg.run
  rw [bind_types_request_eval]
  cases __kayo_fn_bind_types_fuel __k names args <;> rfl


theorem try_ok_field_inits_zero (fs : (List KFieldInit)) (t : Bool) :
    __kayo_fn_try_ok_field_inits_fuel 0 fs t = .timeout := rfl

theorem try_ok_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    runFuel kayo_try_ok_field_inits_step (__k + 1) (.call_try_ok_field_inits fs t) =
      tagOutcome kayo_try_ok_field_initsOut.ret_try_ok_field_inits (KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) kayo_try_ok_field_initsOut.ret_try_ok_field_inits

theorem try_ok_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    __kayo_fn_try_ok_field_inits_fuel (__k + 1) fs t = KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) := by
  unfold __kayo_fn_try_ok_field_inits_fuel
  rw [try_ok_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) <;> rfl

theorem try_ok_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    runFuel kayo_try_ok_field_inits_step __k (.call_try_ok_field_inits fs t) = tagOutcome kayo_try_ok_field_initsOut.ret_try_ok_field_inits (__kayo_fn_try_ok_field_inits_fuel __k fs t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_field_inits_raw_succ, try_ok_field_inits_succ]

theorem try_ok_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (t : Bool) (__out : kayo_try_ok_field_initsOut)
    (__h : runFuel kayo_try_ok_field_inits_step __k (.call_try_ok_field_inits fs t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_field_inits __v ∧ __kayo_fn_try_ok_field_inits_fuel __k fs t = .ok __v := by
  rw [try_ok_field_inits_dispatch] at __h
  cases __r : __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_field_inits (ε := ε) fs t) (runFuel kayo_try_ok_field_inits_step __k) =
      match __kayo_fn_try_ok_field_inits_fuel __k fs t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_field_inits_dispatch]
  cases __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rfl

theorem try_ok_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_field_inits (ε := Empty) fs t) (runFuel kayo_try_ok_field_inits_step __k) = __kayo_fn_try_ok_field_inits_fuel __k fs t := by
  unfold KayoProg.run
  rw [try_ok_field_inits_request_eval]
  cases __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rfl


theorem desugar_attrs_pipes_zero (attrs : (List KAttr)) :
    __kayo_fn_desugar_attrs_pipes_fuel 0 attrs = .timeout := rfl

theorem desugar_attrs_pipes_raw_succ (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_desugar_attrs_pipes_step (__k + 1) (.call_desugar_attrs_pipes attrs) =
      tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (KayoProg.run (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k) kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes

theorem desugar_attrs_pipes_succ (__k : Nat) (attrs : (List KAttr)) :
    __kayo_fn_desugar_attrs_pipes_fuel (__k + 1) attrs = KayoProg.run (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k) := by
  unfold __kayo_fn_desugar_attrs_pipes_fuel
  rw [desugar_attrs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_attrs_pipes attrs) (runFuel kayo_desugar_attrs_pipes_step __k) <;> rfl

theorem desugar_attrs_pipes_dispatch (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs) = tagOutcome kayo_desugar_attrs_pipesOut.ret_desugar_attrs_pipes (__kayo_fn_desugar_attrs_pipes_fuel __k attrs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_attrs_pipes_raw_succ, desugar_attrs_pipes_succ]

theorem desugar_attrs_pipes_return_tag (__k : Nat) (attrs : (List KAttr)) (__out : kayo_desugar_attrs_pipesOut)
    (__h : runFuel kayo_desugar_attrs_pipes_step __k (.call_desugar_attrs_pipes attrs) = .ok __out) :
    ∃ __v : (Except String (List KAttr)), __out = .ret_desugar_attrs_pipes __v ∧ __kayo_fn_desugar_attrs_pipes_fuel __k attrs = .ok __v := by
  rw [desugar_attrs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_attrs_pipes_fuel __k attrs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_attrs_pipes_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.eval (__kayo_req_desugar_attrs_pipes (ε := ε) attrs) (runFuel kayo_desugar_attrs_pipes_step __k) =
      match __kayo_fn_desugar_attrs_pipes_fuel __k attrs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_attrs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_attrs_pipes_dispatch]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs <;> rfl

theorem desugar_attrs_pipes_request_run (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.run (__kayo_req_desugar_attrs_pipes (ε := Empty) attrs) (runFuel kayo_desugar_attrs_pipes_step __k) = __kayo_fn_desugar_attrs_pipes_fuel __k attrs := by
  unfold KayoProg.run
  rw [desugar_attrs_pipes_request_eval]
  cases __kayo_fn_desugar_attrs_pipes_fuel __k attrs <;> rfl


end KayoSpec
