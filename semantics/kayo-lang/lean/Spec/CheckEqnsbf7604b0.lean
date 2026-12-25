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

theorem resolve_param_list_zero (ps : KGenericParamList) (cs : NatScope) :
    __kayo_fn_resolve_param_list_fuel 0 ps cs = .timeout := rfl

theorem resolve_param_list_raw_succ (__k : Nat) (ps : KGenericParamList) (cs : NatScope) :
    runFuel kayo_resolve_param_list_step (__k + 1) (.call_resolve_param_list ps cs) =
      tagOutcome kayo_resolve_param_listOut.ret_resolve_param_list (KayoProg.run (__kayo_body_resolve_param_list ps cs) (runFuel kayo_resolve_param_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_param_list ps cs) (runFuel kayo_resolve_param_list_step __k) kayo_resolve_param_listOut.ret_resolve_param_list

theorem resolve_param_list_succ (__k : Nat) (ps : KGenericParamList) (cs : NatScope) :
    __kayo_fn_resolve_param_list_fuel (__k + 1) ps cs = KayoProg.run (__kayo_body_resolve_param_list ps cs) (runFuel kayo_resolve_param_list_step __k) := by
  unfold __kayo_fn_resolve_param_list_fuel
  rw [resolve_param_list_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_param_list ps cs) (runFuel kayo_resolve_param_list_step __k) <;> rfl

theorem resolve_param_list_dispatch (__k : Nat) (ps : KGenericParamList) (cs : NatScope) :
    runFuel kayo_resolve_param_list_step __k (.call_resolve_param_list ps cs) = tagOutcome kayo_resolve_param_listOut.ret_resolve_param_list (__kayo_fn_resolve_param_list_fuel __k ps cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_param_list_raw_succ, resolve_param_list_succ]

theorem resolve_param_list_return_tag (__k : Nat) (ps : KGenericParamList) (cs : NatScope) (__out : kayo_resolve_param_listOut)
    (__h : runFuel kayo_resolve_param_list_step __k (.call_resolve_param_list ps cs) = .ok __out) :
    ∃ __v : (Except String KGenericParamList), __out = .ret_resolve_param_list __v ∧ __kayo_fn_resolve_param_list_fuel __k ps cs = .ok __v := by
  rw [resolve_param_list_dispatch] at __h
  cases __r : __kayo_fn_resolve_param_list_fuel __k ps cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_param_list_request_eval {ε : Type} (__k : Nat) (ps : KGenericParamList) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_param_list (ε := ε) ps cs) (runFuel kayo_resolve_param_list_step __k) =
      match __kayo_fn_resolve_param_list_fuel __k ps cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_param_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_param_list_dispatch]
  cases __kayo_fn_resolve_param_list_fuel __k ps cs <;> rfl

theorem resolve_param_list_request_run (__k : Nat) (ps : KGenericParamList) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_param_list (ε := Empty) ps cs) (runFuel kayo_resolve_param_list_step __k) = __kayo_fn_resolve_param_list_fuel __k ps cs := by
  unfold KayoProg.run
  rw [resolve_param_list_request_eval]
  cases __kayo_fn_resolve_param_list_fuel __k ps cs <;> rfl


theorem try_ok_tape_diffs_zero (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel 0 ds = .timeout := rfl

theorem try_ok_tape_diffs_raw_succ (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step (__k + 1) (.call_try_ok_tape_diffs ds) =
      tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs

theorem try_ok_tape_diffs_succ (__k : Nat) (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel (__k + 1) ds = KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) := by
  unfold __kayo_fn_try_ok_tape_diffs_fuel
  rw [try_ok_tape_diffs_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) <;> rfl

theorem try_ok_tape_diffs_dispatch (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (__kayo_fn_try_ok_tape_diffs_fuel __k ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tape_diffs_raw_succ, try_ok_tape_diffs_succ]

theorem try_ok_tape_diffs_return_tag (__k : Nat) (ds : (List KTapeDiff)) (__out : kayo_try_ok_tape_diffsOut)
    (__h : runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tape_diffs __v ∧ __kayo_fn_try_ok_tape_diffs_fuel __k ds = .ok __v := by
  rw [try_ok_tape_diffs_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tape_diffs_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.eval (__kayo_req_try_ok_tape_diffs (ε := ε) ds) (runFuel kayo_try_ok_tape_diffs_step __k) =
      match __kayo_fn_try_ok_tape_diffs_fuel __k ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tape_diffs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tape_diffs_dispatch]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl

theorem try_ok_tape_diffs_request_run (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.run (__kayo_req_try_ok_tape_diffs (ε := Empty) ds) (runFuel kayo_try_ok_tape_diffs_step __k) = __kayo_fn_try_ok_tape_diffs_fuel __k ds := by
  unfold KayoProg.run
  rw [try_ok_tape_diffs_request_eval]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl


theorem try_ok_attrs_zero (attrs : (List KAttr)) :
    __kayo_fn_try_ok_attrs_fuel 0 attrs = .timeout := rfl

theorem try_ok_attrs_raw_succ (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_try_ok_attrs_step (__k + 1) (.call_try_ok_attrs attrs) =
      tagOutcome kayo_try_ok_attrsOut.ret_try_ok_attrs (KayoProg.run (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k) kayo_try_ok_attrsOut.ret_try_ok_attrs

theorem try_ok_attrs_succ (__k : Nat) (attrs : (List KAttr)) :
    __kayo_fn_try_ok_attrs_fuel (__k + 1) attrs = KayoProg.run (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k) := by
  unfold __kayo_fn_try_ok_attrs_fuel
  rw [try_ok_attrs_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_attrs attrs) (runFuel kayo_try_ok_attrs_step __k) <;> rfl

theorem try_ok_attrs_dispatch (__k : Nat) (attrs : (List KAttr)) :
    runFuel kayo_try_ok_attrs_step __k (.call_try_ok_attrs attrs) = tagOutcome kayo_try_ok_attrsOut.ret_try_ok_attrs (__kayo_fn_try_ok_attrs_fuel __k attrs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_attrs_raw_succ, try_ok_attrs_succ]

theorem try_ok_attrs_return_tag (__k : Nat) (attrs : (List KAttr)) (__out : kayo_try_ok_attrsOut)
    (__h : runFuel kayo_try_ok_attrs_step __k (.call_try_ok_attrs attrs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_attrs __v ∧ __kayo_fn_try_ok_attrs_fuel __k attrs = .ok __v := by
  rw [try_ok_attrs_dispatch] at __h
  cases __r : __kayo_fn_try_ok_attrs_fuel __k attrs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_attrs_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.eval (__kayo_req_try_ok_attrs (ε := ε) attrs) (runFuel kayo_try_ok_attrs_step __k) =
      match __kayo_fn_try_ok_attrs_fuel __k attrs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_attrs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_attrs_dispatch]
  cases __kayo_fn_try_ok_attrs_fuel __k attrs <;> rfl

theorem try_ok_attrs_request_run (__k : Nat) (attrs : (List KAttr)) :
    KayoProg.run (__kayo_req_try_ok_attrs (ε := Empty) attrs) (runFuel kayo_try_ok_attrs_step __k) = __kayo_fn_try_ok_attrs_fuel __k attrs := by
  unfold KayoProg.run
  rw [try_ok_attrs_request_eval]
  cases __kayo_fn_try_ok_attrs_fuel __k attrs <;> rfl


end KayoSpec
