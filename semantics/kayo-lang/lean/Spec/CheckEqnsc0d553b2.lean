module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem substitute_type_zero (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel 0 t subst = .timeout := rfl

theorem substitute_type_raw_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_type_step (__k + 1) (.call_substitute_type t subst) =
      tagOutcome kayo_substitute_typeOut.ret_substitute_type (KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_type_step __k) kayo_substitute_typeOut.ret_substitute_type

theorem substitute_type_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel (__k + 1) t subst = KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_type_step __k) := by
  unfold __kayo_fn_substitute_type_fuel
  rw [substitute_type_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_type_step __k) <;> rfl

theorem substitute_type_dispatch (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_type_step __k (.call_substitute_type t subst) = tagOutcome kayo_substitute_typeOut.ret_substitute_type (__kayo_fn_substitute_type_fuel __k t subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_type_raw_succ, substitute_type_succ]

theorem substitute_type_return_tag (__k : Nat) (t : KType) (subst : (KayoMap String KType)) (__out : kayo_substitute_typeOut)
    (__h : runFuel kayo_substitute_type_step __k (.call_substitute_type t subst) = .ok __out) :
    ∃ __v : KType, __out = .ret_substitute_type __v ∧ __kayo_fn_substitute_type_fuel __k t subst = .ok __v := by
  rw [substitute_type_dispatch] at __h
  cases __r : __kayo_fn_substitute_type_fuel __k t subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_type_request_eval {ε : Type} (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_type (ε := ε) t subst) (runFuel kayo_substitute_type_step __k) =
      match __kayo_fn_substitute_type_fuel __k t subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_type_dispatch]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl

theorem substitute_type_request_run (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_type (ε := Empty) t subst) (runFuel kayo_substitute_type_step __k) = __kayo_fn_substitute_type_fuel __k t subst := by
  unfold KayoProg.run
  rw [substitute_type_request_eval]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl


theorem substitute_types_zero (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel 0 ts subst = .timeout := rfl

theorem substitute_types_raw_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_type_step (__k + 1) (.call_substitute_types ts subst) =
      tagOutcome kayo_substitute_typeOut.ret_substitute_types (KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_type_step __k) kayo_substitute_typeOut.ret_substitute_types

theorem substitute_types_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel (__k + 1) ts subst = KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_type_step __k) := by
  unfold __kayo_fn_substitute_types_fuel
  rw [substitute_types_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_type_step __k) <;> rfl

theorem substitute_types_dispatch (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_type_step __k (.call_substitute_types ts subst) = tagOutcome kayo_substitute_typeOut.ret_substitute_types (__kayo_fn_substitute_types_fuel __k ts subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_types_raw_succ, substitute_types_succ]

theorem substitute_types_return_tag (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) (__out : kayo_substitute_typeOut)
    (__h : runFuel kayo_substitute_type_step __k (.call_substitute_types ts subst) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_substitute_types __v ∧ __kayo_fn_substitute_types_fuel __k ts subst = .ok __v := by
  rw [substitute_types_dispatch] at __h
  cases __r : __kayo_fn_substitute_types_fuel __k ts subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_types (ε := ε) ts subst) (runFuel kayo_substitute_type_step __k) =
      match __kayo_fn_substitute_types_fuel __k ts subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_types_dispatch]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl

theorem substitute_types_request_run (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_types (ε := Empty) ts subst) (runFuel kayo_substitute_type_step __k) = __kayo_fn_substitute_types_fuel __k ts subst := by
  unfold KayoProg.run
  rw [substitute_types_request_eval]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl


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
