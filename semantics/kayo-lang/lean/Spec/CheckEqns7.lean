module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem merge_type_lists_zero (xs : KTypeList) (ys : KTypeList) :
    __kayo_fn_merge_type_lists_fuel 0 xs ys = .timeout := rfl

theorem merge_type_lists_raw_succ (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    runFuel kayo_merge_type_lists_step (__k + 1) (.call_merge_type_lists xs ys) =
      tagOutcome kayo_merge_type_listsOut.ret_merge_type_lists (KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k) kayo_merge_type_listsOut.ret_merge_type_lists

theorem merge_type_lists_succ (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    __kayo_fn_merge_type_lists_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k) := by
  unfold __kayo_fn_merge_type_lists_fuel
  rw [merge_type_lists_raw_succ]
  cases KayoProg.run (__kayo_body_merge_type_lists xs ys) (runFuel kayo_merge_type_lists_step __k) <;> rfl

theorem merge_type_lists_dispatch (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    runFuel kayo_merge_type_lists_step __k (.call_merge_type_lists xs ys) = tagOutcome kayo_merge_type_listsOut.ret_merge_type_lists (__kayo_fn_merge_type_lists_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [merge_type_lists_raw_succ, merge_type_lists_succ]

theorem merge_type_lists_return_tag (__k : Nat) (xs : KTypeList) (ys : KTypeList) (__out : kayo_merge_type_listsOut)
    (__h : runFuel kayo_merge_type_lists_step __k (.call_merge_type_lists xs ys) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_merge_type_lists __v ∧ __kayo_fn_merge_type_lists_fuel __k xs ys = .ok __v := by
  rw [merge_type_lists_dispatch] at __h
  cases __r : __kayo_fn_merge_type_lists_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem merge_type_lists_request_eval {ε : Type} (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    KayoProg.eval (__kayo_req_merge_type_lists (ε := ε) xs ys) (runFuel kayo_merge_type_lists_step __k) =
      match __kayo_fn_merge_type_lists_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_merge_type_lists KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, merge_type_lists_dispatch]
  cases __kayo_fn_merge_type_lists_fuel __k xs ys <;> rfl

theorem merge_type_lists_request_run (__k : Nat) (xs : KTypeList) (ys : KTypeList) :
    KayoProg.run (__kayo_req_merge_type_lists (ε := Empty) xs ys) (runFuel kayo_merge_type_lists_step __k) = __kayo_fn_merge_type_lists_fuel __k xs ys := by
  unfold KayoProg.run
  rw [merge_type_lists_request_eval]
  cases __kayo_fn_merge_type_lists_fuel __k xs ys <;> rfl


theorem merge_components_zero (a : KType) (b : KType) :
    __kayo_fn_merge_components_fuel 0 a b = .timeout := rfl

theorem merge_components_raw_succ (__k : Nat) (a : KType) (b : KType) :
    runFuel kayo_merge_type_lists_step (__k + 1) (.call_merge_components a b) =
      tagOutcome kayo_merge_type_listsOut.ret_merge_components (KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k) kayo_merge_type_listsOut.ret_merge_components

theorem merge_components_succ (__k : Nat) (a : KType) (b : KType) :
    __kayo_fn_merge_components_fuel (__k + 1) a b = KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k) := by
  unfold __kayo_fn_merge_components_fuel
  rw [merge_components_raw_succ]
  cases KayoProg.run (__kayo_body_merge_components a b) (runFuel kayo_merge_type_lists_step __k) <;> rfl

theorem merge_components_dispatch (__k : Nat) (a : KType) (b : KType) :
    runFuel kayo_merge_type_lists_step __k (.call_merge_components a b) = tagOutcome kayo_merge_type_listsOut.ret_merge_components (__kayo_fn_merge_components_fuel __k a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [merge_components_raw_succ, merge_components_succ]

theorem merge_components_return_tag (__k : Nat) (a : KType) (b : KType) (__out : kayo_merge_type_listsOut)
    (__h : runFuel kayo_merge_type_lists_step __k (.call_merge_components a b) = .ok __out) :
    ∃ __v : KType, __out = .ret_merge_components __v ∧ __kayo_fn_merge_components_fuel __k a b = .ok __v := by
  rw [merge_components_dispatch] at __h
  cases __r : __kayo_fn_merge_components_fuel __k a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem merge_components_request_eval {ε : Type} (__k : Nat) (a : KType) (b : KType) :
    KayoProg.eval (__kayo_req_merge_components (ε := ε) a b) (runFuel kayo_merge_type_lists_step __k) =
      match __kayo_fn_merge_components_fuel __k a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_merge_components KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, merge_components_dispatch]
  cases __kayo_fn_merge_components_fuel __k a b <;> rfl

theorem merge_components_request_run (__k : Nat) (a : KType) (b : KType) :
    KayoProg.run (__kayo_req_merge_components (ε := Empty) a b) (runFuel kayo_merge_type_lists_step __k) = __kayo_fn_merge_components_fuel __k a b := by
  unfold KayoProg.run
  rw [merge_components_request_eval]
  cases __kayo_fn_merge_components_fuel __k a b <;> rfl


theorem unify_type_zero (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_type_fuel 0 formal actual inferred = .timeout := rfl

theorem unify_type_raw_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_type formal actual inferred) =
      tagOutcome kayo_unify_typeOut.ret_unify_type (KayoProg.run (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_type

theorem unify_type_succ (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_type_fuel (__k + 1) formal actual inferred = KayoProg.run (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_type_fuel
  rw [unify_type_raw_succ]
  cases KayoProg.run (__kayo_body_unify_type formal actual inferred) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_type_dispatch (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred) = tagOutcome kayo_unify_typeOut.ret_unify_type (__kayo_fn_unify_type_fuel __k formal actual inferred) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_type_raw_succ, unify_type_succ]

theorem unify_type_return_tag (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_type formal actual inferred) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_type __v ∧ __kayo_fn_unify_type_fuel __k formal actual inferred = .ok __v := by
  rw [unify_type_dispatch] at __h
  cases __r : __kayo_fn_unify_type_fuel __k formal actual inferred <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_type_request_eval {ε : Type} (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_unify_type (ε := ε) formal actual inferred) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_type_fuel __k formal actual inferred with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_type_dispatch]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred <;> rfl

theorem unify_type_request_run (__k : Nat) (formal : KType) (actual : KType) (inferred : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_unify_type (ε := Empty) formal actual inferred) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_type_fuel __k formal actual inferred := by
  unfold KayoProg.run
  rw [unify_type_request_eval]
  cases __kayo_fn_unify_type_fuel __k formal actual inferred <;> rfl


theorem unify_types_zero (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_types_fuel 0 xs ys inferred = .timeout := rfl

theorem unify_types_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step (__k + 1) (.call_unify_types xs ys inferred) =
      tagOutcome kayo_unify_typeOut.ret_unify_types (KayoProg.run (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k) kayo_unify_typeOut.ret_unify_types

theorem unify_types_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    __kayo_fn_unify_types_fuel (__k + 1) xs ys inferred = KayoProg.run (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k) := by
  unfold __kayo_fn_unify_types_fuel
  rw [unify_types_raw_succ]
  cases KayoProg.run (__kayo_body_unify_types xs ys inferred) (runFuel kayo_unify_type_step __k) <;> rfl

theorem unify_types_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred) = tagOutcome kayo_unify_typeOut.ret_unify_types (__kayo_fn_unify_types_fuel __k xs ys inferred) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unify_types_raw_succ, unify_types_succ]

theorem unify_types_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) (__out : kayo_unify_typeOut)
    (__h : runFuel kayo_unify_type_step __k (.call_unify_types xs ys inferred) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_unify_types __v ∧ __kayo_fn_unify_types_fuel __k xs ys inferred = .ok __v := by
  rw [unify_types_dispatch] at __h
  cases __r : __kayo_fn_unify_types_fuel __k xs ys inferred <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unify_types_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_unify_types (ε := ε) xs ys inferred) (runFuel kayo_unify_type_step __k) =
      match __kayo_fn_unify_types_fuel __k xs ys inferred with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unify_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unify_types_dispatch]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred <;> rfl

theorem unify_types_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (inferred : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_unify_types (ε := Empty) xs ys inferred) (runFuel kayo_unify_type_step __k) = __kayo_fn_unify_types_fuel __k xs ys inferred := by
  unfold KayoProg.run
  rw [unify_types_request_eval]
  cases __kayo_fn_unify_types_fuel __k xs ys inferred <;> rfl


end KayoSpec
