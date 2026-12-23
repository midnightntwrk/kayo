module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_grammar_vars_zip_zero (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    __kayo_fn_bind_grammar_vars_zip_fuel 0 vs ts env untyped = .timeout := rfl

theorem bind_grammar_vars_zip_raw_succ (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    runFuel kayo_bind_grammar_vars_zip_step (__k + 1) (.call_bind_grammar_vars_zip vs ts env untyped) =
      tagOutcome kayo_bind_grammar_vars_zipOut.ret_bind_grammar_vars_zip (KayoProg.run (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) kayo_bind_grammar_vars_zipOut.ret_bind_grammar_vars_zip

theorem bind_grammar_vars_zip_succ (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    __kayo_fn_bind_grammar_vars_zip_fuel (__k + 1) vs ts env untyped = KayoProg.run (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) := by
  unfold __kayo_fn_bind_grammar_vars_zip_fuel
  rw [bind_grammar_vars_zip_raw_succ]
  cases KayoProg.run (__kayo_body_bind_grammar_vars_zip vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) <;> rfl

theorem bind_grammar_vars_zip_dispatch (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    runFuel kayo_bind_grammar_vars_zip_step __k (.call_bind_grammar_vars_zip vs ts env untyped) = tagOutcome kayo_bind_grammar_vars_zipOut.ret_bind_grammar_vars_zip (__kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_grammar_vars_zip_raw_succ, bind_grammar_vars_zip_succ]

theorem bind_grammar_vars_zip_return_tag (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (__out : kayo_bind_grammar_vars_zipOut)
    (__h : runFuel kayo_bind_grammar_vars_zip_step __k (.call_bind_grammar_vars_zip vs ts env untyped) = .ok __out) :
    ∃ __v : (CheckEnv × (KayoSet String)), __out = .ret_bind_grammar_vars_zip __v ∧ __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped = .ok __v := by
  rw [bind_grammar_vars_zip_dispatch] at __h
  cases __r : __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_grammar_vars_zip_request_eval {ε : Type} (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    KayoProg.eval (__kayo_req_bind_grammar_vars_zip (ε := ε) vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) =
      match __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_grammar_vars_zip KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_grammar_vars_zip_dispatch]
  cases __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped <;> rfl

theorem bind_grammar_vars_zip_request_run (__k : Nat) (vs : (List String)) (ts : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) :
    KayoProg.run (__kayo_req_bind_grammar_vars_zip (ε := Empty) vs ts env untyped) (runFuel kayo_bind_grammar_vars_zip_step __k) = __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped := by
  unfold KayoProg.run
  rw [bind_grammar_vars_zip_request_eval]
  cases __kayo_fn_bind_grammar_vars_zip_fuel __k vs ts env untyped <;> rfl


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


end KayoSpec
