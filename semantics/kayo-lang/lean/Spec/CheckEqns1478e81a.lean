module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem v2_grammar_rhs_names_zero (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_rhs_names_fuel 0 rhs acc = .timeout := rfl

theorem v2_grammar_rhs_names_raw_succ (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_rhs_names_step (__k + 1) (.call_v2_grammar_rhs_names rhs acc) =
      tagOutcome kayo_v2_grammar_rhs_namesOut.ret_v2_grammar_rhs_names (KayoProg.run (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) kayo_v2_grammar_rhs_namesOut.ret_v2_grammar_rhs_names

theorem v2_grammar_rhs_names_succ (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_rhs_names_fuel (__k + 1) rhs acc = KayoProg.run (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) := by
  unfold __kayo_fn_v2_grammar_rhs_names_fuel
  rw [v2_grammar_rhs_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_grammar_rhs_names rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) <;> rfl

theorem v2_grammar_rhs_names_dispatch (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_rhs_names_step __k (.call_v2_grammar_rhs_names rhs acc) = tagOutcome kayo_v2_grammar_rhs_namesOut.ret_v2_grammar_rhs_names (__kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_grammar_rhs_names_raw_succ, v2_grammar_rhs_names_succ]

theorem v2_grammar_rhs_names_return_tag (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) (__out : kayo_v2_grammar_rhs_namesOut)
    (__h : runFuel kayo_v2_grammar_rhs_names_step __k (.call_v2_grammar_rhs_names rhs acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_grammar_rhs_names __v ∧ __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc = .ok __v := by
  rw [v2_grammar_rhs_names_dispatch] at __h
  cases __r : __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_grammar_rhs_names_request_eval {ε : Type} (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_grammar_rhs_names (ε := ε) rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) =
      match __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_grammar_rhs_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_grammar_rhs_names_dispatch]
  cases __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc <;> rfl

theorem v2_grammar_rhs_names_request_run (__k : Nat) (rhs : KGrammarRhs) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_grammar_rhs_names (ε := Empty) rhs acc) (runFuel kayo_v2_grammar_rhs_names_step __k) = __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc := by
  unfold KayoProg.run
  rw [v2_grammar_rhs_names_request_eval]
  cases __kayo_fn_v2_grammar_rhs_names_fuel __k rhs acc <;> rfl


end KayoSpec
