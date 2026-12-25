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

theorem check_grammar_rhs_types_zero (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_rhs_types_fuel 0 rhs caps env = .timeout := rfl

theorem check_grammar_rhs_types_raw_succ (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_rhs_types_step (__k + 1) (.call_check_grammar_rhs_types rhs caps env) =
      tagOutcome kayo_check_grammar_rhs_typesOut.ret_check_grammar_rhs_types (KayoProg.run (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) kayo_check_grammar_rhs_typesOut.ret_check_grammar_rhs_types

theorem check_grammar_rhs_types_succ (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_rhs_types_fuel (__k + 1) rhs caps env = KayoProg.run (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) := by
  unfold __kayo_fn_check_grammar_rhs_types_fuel
  rw [check_grammar_rhs_types_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) <;> rfl

theorem check_grammar_rhs_types_dispatch (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_rhs_types_step __k (.call_check_grammar_rhs_types rhs caps env) = tagOutcome kayo_check_grammar_rhs_typesOut.ret_check_grammar_rhs_types (__kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_rhs_types_raw_succ, check_grammar_rhs_types_succ]

theorem check_grammar_rhs_types_return_tag (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_grammar_rhs_typesOut)
    (__h : runFuel kayo_check_grammar_rhs_types_step __k (.call_check_grammar_rhs_types rhs caps env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_rhs_types __v ∧ __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env = .ok __v := by
  rw [check_grammar_rhs_types_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_rhs_types_request_eval {ε : Type} (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_grammar_rhs_types (ε := ε) rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) =
      match __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_rhs_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_rhs_types_dispatch]
  cases __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env <;> rfl

theorem check_grammar_rhs_types_request_run (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_grammar_rhs_types (ε := Empty) rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) = __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env := by
  unfold KayoProg.run
  rw [check_grammar_rhs_types_request_eval]
  cases __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env <;> rfl


theorem with_uses_zero (b : KBlock) (rt : (Option KType)) (us : (List KStmt)) :
    __kayo_fn_with_uses_fuel 0 b rt us = .timeout := rfl

theorem with_uses_raw_succ (__k : Nat) (b : KBlock) (rt : (Option KType)) (us : (List KStmt)) :
    runFuel kayo_with_uses_step (__k + 1) (.call_with_uses b rt us) =
      tagOutcome kayo_with_usesOut.ret_with_uses (KayoProg.run (__kayo_body_with_uses b rt us) (runFuel kayo_with_uses_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_with_uses b rt us) (runFuel kayo_with_uses_step __k) kayo_with_usesOut.ret_with_uses

theorem with_uses_succ (__k : Nat) (b : KBlock) (rt : (Option KType)) (us : (List KStmt)) :
    __kayo_fn_with_uses_fuel (__k + 1) b rt us = KayoProg.run (__kayo_body_with_uses b rt us) (runFuel kayo_with_uses_step __k) := by
  unfold __kayo_fn_with_uses_fuel
  rw [with_uses_raw_succ]
  cases KayoProg.run (__kayo_body_with_uses b rt us) (runFuel kayo_with_uses_step __k) <;> rfl

theorem with_uses_dispatch (__k : Nat) (b : KBlock) (rt : (Option KType)) (us : (List KStmt)) :
    runFuel kayo_with_uses_step __k (.call_with_uses b rt us) = tagOutcome kayo_with_usesOut.ret_with_uses (__kayo_fn_with_uses_fuel __k b rt us) := by
  cases __k with
  | zero => rfl
  | succ k => rw [with_uses_raw_succ, with_uses_succ]

theorem with_uses_return_tag (__k : Nat) (b : KBlock) (rt : (Option KType)) (us : (List KStmt)) (__out : kayo_with_usesOut)
    (__h : runFuel kayo_with_uses_step __k (.call_with_uses b rt us) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_with_uses __v ∧ __kayo_fn_with_uses_fuel __k b rt us = .ok __v := by
  rw [with_uses_dispatch] at __h
  cases __r : __kayo_fn_with_uses_fuel __k b rt us <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem with_uses_request_eval {ε : Type} (__k : Nat) (b : KBlock) (rt : (Option KType)) (us : (List KStmt)) :
    KayoProg.eval (__kayo_req_with_uses (ε := ε) b rt us) (runFuel kayo_with_uses_step __k) =
      match __kayo_fn_with_uses_fuel __k b rt us with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_with_uses KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, with_uses_dispatch]
  cases __kayo_fn_with_uses_fuel __k b rt us <;> rfl

theorem with_uses_request_run (__k : Nat) (b : KBlock) (rt : (Option KType)) (us : (List KStmt)) :
    KayoProg.run (__kayo_req_with_uses (ε := Empty) b rt us) (runFuel kayo_with_uses_step __k) = __kayo_fn_with_uses_fuel __k b rt us := by
  unfold KayoProg.run
  rw [with_uses_request_eval]
  cases __kayo_fn_with_uses_fuel __k b rt us <;> rfl


theorem find_variant_tuple_types_zero (vs : (List KVariantDecl)) (vn : String) :
    __kayo_fn_find_variant_tuple_types_fuel 0 vs vn = .timeout := rfl

theorem find_variant_tuple_types_raw_succ (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    runFuel kayo_find_variant_tuple_types_step (__k + 1) (.call_find_variant_tuple_types vs vn) =
      tagOutcome kayo_find_variant_tuple_typesOut.ret_find_variant_tuple_types (KayoProg.run (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k) kayo_find_variant_tuple_typesOut.ret_find_variant_tuple_types

theorem find_variant_tuple_types_succ (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    __kayo_fn_find_variant_tuple_types_fuel (__k + 1) vs vn = KayoProg.run (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k) := by
  unfold __kayo_fn_find_variant_tuple_types_fuel
  rw [find_variant_tuple_types_raw_succ]
  cases KayoProg.run (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k) <;> rfl

theorem find_variant_tuple_types_dispatch (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    runFuel kayo_find_variant_tuple_types_step __k (.call_find_variant_tuple_types vs vn) = tagOutcome kayo_find_variant_tuple_typesOut.ret_find_variant_tuple_types (__kayo_fn_find_variant_tuple_types_fuel __k vs vn) := by
  cases __k with
  | zero => rfl
  | succ k => rw [find_variant_tuple_types_raw_succ, find_variant_tuple_types_succ]

theorem find_variant_tuple_types_return_tag (__k : Nat) (vs : (List KVariantDecl)) (vn : String) (__out : kayo_find_variant_tuple_typesOut)
    (__h : runFuel kayo_find_variant_tuple_types_step __k (.call_find_variant_tuple_types vs vn) = .ok __out) :
    ∃ __v : (Option (List KType)), __out = .ret_find_variant_tuple_types __v ∧ __kayo_fn_find_variant_tuple_types_fuel __k vs vn = .ok __v := by
  rw [find_variant_tuple_types_dispatch] at __h
  cases __r : __kayo_fn_find_variant_tuple_types_fuel __k vs vn <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem find_variant_tuple_types_request_eval {ε : Type} (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    KayoProg.eval (__kayo_req_find_variant_tuple_types (ε := ε) vs vn) (runFuel kayo_find_variant_tuple_types_step __k) =
      match __kayo_fn_find_variant_tuple_types_fuel __k vs vn with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_find_variant_tuple_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, find_variant_tuple_types_dispatch]
  cases __kayo_fn_find_variant_tuple_types_fuel __k vs vn <;> rfl

theorem find_variant_tuple_types_request_run (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    KayoProg.run (__kayo_req_find_variant_tuple_types (ε := Empty) vs vn) (runFuel kayo_find_variant_tuple_types_step __k) = __kayo_fn_find_variant_tuple_types_fuel __k vs vn := by
  unfold KayoProg.run
  rw [find_variant_tuple_types_request_eval]
  cases __kayo_fn_find_variant_tuple_types_fuel __k vs vn <;> rfl


theorem lambda_params_dup_zero (ps : (List KPat)) (seen : (KayoSet String)) :
    __kayo_fn_lambda_params_dup_fuel 0 ps seen = .timeout := rfl

theorem lambda_params_dup_raw_succ (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    runFuel kayo_lambda_params_dup_step (__k + 1) (.call_lambda_params_dup ps seen) =
      tagOutcome kayo_lambda_params_dupOut.ret_lambda_params_dup (KayoProg.run (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k) kayo_lambda_params_dupOut.ret_lambda_params_dup

theorem lambda_params_dup_succ (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    __kayo_fn_lambda_params_dup_fuel (__k + 1) ps seen = KayoProg.run (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k) := by
  unfold __kayo_fn_lambda_params_dup_fuel
  rw [lambda_params_dup_raw_succ]
  cases KayoProg.run (__kayo_body_lambda_params_dup ps seen) (runFuel kayo_lambda_params_dup_step __k) <;> rfl

theorem lambda_params_dup_dispatch (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    runFuel kayo_lambda_params_dup_step __k (.call_lambda_params_dup ps seen) = tagOutcome kayo_lambda_params_dupOut.ret_lambda_params_dup (__kayo_fn_lambda_params_dup_fuel __k ps seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lambda_params_dup_raw_succ, lambda_params_dup_succ]

theorem lambda_params_dup_return_tag (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) (__out : kayo_lambda_params_dupOut)
    (__h : runFuel kayo_lambda_params_dup_step __k (.call_lambda_params_dup ps seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_lambda_params_dup __v ∧ __kayo_fn_lambda_params_dup_fuel __k ps seen = .ok __v := by
  rw [lambda_params_dup_dispatch] at __h
  cases __r : __kayo_fn_lambda_params_dup_fuel __k ps seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lambda_params_dup_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_lambda_params_dup (ε := ε) ps seen) (runFuel kayo_lambda_params_dup_step __k) =
      match __kayo_fn_lambda_params_dup_fuel __k ps seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lambda_params_dup KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lambda_params_dup_dispatch]
  cases __kayo_fn_lambda_params_dup_fuel __k ps seen <;> rfl

theorem lambda_params_dup_request_run (__k : Nat) (ps : (List KPat)) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_lambda_params_dup (ε := Empty) ps seen) (runFuel kayo_lambda_params_dup_step __k) = __kayo_fn_lambda_params_dup_fuel __k ps seen := by
  unfold KayoProg.run
  rw [lambda_params_dup_request_eval]
  cases __kayo_fn_lambda_params_dup_fuel __k ps seen <;> rfl


end KayoSpec
