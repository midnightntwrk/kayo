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

theorem check_grammar_prod_types_zero (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_prod_types_fuel 0 ds tok_tys nt_tys env = .timeout := rfl

theorem check_grammar_prod_types_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_prod_types_step (__k + 1) (.call_check_grammar_prod_types ds tok_tys nt_tys env) =
      tagOutcome kayo_check_grammar_prod_typesOut.ret_check_grammar_prod_types (KayoProg.run (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) kayo_check_grammar_prod_typesOut.ret_check_grammar_prod_types

theorem check_grammar_prod_types_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_prod_types_fuel (__k + 1) ds tok_tys nt_tys env = KayoProg.run (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) := by
  unfold __kayo_fn_check_grammar_prod_types_fuel
  rw [check_grammar_prod_types_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_prod_types ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) <;> rfl

theorem check_grammar_prod_types_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_prod_types_step __k (.call_check_grammar_prod_types ds tok_tys nt_tys env) = tagOutcome kayo_check_grammar_prod_typesOut.ret_check_grammar_prod_types (__kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_prod_types_raw_succ, check_grammar_prod_types_succ]

theorem check_grammar_prod_types_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_grammar_prod_typesOut)
    (__h : runFuel kayo_check_grammar_prod_types_step __k (.call_check_grammar_prod_types ds tok_tys nt_tys env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_prod_types __v ∧ __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env = .ok __v := by
  rw [check_grammar_prod_types_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_prod_types_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_grammar_prod_types (ε := ε) ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) =
      match __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_prod_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_prod_types_dispatch]
  cases __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env <;> rfl

theorem check_grammar_prod_types_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (tok_tys : (KayoMap String KType)) (nt_tys : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_grammar_prod_types (ε := Empty) ds tok_tys nt_tys env) (runFuel kayo_check_grammar_prod_types_step __k) = __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env := by
  unfold KayoProg.run
  rw [check_grammar_prod_types_request_eval]
  cases __kayo_fn_check_grammar_prod_types_fuel __k ds tok_tys nt_tys env <;> rfl


theorem resource_args_zero (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_resource_args_fuel 0 names ts env = .timeout := rfl

theorem resource_args_raw_succ (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_resource_args_step (__k + 1) (.call_resource_args names ts env) =
      tagOutcome kayo_resource_argsOut.ret_resource_args (KayoProg.run (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k) kayo_resource_argsOut.ret_resource_args

theorem resource_args_succ (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_resource_args_fuel (__k + 1) names ts env = KayoProg.run (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k) := by
  unfold __kayo_fn_resource_args_fuel
  rw [resource_args_raw_succ]
  cases KayoProg.run (__kayo_body_resource_args names ts env) (runFuel kayo_resource_args_step __k) <;> rfl

theorem resource_args_dispatch (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_resource_args_step __k (.call_resource_args names ts env) = tagOutcome kayo_resource_argsOut.ret_resource_args (__kayo_fn_resource_args_fuel __k names ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resource_args_raw_succ, resource_args_succ]

theorem resource_args_return_tag (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) (__out : kayo_resource_argsOut)
    (__h : runFuel kayo_resource_args_step __k (.call_resource_args names ts env) = .ok __out) :
    ∃ __v : (List (String × String)), __out = .ret_resource_args __v ∧ __kayo_fn_resource_args_fuel __k names ts env = .ok __v := by
  rw [resource_args_dispatch] at __h
  cases __r : __kayo_fn_resource_args_fuel __k names ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resource_args_request_eval {ε : Type} (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resource_args (ε := ε) names ts env) (runFuel kayo_resource_args_step __k) =
      match __kayo_fn_resource_args_fuel __k names ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resource_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resource_args_dispatch]
  cases __kayo_fn_resource_args_fuel __k names ts env <;> rfl

theorem resource_args_request_run (__k : Nat) (names : (List String)) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resource_args (ε := Empty) names ts env) (runFuel kayo_resource_args_step __k) = __kayo_fn_resource_args_fuel __k names ts env := by
  unfold KayoProg.run
  rw [resource_args_request_eval]
  cases __kayo_fn_resource_args_fuel __k names ts env <;> rfl


theorem closed_type_zero (t : KType) (level : String) :
    __kayo_fn_closed_type_fuel 0 t level = .timeout := rfl

theorem closed_type_raw_succ (__k : Nat) (t : KType) (level : String) :
    runFuel kayo_closed_type_step (__k + 1) (.call_closed_type t level) =
      tagOutcome kayo_closed_typeOut.ret_closed_type (KayoProg.run (__kayo_body_closed_type t level) (runFuel kayo_closed_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_closed_type t level) (runFuel kayo_closed_type_step __k) kayo_closed_typeOut.ret_closed_type

theorem closed_type_succ (__k : Nat) (t : KType) (level : String) :
    __kayo_fn_closed_type_fuel (__k + 1) t level = KayoProg.run (__kayo_body_closed_type t level) (runFuel kayo_closed_type_step __k) := by
  unfold __kayo_fn_closed_type_fuel
  rw [closed_type_raw_succ]
  cases KayoProg.run (__kayo_body_closed_type t level) (runFuel kayo_closed_type_step __k) <;> rfl

theorem closed_type_dispatch (__k : Nat) (t : KType) (level : String) :
    runFuel kayo_closed_type_step __k (.call_closed_type t level) = tagOutcome kayo_closed_typeOut.ret_closed_type (__kayo_fn_closed_type_fuel __k t level) := by
  cases __k with
  | zero => rfl
  | succ k => rw [closed_type_raw_succ, closed_type_succ]

theorem closed_type_return_tag (__k : Nat) (t : KType) (level : String) (__out : kayo_closed_typeOut)
    (__h : runFuel kayo_closed_type_step __k (.call_closed_type t level) = .ok __out) :
    ∃ __v : KType, __out = .ret_closed_type __v ∧ __kayo_fn_closed_type_fuel __k t level = .ok __v := by
  rw [closed_type_dispatch] at __h
  cases __r : __kayo_fn_closed_type_fuel __k t level <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem closed_type_request_eval {ε : Type} (__k : Nat) (t : KType) (level : String) :
    KayoProg.eval (__kayo_req_closed_type (ε := ε) t level) (runFuel kayo_closed_type_step __k) =
      match __kayo_fn_closed_type_fuel __k t level with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_closed_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, closed_type_dispatch]
  cases __kayo_fn_closed_type_fuel __k t level <;> rfl

theorem closed_type_request_run (__k : Nat) (t : KType) (level : String) :
    KayoProg.run (__kayo_req_closed_type (ε := Empty) t level) (runFuel kayo_closed_type_step __k) = __kayo_fn_closed_type_fuel __k t level := by
  unfold KayoProg.run
  rw [closed_type_request_eval]
  cases __kayo_fn_closed_type_fuel __k t level <;> rfl


end KayoSpec
