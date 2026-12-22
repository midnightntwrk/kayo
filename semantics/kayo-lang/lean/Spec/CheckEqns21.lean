module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_grammar_guard_stmts_zero (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_grammar_guard_stmts_fuel 0 stmts env untyped shadowed = .timeout := rfl

theorem check_grammar_guard_stmts_raw_succ (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_grammar_guard_stmts_step (__k + 1) (.call_check_grammar_guard_stmts stmts env untyped shadowed) =
      tagOutcome kayo_check_grammar_guard_stmtsOut.ret_check_grammar_guard_stmts (KayoProg.run (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) kayo_check_grammar_guard_stmtsOut.ret_check_grammar_guard_stmts

theorem check_grammar_guard_stmts_succ (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_grammar_guard_stmts_fuel (__k + 1) stmts env untyped shadowed = KayoProg.run (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) := by
  unfold __kayo_fn_check_grammar_guard_stmts_fuel
  rw [check_grammar_guard_stmts_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) <;> rfl

theorem check_grammar_guard_stmts_dispatch (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_grammar_guard_stmts_step __k (.call_check_grammar_guard_stmts stmts env untyped shadowed) = tagOutcome kayo_check_grammar_guard_stmtsOut.ret_check_grammar_guard_stmts (__kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_guard_stmts_raw_succ, check_grammar_guard_stmts_succ]

theorem check_grammar_guard_stmts_return_tag (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) (__out : kayo_check_grammar_guard_stmtsOut)
    (__h : runFuel kayo_check_grammar_guard_stmts_step __k (.call_check_grammar_guard_stmts stmts env untyped shadowed) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_guard_stmts __v ∧ __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed = .ok __v := by
  rw [check_grammar_guard_stmts_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_guard_stmts_request_eval {ε : Type} (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_grammar_guard_stmts (ε := ε) stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) =
      match __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_guard_stmts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_guard_stmts_dispatch]
  cases __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed <;> rfl

theorem check_grammar_guard_stmts_request_run (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_grammar_guard_stmts (ε := Empty) stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) = __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed := by
  unfold KayoProg.run
  rw [check_grammar_guard_stmts_request_eval]
  cases __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed <;> rfl


theorem collect_grammar_ctors_zero (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel 0 ds acc = .timeout := rfl

theorem collect_grammar_ctors_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step (__k + 1) (.call_collect_grammar_ctors ds acc) =
      tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors

theorem collect_grammar_ctors_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) := by
  unfold __kayo_fn_collect_grammar_ctors_fuel
  rw [collect_grammar_ctors_raw_succ]
  cases KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) <;> rfl

theorem collect_grammar_ctors_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (__kayo_fn_collect_grammar_ctors_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_grammar_ctors_raw_succ, collect_grammar_ctors_succ]

theorem collect_grammar_ctors_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) (__out : kayo_collect_grammar_ctorsOut)
    (__h : runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_collect_grammar_ctors __v ∧ __kayo_fn_collect_grammar_ctors_fuel __k ds acc = .ok __v := by
  rw [collect_grammar_ctors_dispatch] at __h
  cases __r : __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_grammar_ctors_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_collect_grammar_ctors (ε := ε) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) =
      match __kayo_fn_collect_grammar_ctors_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_grammar_ctors KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_grammar_ctors_dispatch]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl

theorem collect_grammar_ctors_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_collect_grammar_ctors (ε := Empty) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) = __kayo_fn_collect_grammar_ctors_fuel __k ds acc := by
  unfold KayoProg.run
  rw [collect_grammar_ctors_request_eval]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl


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


theorem check_grammar_types_and_guards_zero (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_grammar_types_and_guards_fuel 0 ds env = .timeout := rfl

theorem check_grammar_types_and_guards_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_grammar_types_and_guards_step (__k + 1) (.call_check_grammar_types_and_guards ds env) =
      tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards

theorem check_grammar_types_and_guards_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_grammar_types_and_guards_fuel (__k + 1) ds env = KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) := by
  unfold __kayo_fn_check_grammar_types_and_guards_fuel
  rw [check_grammar_types_and_guards_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) <;> rfl

theorem check_grammar_types_and_guards_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env) = tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (__kayo_fn_check_grammar_types_and_guards_fuel __k ds env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_types_and_guards_raw_succ, check_grammar_types_and_guards_succ]

theorem check_grammar_types_and_guards_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (__out : kayo_check_grammar_types_and_guardsOut)
    (__h : runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_types_and_guards __v ∧ __kayo_fn_check_grammar_types_and_guards_fuel __k ds env = .ok __v := by
  rw [check_grammar_types_and_guards_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_types_and_guards_fuel __k ds env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_types_and_guards_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_grammar_types_and_guards (ε := ε) ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) =
      match __kayo_fn_check_grammar_types_and_guards_fuel __k ds env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_types_and_guards KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_types_and_guards_dispatch]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env <;> rfl

theorem check_grammar_types_and_guards_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_grammar_types_and_guards (ε := Empty) ds env) (runFuel kayo_check_grammar_types_and_guards_step __k) = __kayo_fn_check_grammar_types_and_guards_fuel __k ds env := by
  unfold KayoProg.run
  rw [check_grammar_types_and_guards_request_eval]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env <;> rfl


end KayoSpec
