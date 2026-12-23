module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem check_grammar_types_and_guards_zero (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    __kayo_fn_check_grammar_types_and_guards_fuel 0 ds env gctx cur_nt_ty = .timeout := rfl

theorem check_grammar_types_and_guards_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    runFuel kayo_check_grammar_types_and_guards_step (__k + 1) (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) =
      tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards

theorem check_grammar_types_and_guards_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    __kayo_fn_check_grammar_types_and_guards_fuel (__k + 1) ds env gctx cur_nt_ty = KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) := by
  unfold __kayo_fn_check_grammar_types_and_guards_fuel
  rw [check_grammar_types_and_guards_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) <;> rfl

theorem check_grammar_types_and_guards_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) = tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (__kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_types_and_guards_raw_succ, check_grammar_types_and_guards_succ]

theorem check_grammar_types_and_guards_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) (__out : kayo_check_grammar_types_and_guardsOut)
    (__h : runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_types_and_guards __v ∧ __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty = .ok __v := by
  rw [check_grammar_types_and_guards_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_types_and_guards_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    KayoProg.eval (__kayo_req_check_grammar_types_and_guards (ε := ε) ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) =
      match __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_types_and_guards KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_types_and_guards_dispatch]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rfl

theorem check_grammar_types_and_guards_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    KayoProg.run (__kayo_req_check_grammar_types_and_guards (ε := Empty) ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) = __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty := by
  unfold KayoProg.run
  rw [check_grammar_types_and_guards_request_eval]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rfl


theorem refines_reaches_zero (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    __kayo_fn_refines_reaches_fuel 0 cur target refs visited = .timeout := rfl

theorem refines_reaches_raw_succ (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    runFuel kayo_refines_reaches_step (__k + 1) (.call_refines_reaches cur target refs visited) =
      tagOutcome kayo_refines_reachesOut.ret_refines_reaches (KayoProg.run (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k) kayo_refines_reachesOut.ret_refines_reaches

theorem refines_reaches_succ (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    __kayo_fn_refines_reaches_fuel (__k + 1) cur target refs visited = KayoProg.run (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k) := by
  unfold __kayo_fn_refines_reaches_fuel
  rw [refines_reaches_raw_succ]
  cases KayoProg.run (__kayo_body_refines_reaches cur target refs visited) (runFuel kayo_refines_reaches_step __k) <;> rfl

theorem refines_reaches_dispatch (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    runFuel kayo_refines_reaches_step __k (.call_refines_reaches cur target refs visited) = tagOutcome kayo_refines_reachesOut.ret_refines_reaches (__kayo_fn_refines_reaches_fuel __k cur target refs visited) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refines_reaches_raw_succ, refines_reaches_succ]

theorem refines_reaches_return_tag (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) (__out : kayo_refines_reachesOut)
    (__h : runFuel kayo_refines_reaches_step __k (.call_refines_reaches cur target refs visited) = .ok __out) :
    ∃ __v : Bool, __out = .ret_refines_reaches __v ∧ __kayo_fn_refines_reaches_fuel __k cur target refs visited = .ok __v := by
  rw [refines_reaches_dispatch] at __h
  cases __r : __kayo_fn_refines_reaches_fuel __k cur target refs visited <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refines_reaches_request_eval {ε : Type} (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    KayoProg.eval (__kayo_req_refines_reaches (ε := ε) cur target refs visited) (runFuel kayo_refines_reaches_step __k) =
      match __kayo_fn_refines_reaches_fuel __k cur target refs visited with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refines_reaches KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refines_reaches_dispatch]
  cases __kayo_fn_refines_reaches_fuel __k cur target refs visited <;> rfl

theorem refines_reaches_request_run (__k : Nat) (cur : String) (target : String) (refs : (KayoMap String String)) (visited : (KayoSet String)) :
    KayoProg.run (__kayo_req_refines_reaches (ε := Empty) cur target refs visited) (runFuel kayo_refines_reaches_step __k) = __kayo_fn_refines_reaches_fuel __k cur target refs visited := by
  unfold KayoProg.run
  rw [refines_reaches_request_eval]
  cases __kayo_fn_refines_reaches_fuel __k cur target refs visited <;> rfl


theorem check_tapes_spreads_structural_zero (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    __kayo_fn_check_tapes_spreads_structural_fuel 0 ts env seen_tapes seen_names visiting = .timeout := rfl

theorem check_tapes_spreads_structural_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    runFuel kayo_check_tapes_spreads_structural_step (__k + 1) (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) =
      tagOutcome kayo_check_tapes_spreads_structuralOut.ret_check_tapes_spreads_structural (KayoProg.run (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) kayo_check_tapes_spreads_structuralOut.ret_check_tapes_spreads_structural

theorem check_tapes_spreads_structural_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    __kayo_fn_check_tapes_spreads_structural_fuel (__k + 1) ts env seen_tapes seen_names visiting = KayoProg.run (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) := by
  unfold __kayo_fn_check_tapes_spreads_structural_fuel
  rw [check_tapes_spreads_structural_raw_succ]
  cases KayoProg.run (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) <;> rfl

theorem check_tapes_spreads_structural_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    runFuel kayo_check_tapes_spreads_structural_step __k (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) = tagOutcome kayo_check_tapes_spreads_structuralOut.ret_check_tapes_spreads_structural (__kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_tapes_spreads_structural_raw_succ, check_tapes_spreads_structural_succ]

theorem check_tapes_spreads_structural_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) (__out : kayo_check_tapes_spreads_structuralOut)
    (__h : runFuel kayo_check_tapes_spreads_structural_step __k (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) = .ok __out) :
    ∃ __v : (Except String (KayoSet String)), __out = .ret_check_tapes_spreads_structural __v ∧ __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting = .ok __v := by
  rw [check_tapes_spreads_structural_dispatch] at __h
  cases __r : __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_tapes_spreads_structural_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_tapes_spreads_structural (ε := ε) ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) =
      match __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_tapes_spreads_structural KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_tapes_spreads_structural_dispatch]
  cases __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting <;> rfl

theorem check_tapes_spreads_structural_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_tapes_spreads_structural (ε := Empty) ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) = __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting := by
  unfold KayoProg.run
  rw [check_tapes_spreads_structural_request_eval]
  cases __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting <;> rfl


theorem collect_grammar_check_ctx_zero (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    __kayo_fn_collect_grammar_check_ctx_fuel 0 ds ctx = .timeout := rfl

theorem collect_grammar_check_ctx_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    runFuel kayo_collect_grammar_check_ctx_step (__k + 1) (.call_collect_grammar_check_ctx ds ctx) =
      tagOutcome kayo_collect_grammar_check_ctxOut.ret_collect_grammar_check_ctx (KayoProg.run (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) kayo_collect_grammar_check_ctxOut.ret_collect_grammar_check_ctx

theorem collect_grammar_check_ctx_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    __kayo_fn_collect_grammar_check_ctx_fuel (__k + 1) ds ctx = KayoProg.run (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) := by
  unfold __kayo_fn_collect_grammar_check_ctx_fuel
  rw [collect_grammar_check_ctx_raw_succ]
  cases KayoProg.run (__kayo_body_collect_grammar_check_ctx ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) <;> rfl

theorem collect_grammar_check_ctx_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    runFuel kayo_collect_grammar_check_ctx_step __k (.call_collect_grammar_check_ctx ds ctx) = tagOutcome kayo_collect_grammar_check_ctxOut.ret_collect_grammar_check_ctx (__kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_grammar_check_ctx_raw_succ, collect_grammar_check_ctx_succ]

theorem collect_grammar_check_ctx_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) (__out : kayo_collect_grammar_check_ctxOut)
    (__h : runFuel kayo_collect_grammar_check_ctx_step __k (.call_collect_grammar_check_ctx ds ctx) = .ok __out) :
    ∃ __v : GrammarCheckCtx, __out = .ret_collect_grammar_check_ctx __v ∧ __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx = .ok __v := by
  rw [collect_grammar_check_ctx_dispatch] at __h
  cases __r : __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_grammar_check_ctx_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    KayoProg.eval (__kayo_req_collect_grammar_check_ctx (ε := ε) ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) =
      match __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_grammar_check_ctx KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_grammar_check_ctx_dispatch]
  cases __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx <;> rfl

theorem collect_grammar_check_ctx_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (ctx : GrammarCheckCtx) :
    KayoProg.run (__kayo_req_collect_grammar_check_ctx (ε := Empty) ds ctx) (runFuel kayo_collect_grammar_check_ctx_step __k) = __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx := by
  unfold KayoProg.run
  rw [collect_grammar_check_ctx_request_eval]
  cases __kayo_fn_collect_grammar_check_ctx_fuel __k ds ctx <;> rfl


end KayoSpec
