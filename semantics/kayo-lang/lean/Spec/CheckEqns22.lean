module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_grammar_items_parity_zero (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    __kayo_fn_check_grammar_items_parity_fuel 0 ds in_nt = .timeout := rfl

theorem check_grammar_items_parity_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    runFuel kayo_check_grammar_items_parity_step (__k + 1) (.call_check_grammar_items_parity ds in_nt) =
      tagOutcome kayo_check_grammar_items_parityOut.ret_check_grammar_items_parity (KayoProg.run (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) kayo_check_grammar_items_parityOut.ret_check_grammar_items_parity

theorem check_grammar_items_parity_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    __kayo_fn_check_grammar_items_parity_fuel (__k + 1) ds in_nt = KayoProg.run (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) := by
  unfold __kayo_fn_check_grammar_items_parity_fuel
  rw [check_grammar_items_parity_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_items_parity ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) <;> rfl

theorem check_grammar_items_parity_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    runFuel kayo_check_grammar_items_parity_step __k (.call_check_grammar_items_parity ds in_nt) = tagOutcome kayo_check_grammar_items_parityOut.ret_check_grammar_items_parity (__kayo_fn_check_grammar_items_parity_fuel __k ds in_nt) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_items_parity_raw_succ, check_grammar_items_parity_succ]

theorem check_grammar_items_parity_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) (__out : kayo_check_grammar_items_parityOut)
    (__h : runFuel kayo_check_grammar_items_parity_step __k (.call_check_grammar_items_parity ds in_nt) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_items_parity __v ∧ __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt = .ok __v := by
  rw [check_grammar_items_parity_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_items_parity_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    KayoProg.eval (__kayo_req_check_grammar_items_parity (ε := ε) ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) =
      match __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_items_parity KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_items_parity_dispatch]
  cases __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt <;> rfl

theorem check_grammar_items_parity_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (in_nt : Bool) :
    KayoProg.run (__kayo_req_check_grammar_items_parity (ε := Empty) ds in_nt) (runFuel kayo_check_grammar_items_parity_step __k) = __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt := by
  unfold KayoProg.run
  rw [check_grammar_items_parity_request_eval]
  cases __kayo_fn_check_grammar_items_parity_fuel __k ds in_nt <;> rfl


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


end KayoSpec
