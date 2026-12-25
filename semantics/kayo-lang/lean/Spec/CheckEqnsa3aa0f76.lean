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

theorem check_productions_zero (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_productions_fuel 0 ds env = .timeout := rfl

theorem check_productions_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_productions_step (__k + 1) (.call_check_productions ds env) =
      tagOutcome kayo_check_productionsOut.ret_check_productions (KayoProg.run (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k) kayo_check_productionsOut.ret_check_productions

theorem check_productions_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    __kayo_fn_check_productions_fuel (__k + 1) ds env = KayoProg.run (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k) := by
  unfold __kayo_fn_check_productions_fuel
  rw [check_productions_raw_succ]
  cases KayoProg.run (__kayo_body_check_productions ds env) (runFuel kayo_check_productions_step __k) <;> rfl

theorem check_productions_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    runFuel kayo_check_productions_step __k (.call_check_productions ds env) = tagOutcome kayo_check_productionsOut.ret_check_productions (__kayo_fn_check_productions_fuel __k ds env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_productions_raw_succ, check_productions_succ]

theorem check_productions_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (__out : kayo_check_productionsOut)
    (__h : runFuel kayo_check_productions_step __k (.call_check_productions ds env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_productions __v ∧ __kayo_fn_check_productions_fuel __k ds env = .ok __v := by
  rw [check_productions_dispatch] at __h
  cases __r : __kayo_fn_check_productions_fuel __k ds env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_productions_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_productions (ε := ε) ds env) (runFuel kayo_check_productions_step __k) =
      match __kayo_fn_check_productions_fuel __k ds env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_productions KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_productions_dispatch]
  cases __kayo_fn_check_productions_fuel __k ds env <;> rfl

theorem check_productions_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_productions (ε := Empty) ds env) (runFuel kayo_check_productions_step __k) = __kayo_fn_check_productions_fuel __k ds env := by
  unfold KayoProg.run
  rw [check_productions_request_eval]
  cases __kayo_fn_check_productions_fuel __k ds env <;> rfl


theorem v2_state_expr_names_zero (se : KStateExpr) (acc : (KayoSet String)) :
    __kayo_fn_v2_state_expr_names_fuel 0 se acc = .timeout := rfl

theorem v2_state_expr_names_raw_succ (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    runFuel kayo_v2_state_expr_names_step (__k + 1) (.call_v2_state_expr_names se acc) =
      tagOutcome kayo_v2_state_expr_namesOut.ret_v2_state_expr_names (KayoProg.run (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k) kayo_v2_state_expr_namesOut.ret_v2_state_expr_names

theorem v2_state_expr_names_succ (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    __kayo_fn_v2_state_expr_names_fuel (__k + 1) se acc = KayoProg.run (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k) := by
  unfold __kayo_fn_v2_state_expr_names_fuel
  rw [v2_state_expr_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_state_expr_names se acc) (runFuel kayo_v2_state_expr_names_step __k) <;> rfl

theorem v2_state_expr_names_dispatch (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    runFuel kayo_v2_state_expr_names_step __k (.call_v2_state_expr_names se acc) = tagOutcome kayo_v2_state_expr_namesOut.ret_v2_state_expr_names (__kayo_fn_v2_state_expr_names_fuel __k se acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_state_expr_names_raw_succ, v2_state_expr_names_succ]

theorem v2_state_expr_names_return_tag (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) (__out : kayo_v2_state_expr_namesOut)
    (__h : runFuel kayo_v2_state_expr_names_step __k (.call_v2_state_expr_names se acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_state_expr_names __v ∧ __kayo_fn_v2_state_expr_names_fuel __k se acc = .ok __v := by
  rw [v2_state_expr_names_dispatch] at __h
  cases __r : __kayo_fn_v2_state_expr_names_fuel __k se acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_state_expr_names_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_state_expr_names (ε := ε) se acc) (runFuel kayo_v2_state_expr_names_step __k) =
      match __kayo_fn_v2_state_expr_names_fuel __k se acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_state_expr_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_state_expr_names_dispatch]
  cases __kayo_fn_v2_state_expr_names_fuel __k se acc <;> rfl

theorem v2_state_expr_names_request_run (__k : Nat) (se : KStateExpr) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_state_expr_names (ε := Empty) se acc) (runFuel kayo_v2_state_expr_names_step __k) = __kayo_fn_v2_state_expr_names_fuel __k se acc := by
  unfold KayoProg.run
  rw [v2_state_expr_names_request_eval]
  cases __kayo_fn_v2_state_expr_names_fuel __k se acc <;> rfl


theorem v2_subst_zero (t : KType) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_fuel 0 t m = .timeout := rfl

theorem v2_subst_raw_succ (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_step (__k + 1) (.call_v2_subst t m) =
      tagOutcome kayo_v2_substOut.ret_v2_subst (KayoProg.run (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_step __k) kayo_v2_substOut.ret_v2_subst

theorem v2_subst_succ (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_fuel (__k + 1) t m = KayoProg.run (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_step __k) := by
  unfold __kayo_fn_v2_subst_fuel
  rw [v2_subst_raw_succ]
  cases KayoProg.run (__kayo_body_v2_subst t m) (runFuel kayo_v2_subst_step __k) <;> rfl

theorem v2_subst_dispatch (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_step __k (.call_v2_subst t m) = tagOutcome kayo_v2_substOut.ret_v2_subst (__kayo_fn_v2_subst_fuel __k t m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_subst_raw_succ, v2_subst_succ]

theorem v2_subst_return_tag (__k : Nat) (t : KType) (m : (KayoMap String KType)) (__out : kayo_v2_substOut)
    (__h : runFuel kayo_v2_subst_step __k (.call_v2_subst t m) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_subst __v ∧ __kayo_fn_v2_subst_fuel __k t m = .ok __v := by
  rw [v2_subst_dispatch] at __h
  cases __r : __kayo_fn_v2_subst_fuel __k t m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_subst_request_eval {ε : Type} (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_v2_subst (ε := ε) t m) (runFuel kayo_v2_subst_step __k) =
      match __kayo_fn_v2_subst_fuel __k t m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_subst KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_subst_dispatch]
  cases __kayo_fn_v2_subst_fuel __k t m <;> rfl

theorem v2_subst_request_run (__k : Nat) (t : KType) (m : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_v2_subst (ε := Empty) t m) (runFuel kayo_v2_subst_step __k) = __kayo_fn_v2_subst_fuel __k t m := by
  unfold KayoProg.run
  rw [v2_subst_request_eval]
  cases __kayo_fn_v2_subst_fuel __k t m <;> rfl


theorem v2_subst_list_zero (ts : KTypeList) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_list_fuel 0 ts m = .timeout := rfl

theorem v2_subst_list_raw_succ (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_step (__k + 1) (.call_v2_subst_list ts m) =
      tagOutcome kayo_v2_substOut.ret_v2_subst_list (KayoProg.run (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_step __k) kayo_v2_substOut.ret_v2_subst_list

theorem v2_subst_list_succ (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    __kayo_fn_v2_subst_list_fuel (__k + 1) ts m = KayoProg.run (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_step __k) := by
  unfold __kayo_fn_v2_subst_list_fuel
  rw [v2_subst_list_raw_succ]
  cases KayoProg.run (__kayo_body_v2_subst_list ts m) (runFuel kayo_v2_subst_step __k) <;> rfl

theorem v2_subst_list_dispatch (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    runFuel kayo_v2_subst_step __k (.call_v2_subst_list ts m) = tagOutcome kayo_v2_substOut.ret_v2_subst_list (__kayo_fn_v2_subst_list_fuel __k ts m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_subst_list_raw_succ, v2_subst_list_succ]

theorem v2_subst_list_return_tag (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) (__out : kayo_v2_substOut)
    (__h : runFuel kayo_v2_subst_step __k (.call_v2_subst_list ts m) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_subst_list __v ∧ __kayo_fn_v2_subst_list_fuel __k ts m = .ok __v := by
  rw [v2_subst_list_dispatch] at __h
  cases __r : __kayo_fn_v2_subst_list_fuel __k ts m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_subst_list_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_v2_subst_list (ε := ε) ts m) (runFuel kayo_v2_subst_step __k) =
      match __kayo_fn_v2_subst_list_fuel __k ts m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_subst_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_subst_list_dispatch]
  cases __kayo_fn_v2_subst_list_fuel __k ts m <;> rfl

theorem v2_subst_list_request_run (__k : Nat) (ts : KTypeList) (m : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_v2_subst_list (ε := Empty) ts m) (runFuel kayo_v2_subst_step __k) = __kayo_fn_v2_subst_list_fuel __k ts m := by
  unfold KayoProg.run
  rw [v2_subst_list_request_eval]
  cases __kayo_fn_v2_subst_list_fuel __k ts m <;> rfl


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


end KayoSpec
