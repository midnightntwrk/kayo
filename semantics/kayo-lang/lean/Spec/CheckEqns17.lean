module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_grammar_rhs_pipes_zero (rhs : KGrammarRhs) :
    __kayo_fn_desugar_grammar_rhs_pipes_fuel 0 rhs = .timeout := rfl

theorem desugar_grammar_rhs_pipes_raw_succ (__k : Nat) (rhs : KGrammarRhs) :
    runFuel kayo_desugar_grammar_rhs_pipes_step (__k + 1) (.call_desugar_grammar_rhs_pipes rhs) =
      tagOutcome kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes (KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes

theorem desugar_grammar_rhs_pipes_succ (__k : Nat) (rhs : KGrammarRhs) :
    __kayo_fn_desugar_grammar_rhs_pipes_fuel (__k + 1) rhs = KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_rhs_pipes_fuel
  rw [desugar_grammar_rhs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) <;> rfl

theorem desugar_grammar_rhs_pipes_dispatch (__k : Nat) (rhs : KGrammarRhs) :
    runFuel kayo_desugar_grammar_rhs_pipes_step __k (.call_desugar_grammar_rhs_pipes rhs) = tagOutcome kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes (__kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_rhs_pipes_raw_succ, desugar_grammar_rhs_pipes_succ]

theorem desugar_grammar_rhs_pipes_return_tag (__k : Nat) (rhs : KGrammarRhs) (__out : kayo_desugar_grammar_rhs_pipesOut)
    (__h : runFuel kayo_desugar_grammar_rhs_pipes_step __k (.call_desugar_grammar_rhs_pipes rhs) = .ok __out) :
    ∃ __v : (Except String KGrammarRhs), __out = .ret_desugar_grammar_rhs_pipes __v ∧ __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs = .ok __v := by
  rw [desugar_grammar_rhs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_rhs_pipes_request_eval {ε : Type} (__k : Nat) (rhs : KGrammarRhs) :
    KayoProg.eval (__kayo_req_desugar_grammar_rhs_pipes (ε := ε) rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) =
      match __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_rhs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_rhs_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rfl

theorem desugar_grammar_rhs_pipes_request_run (__k : Nat) (rhs : KGrammarRhs) :
    KayoProg.run (__kayo_req_desugar_grammar_rhs_pipes (ε := Empty) rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) = __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs := by
  unfold KayoProg.run
  rw [desugar_grammar_rhs_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rfl


theorem desugar_law_body_pipes_zero (body : KLawBody) :
    __kayo_fn_desugar_law_body_pipes_fuel 0 body = .timeout := rfl

theorem desugar_law_body_pipes_raw_succ (__k : Nat) (body : KLawBody) :
    runFuel kayo_desugar_law_body_pipes_step (__k + 1) (.call_desugar_law_body_pipes body) =
      tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes

theorem desugar_law_body_pipes_succ (__k : Nat) (body : KLawBody) :
    __kayo_fn_desugar_law_body_pipes_fuel (__k + 1) body = KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) := by
  unfold __kayo_fn_desugar_law_body_pipes_fuel
  rw [desugar_law_body_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_law_body_pipes body) (runFuel kayo_desugar_law_body_pipes_step __k) <;> rfl

theorem desugar_law_body_pipes_dispatch (__k : Nat) (body : KLawBody) :
    runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body) = tagOutcome kayo_desugar_law_body_pipesOut.ret_desugar_law_body_pipes (__kayo_fn_desugar_law_body_pipes_fuel __k body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_law_body_pipes_raw_succ, desugar_law_body_pipes_succ]

theorem desugar_law_body_pipes_return_tag (__k : Nat) (body : KLawBody) (__out : kayo_desugar_law_body_pipesOut)
    (__h : runFuel kayo_desugar_law_body_pipes_step __k (.call_desugar_law_body_pipes body) = .ok __out) :
    ∃ __v : (Except String KLawBody), __out = .ret_desugar_law_body_pipes __v ∧ __kayo_fn_desugar_law_body_pipes_fuel __k body = .ok __v := by
  rw [desugar_law_body_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_law_body_pipes_request_eval {ε : Type} (__k : Nat) (body : KLawBody) :
    KayoProg.eval (__kayo_req_desugar_law_body_pipes (ε := ε) body) (runFuel kayo_desugar_law_body_pipes_step __k) =
      match __kayo_fn_desugar_law_body_pipes_fuel __k body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_law_body_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_law_body_pipes_dispatch]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rfl

theorem desugar_law_body_pipes_request_run (__k : Nat) (body : KLawBody) :
    KayoProg.run (__kayo_req_desugar_law_body_pipes (ε := Empty) body) (runFuel kayo_desugar_law_body_pipes_step __k) = __kayo_fn_desugar_law_body_pipes_fuel __k body := by
  unfold KayoProg.run
  rw [desugar_law_body_pipes_request_eval]
  cases __kayo_fn_desugar_law_body_pipes_fuel __k body <;> rfl


theorem resolve_grammar_items_names_zero (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_grammar_items_names_fuel 0 ds locals env = .timeout := rfl

theorem resolve_grammar_items_names_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_grammar_items_names_step (__k + 1) (.call_resolve_grammar_items_names ds locals env) =
      tagOutcome kayo_resolve_grammar_items_namesOut.ret_resolve_grammar_items_names (KayoProg.run (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) kayo_resolve_grammar_items_namesOut.ret_resolve_grammar_items_names

theorem resolve_grammar_items_names_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_grammar_items_names_fuel (__k + 1) ds locals env = KayoProg.run (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) := by
  unfold __kayo_fn_resolve_grammar_items_names_fuel
  rw [resolve_grammar_items_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_grammar_items_names ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) <;> rfl

theorem resolve_grammar_items_names_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_grammar_items_names_step __k (.call_resolve_grammar_items_names ds locals env) = tagOutcome kayo_resolve_grammar_items_namesOut.ret_resolve_grammar_items_names (__kayo_fn_resolve_grammar_items_names_fuel __k ds locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_grammar_items_names_raw_succ, resolve_grammar_items_names_succ]

theorem resolve_grammar_items_names_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_grammar_items_namesOut)
    (__h : runFuel kayo_resolve_grammar_items_names_step __k (.call_resolve_grammar_items_names ds locals env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_grammar_items_names __v ∧ __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env = .ok __v := by
  rw [resolve_grammar_items_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_grammar_items_names_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_grammar_items_names (ε := ε) ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) =
      match __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_grammar_items_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_grammar_items_names_dispatch]
  cases __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env <;> rfl

theorem resolve_grammar_items_names_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (locals : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_grammar_items_names (ε := Empty) ds locals env) (runFuel kayo_resolve_grammar_items_names_step __k) = __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env := by
  unfold KayoProg.run
  rw [resolve_grammar_items_names_request_eval]
  cases __kayo_fn_resolve_grammar_items_names_fuel __k ds locals env <;> rfl


theorem desugar_top_item_pipes_zero (item : KTopItem) :
    __kayo_fn_desugar_top_item_pipes_fuel 0 item = .timeout := rfl

theorem desugar_top_item_pipes_raw_succ (__k : Nat) (item : KTopItem) :
    runFuel kayo_desugar_top_item_pipes_step (__k + 1) (.call_desugar_top_item_pipes item) =
      tagOutcome kayo_desugar_top_item_pipesOut.ret_desugar_top_item_pipes (KayoProg.run (__kayo_body_desugar_top_item_pipes item) (runFuel kayo_desugar_top_item_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_top_item_pipes item) (runFuel kayo_desugar_top_item_pipes_step __k) kayo_desugar_top_item_pipesOut.ret_desugar_top_item_pipes

theorem desugar_top_item_pipes_succ (__k : Nat) (item : KTopItem) :
    __kayo_fn_desugar_top_item_pipes_fuel (__k + 1) item = KayoProg.run (__kayo_body_desugar_top_item_pipes item) (runFuel kayo_desugar_top_item_pipes_step __k) := by
  unfold __kayo_fn_desugar_top_item_pipes_fuel
  rw [desugar_top_item_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_top_item_pipes item) (runFuel kayo_desugar_top_item_pipes_step __k) <;> rfl

theorem desugar_top_item_pipes_dispatch (__k : Nat) (item : KTopItem) :
    runFuel kayo_desugar_top_item_pipes_step __k (.call_desugar_top_item_pipes item) = tagOutcome kayo_desugar_top_item_pipesOut.ret_desugar_top_item_pipes (__kayo_fn_desugar_top_item_pipes_fuel __k item) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_top_item_pipes_raw_succ, desugar_top_item_pipes_succ]

theorem desugar_top_item_pipes_return_tag (__k : Nat) (item : KTopItem) (__out : kayo_desugar_top_item_pipesOut)
    (__h : runFuel kayo_desugar_top_item_pipes_step __k (.call_desugar_top_item_pipes item) = .ok __out) :
    ∃ __v : (Except String KTopItem), __out = .ret_desugar_top_item_pipes __v ∧ __kayo_fn_desugar_top_item_pipes_fuel __k item = .ok __v := by
  rw [desugar_top_item_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_top_item_pipes_fuel __k item <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_top_item_pipes_request_eval {ε : Type} (__k : Nat) (item : KTopItem) :
    KayoProg.eval (__kayo_req_desugar_top_item_pipes (ε := ε) item) (runFuel kayo_desugar_top_item_pipes_step __k) =
      match __kayo_fn_desugar_top_item_pipes_fuel __k item with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_top_item_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_top_item_pipes_dispatch]
  cases __kayo_fn_desugar_top_item_pipes_fuel __k item <;> rfl

theorem desugar_top_item_pipes_request_run (__k : Nat) (item : KTopItem) :
    KayoProg.run (__kayo_req_desugar_top_item_pipes (ε := Empty) item) (runFuel kayo_desugar_top_item_pipes_step __k) = __kayo_fn_desugar_top_item_pipes_fuel __k item := by
  unfold KayoProg.run
  rw [desugar_top_item_pipes_request_eval]
  cases __kayo_fn_desugar_top_item_pipes_fuel __k item <;> rfl


theorem v2_fn_names_zero (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_fn_names_fuel 0 attrs req body bound acc = .timeout := rfl

theorem v2_fn_names_raw_succ (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_fn_names_step (__k + 1) (.call_v2_fn_names attrs req body bound acc) =
      tagOutcome kayo_v2_fn_namesOut.ret_v2_fn_names (KayoProg.run (__kayo_body_v2_fn_names attrs req body bound acc) (runFuel kayo_v2_fn_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_fn_names attrs req body bound acc) (runFuel kayo_v2_fn_names_step __k) kayo_v2_fn_namesOut.ret_v2_fn_names

theorem v2_fn_names_succ (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    __kayo_fn_v2_fn_names_fuel (__k + 1) attrs req body bound acc = KayoProg.run (__kayo_body_v2_fn_names attrs req body bound acc) (runFuel kayo_v2_fn_names_step __k) := by
  unfold __kayo_fn_v2_fn_names_fuel
  rw [v2_fn_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_fn_names attrs req body bound acc) (runFuel kayo_v2_fn_names_step __k) <;> rfl

theorem v2_fn_names_dispatch (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    runFuel kayo_v2_fn_names_step __k (.call_v2_fn_names attrs req body bound acc) = tagOutcome kayo_v2_fn_namesOut.ret_v2_fn_names (__kayo_fn_v2_fn_names_fuel __k attrs req body bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_fn_names_raw_succ, v2_fn_names_succ]

theorem v2_fn_names_return_tag (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) (__out : kayo_v2_fn_namesOut)
    (__h : runFuel kayo_v2_fn_names_step __k (.call_v2_fn_names attrs req body bound acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_fn_names __v ∧ __kayo_fn_v2_fn_names_fuel __k attrs req body bound acc = .ok __v := by
  rw [v2_fn_names_dispatch] at __h
  cases __r : __kayo_fn_v2_fn_names_fuel __k attrs req body bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_fn_names_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_fn_names (ε := ε) attrs req body bound acc) (runFuel kayo_v2_fn_names_step __k) =
      match __kayo_fn_v2_fn_names_fuel __k attrs req body bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_fn_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_fn_names_dispatch]
  cases __kayo_fn_v2_fn_names_fuel __k attrs req body bound acc <;> rfl

theorem v2_fn_names_request_run (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (bound : (KayoSet String)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_fn_names (ε := Empty) attrs req body bound acc) (runFuel kayo_v2_fn_names_step __k) = __kayo_fn_v2_fn_names_fuel __k attrs req body bound acc := by
  unfold KayoProg.run
  rw [v2_fn_names_request_eval]
  cases __kayo_fn_v2_fn_names_fuel __k attrs req body bound acc <;> rfl


end KayoSpec
