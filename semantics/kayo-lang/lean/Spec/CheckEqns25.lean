module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem expr_calls_zero (e : KExpr) :
    __kayo_fn_expr_calls_fuel 0 e = .timeout := rfl

theorem expr_calls_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_expr_calls_step (__k + 1) (.call_expr_calls e) =
      tagOutcome kayo_expr_callsOut.ret_expr_calls (KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) kayo_expr_callsOut.ret_expr_calls

theorem expr_calls_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_expr_calls_fuel (__k + 1) e = KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) := by
  unfold __kayo_fn_expr_calls_fuel
  rw [expr_calls_raw_succ]
  cases KayoProg.run (__kayo_body_expr_calls e) (runFuel kayo_expr_calls_step __k) <;> rfl

theorem expr_calls_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_expr_calls_step __k (.call_expr_calls e) = tagOutcome kayo_expr_callsOut.ret_expr_calls (__kayo_fn_expr_calls_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expr_calls_raw_succ, expr_calls_succ]

theorem expr_calls_return_tag (__k : Nat) (e : KExpr) (__out : kayo_expr_callsOut)
    (__h : runFuel kayo_expr_calls_step __k (.call_expr_calls e) = .ok __out) :
    ∃ __v : (List String), __out = .ret_expr_calls __v ∧ __kayo_fn_expr_calls_fuel __k e = .ok __v := by
  rw [expr_calls_dispatch] at __h
  cases __r : __kayo_fn_expr_calls_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expr_calls_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_expr_calls (ε := ε) e) (runFuel kayo_expr_calls_step __k) =
      match __kayo_fn_expr_calls_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expr_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expr_calls_dispatch]
  cases __kayo_fn_expr_calls_fuel __k e <;> rfl

theorem expr_calls_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_expr_calls (ε := Empty) e) (runFuel kayo_expr_calls_step __k) = __kayo_fn_expr_calls_fuel __k e := by
  unfold KayoProg.run
  rw [expr_calls_request_eval]
  cases __kayo_fn_expr_calls_fuel __k e <;> rfl


theorem exprs_calls_zero (es : (List KExpr)) :
    __kayo_fn_exprs_calls_fuel 0 es = .timeout := rfl

theorem exprs_calls_raw_succ (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_expr_calls_step (__k + 1) (.call_exprs_calls es) =
      tagOutcome kayo_expr_callsOut.ret_exprs_calls (KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) kayo_expr_callsOut.ret_exprs_calls

theorem exprs_calls_succ (__k : Nat) (es : (List KExpr)) :
    __kayo_fn_exprs_calls_fuel (__k + 1) es = KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) := by
  unfold __kayo_fn_exprs_calls_fuel
  rw [exprs_calls_raw_succ]
  cases KayoProg.run (__kayo_body_exprs_calls es) (runFuel kayo_expr_calls_step __k) <;> rfl

theorem exprs_calls_dispatch (__k : Nat) (es : (List KExpr)) :
    runFuel kayo_expr_calls_step __k (.call_exprs_calls es) = tagOutcome kayo_expr_callsOut.ret_exprs_calls (__kayo_fn_exprs_calls_fuel __k es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [exprs_calls_raw_succ, exprs_calls_succ]

theorem exprs_calls_return_tag (__k : Nat) (es : (List KExpr)) (__out : kayo_expr_callsOut)
    (__h : runFuel kayo_expr_calls_step __k (.call_exprs_calls es) = .ok __out) :
    ∃ __v : (List String), __out = .ret_exprs_calls __v ∧ __kayo_fn_exprs_calls_fuel __k es = .ok __v := by
  rw [exprs_calls_dispatch] at __h
  cases __r : __kayo_fn_exprs_calls_fuel __k es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem exprs_calls_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) :
    KayoProg.eval (__kayo_req_exprs_calls (ε := ε) es) (runFuel kayo_expr_calls_step __k) =
      match __kayo_fn_exprs_calls_fuel __k es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_exprs_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, exprs_calls_dispatch]
  cases __kayo_fn_exprs_calls_fuel __k es <;> rfl

theorem exprs_calls_request_run (__k : Nat) (es : (List KExpr)) :
    KayoProg.run (__kayo_req_exprs_calls (ε := Empty) es) (runFuel kayo_expr_calls_step __k) = __kayo_fn_exprs_calls_fuel __k es := by
  unfold KayoProg.run
  rw [exprs_calls_request_eval]
  cases __kayo_fn_exprs_calls_fuel __k es <;> rfl


theorem fn_call_nodes_zero (items : (List KTopItem)) :
    __kayo_fn_fn_call_nodes_fuel 0 items = .timeout := rfl

theorem fn_call_nodes_raw_succ (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_fn_call_nodes_step (__k + 1) (.call_fn_call_nodes items) =
      tagOutcome kayo_fn_call_nodesOut.ret_fn_call_nodes (KayoProg.run (__kayo_body_fn_call_nodes items) (runFuel kayo_fn_call_nodes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fn_call_nodes items) (runFuel kayo_fn_call_nodes_step __k) kayo_fn_call_nodesOut.ret_fn_call_nodes

theorem fn_call_nodes_succ (__k : Nat) (items : (List KTopItem)) :
    __kayo_fn_fn_call_nodes_fuel (__k + 1) items = KayoProg.run (__kayo_body_fn_call_nodes items) (runFuel kayo_fn_call_nodes_step __k) := by
  unfold __kayo_fn_fn_call_nodes_fuel
  rw [fn_call_nodes_raw_succ]
  cases KayoProg.run (__kayo_body_fn_call_nodes items) (runFuel kayo_fn_call_nodes_step __k) <;> rfl

theorem fn_call_nodes_dispatch (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_fn_call_nodes_step __k (.call_fn_call_nodes items) = tagOutcome kayo_fn_call_nodesOut.ret_fn_call_nodes (__kayo_fn_fn_call_nodes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fn_call_nodes_raw_succ, fn_call_nodes_succ]

theorem fn_call_nodes_return_tag (__k : Nat) (items : (List KTopItem)) (__out : kayo_fn_call_nodesOut)
    (__h : runFuel kayo_fn_call_nodes_step __k (.call_fn_call_nodes items) = .ok __out) :
    ∃ __v : (List (String × (Bool × (List String)))), __out = .ret_fn_call_nodes __v ∧ __kayo_fn_fn_call_nodes_fuel __k items = .ok __v := by
  rw [fn_call_nodes_dispatch] at __h
  cases __r : __kayo_fn_fn_call_nodes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fn_call_nodes_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) :
    KayoProg.eval (__kayo_req_fn_call_nodes (ε := ε) items) (runFuel kayo_fn_call_nodes_step __k) =
      match __kayo_fn_fn_call_nodes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fn_call_nodes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fn_call_nodes_dispatch]
  cases __kayo_fn_fn_call_nodes_fuel __k items <;> rfl

theorem fn_call_nodes_request_run (__k : Nat) (items : (List KTopItem)) :
    KayoProg.run (__kayo_req_fn_call_nodes (ε := Empty) items) (runFuel kayo_fn_call_nodes_step __k) = __kayo_fn_fn_call_nodes_fuel __k items := by
  unfold KayoProg.run
  rw [fn_call_nodes_request_eval]
  cases __kayo_fn_fn_call_nodes_fuel __k items <;> rfl


theorem measured_fn_in_cycle_zero (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    __kayo_fn_measured_fn_in_cycle_fuel 0 graph nodes = .timeout := rfl

theorem measured_fn_in_cycle_raw_succ (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    runFuel kayo_measured_fn_in_cycle_step (__k + 1) (.call_measured_fn_in_cycle graph nodes) =
      tagOutcome kayo_measured_fn_in_cycleOut.ret_measured_fn_in_cycle (KayoProg.run (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) kayo_measured_fn_in_cycleOut.ret_measured_fn_in_cycle

theorem measured_fn_in_cycle_succ (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    __kayo_fn_measured_fn_in_cycle_fuel (__k + 1) graph nodes = KayoProg.run (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) := by
  unfold __kayo_fn_measured_fn_in_cycle_fuel
  rw [measured_fn_in_cycle_raw_succ]
  cases KayoProg.run (__kayo_body_measured_fn_in_cycle graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) <;> rfl

theorem measured_fn_in_cycle_dispatch (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    runFuel kayo_measured_fn_in_cycle_step __k (.call_measured_fn_in_cycle graph nodes) = tagOutcome kayo_measured_fn_in_cycleOut.ret_measured_fn_in_cycle (__kayo_fn_measured_fn_in_cycle_fuel __k graph nodes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [measured_fn_in_cycle_raw_succ, measured_fn_in_cycle_succ]

theorem measured_fn_in_cycle_return_tag (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) (__out : kayo_measured_fn_in_cycleOut)
    (__h : runFuel kayo_measured_fn_in_cycle_step __k (.call_measured_fn_in_cycle graph nodes) = .ok __out) :
    ∃ __v : Bool, __out = .ret_measured_fn_in_cycle __v ∧ __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes = .ok __v := by
  rw [measured_fn_in_cycle_dispatch] at __h
  cases __r : __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem measured_fn_in_cycle_request_eval {ε : Type} (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    KayoProg.eval (__kayo_req_measured_fn_in_cycle (ε := ε) graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) =
      match __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_measured_fn_in_cycle KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, measured_fn_in_cycle_dispatch]
  cases __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes <;> rfl

theorem measured_fn_in_cycle_request_run (__k : Nat) (graph : (KayoMap String (List String))) (nodes : (List (String × (Bool × (List String))))) :
    KayoProg.run (__kayo_req_measured_fn_in_cycle (ε := Empty) graph nodes) (runFuel kayo_measured_fn_in_cycle_step __k) = __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes := by
  unfold KayoProg.run
  rw [measured_fn_in_cycle_request_eval]
  cases __kayo_fn_measured_fn_in_cycle_fuel __k graph nodes <;> rfl


end KayoSpec
