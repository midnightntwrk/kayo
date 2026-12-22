module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_deferred_machines_force_zero (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    __kayo_fn_check_deferred_machines_force_fuel 0 pending env = .timeout := rfl

theorem check_deferred_machines_force_raw_succ (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    runFuel kayo_check_deferred_machines_force_step (__k + 1) (.call_check_deferred_machines_force pending env) =
      tagOutcome kayo_check_deferred_machines_forceOut.ret_check_deferred_machines_force (KayoProg.run (__kayo_body_check_deferred_machines_force pending env) (runFuel kayo_check_deferred_machines_force_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_deferred_machines_force pending env) (runFuel kayo_check_deferred_machines_force_step __k) kayo_check_deferred_machines_forceOut.ret_check_deferred_machines_force

theorem check_deferred_machines_force_succ (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    __kayo_fn_check_deferred_machines_force_fuel (__k + 1) pending env = KayoProg.run (__kayo_body_check_deferred_machines_force pending env) (runFuel kayo_check_deferred_machines_force_step __k) := by
  unfold __kayo_fn_check_deferred_machines_force_fuel
  rw [check_deferred_machines_force_raw_succ]
  cases KayoProg.run (__kayo_body_check_deferred_machines_force pending env) (runFuel kayo_check_deferred_machines_force_step __k) <;> rfl

theorem check_deferred_machines_force_dispatch (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    runFuel kayo_check_deferred_machines_force_step __k (.call_check_deferred_machines_force pending env) = tagOutcome kayo_check_deferred_machines_forceOut.ret_check_deferred_machines_force (__kayo_fn_check_deferred_machines_force_fuel __k pending env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_deferred_machines_force_raw_succ, check_deferred_machines_force_succ]

theorem check_deferred_machines_force_return_tag (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) (__out : kayo_check_deferred_machines_forceOut)
    (__h : runFuel kayo_check_deferred_machines_force_step __k (.call_check_deferred_machines_force pending env) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_deferred_machines_force __v ∧ __kayo_fn_check_deferred_machines_force_fuel __k pending env = .ok __v := by
  rw [check_deferred_machines_force_dispatch] at __h
  cases __r : __kayo_fn_check_deferred_machines_force_fuel __k pending env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_deferred_machines_force_request_eval {ε : Type} (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_deferred_machines_force (ε := ε) pending env) (runFuel kayo_check_deferred_machines_force_step __k) =
      match __kayo_fn_check_deferred_machines_force_fuel __k pending env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_deferred_machines_force KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_deferred_machines_force_dispatch]
  cases __kayo_fn_check_deferred_machines_force_fuel __k pending env <;> rfl

theorem check_deferred_machines_force_request_run (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_deferred_machines_force (ε := Empty) pending env) (runFuel kayo_check_deferred_machines_force_step __k) = __kayo_fn_check_deferred_machines_force_fuel __k pending env := by
  unfold KayoProg.run
  rw [check_deferred_machines_force_request_eval]
  cases __kayo_fn_check_deferred_machines_force_fuel __k pending env <;> rfl


theorem check_deferred_machines_zero (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    __kayo_fn_check_deferred_machines_fuel 0 pending env = .timeout := rfl

theorem check_deferred_machines_raw_succ (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    runFuel kayo_check_deferred_machines_step (__k + 1) (.call_check_deferred_machines pending env) =
      tagOutcome kayo_check_deferred_machinesOut.ret_check_deferred_machines (KayoProg.run (__kayo_body_check_deferred_machines pending env) (runFuel kayo_check_deferred_machines_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_deferred_machines pending env) (runFuel kayo_check_deferred_machines_step __k) kayo_check_deferred_machinesOut.ret_check_deferred_machines

theorem check_deferred_machines_succ (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    __kayo_fn_check_deferred_machines_fuel (__k + 1) pending env = KayoProg.run (__kayo_body_check_deferred_machines pending env) (runFuel kayo_check_deferred_machines_step __k) := by
  unfold __kayo_fn_check_deferred_machines_fuel
  rw [check_deferred_machines_raw_succ]
  cases KayoProg.run (__kayo_body_check_deferred_machines pending env) (runFuel kayo_check_deferred_machines_step __k) <;> rfl

theorem check_deferred_machines_dispatch (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    runFuel kayo_check_deferred_machines_step __k (.call_check_deferred_machines pending env) = tagOutcome kayo_check_deferred_machinesOut.ret_check_deferred_machines (__kayo_fn_check_deferred_machines_fuel __k pending env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_deferred_machines_raw_succ, check_deferred_machines_succ]

theorem check_deferred_machines_return_tag (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) (__out : kayo_check_deferred_machinesOut)
    (__h : runFuel kayo_check_deferred_machines_step __k (.call_check_deferred_machines pending env) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_deferred_machines __v ∧ __kayo_fn_check_deferred_machines_fuel __k pending env = .ok __v := by
  rw [check_deferred_machines_dispatch] at __h
  cases __r : __kayo_fn_check_deferred_machines_fuel __k pending env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_deferred_machines_request_eval {ε : Type} (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_deferred_machines (ε := ε) pending env) (runFuel kayo_check_deferred_machines_step __k) =
      match __kayo_fn_check_deferred_machines_fuel __k pending env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_deferred_machines KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_deferred_machines_dispatch]
  cases __kayo_fn_check_deferred_machines_fuel __k pending env <;> rfl

theorem check_deferred_machines_request_run (__k : Nat) (pending : (List (KMachineDecl × (KayoSet String)))) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_deferred_machines (ε := Empty) pending env) (runFuel kayo_check_deferred_machines_step __k) = __kayo_fn_check_deferred_machines_fuel __k pending env := by
  unfold KayoProg.run
  rw [check_deferred_machines_request_eval]
  cases __kayo_fn_check_deferred_machines_fuel __k pending env <;> rfl


theorem refine_guard_call_args_zero (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_refine_guard_call_args_fuel 0 args tys env untyped shadowed = .timeout := rfl

theorem refine_guard_call_args_raw_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_refine_guard_call_args_step (__k + 1) (.call_refine_guard_call_args args tys env untyped shadowed) =
      tagOutcome kayo_refine_guard_call_argsOut.ret_refine_guard_call_args (KayoProg.run (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) kayo_refine_guard_call_argsOut.ret_refine_guard_call_args

theorem refine_guard_call_args_succ (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_refine_guard_call_args_fuel (__k + 1) args tys env untyped shadowed = KayoProg.run (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) := by
  unfold __kayo_fn_refine_guard_call_args_fuel
  rw [refine_guard_call_args_raw_succ]
  cases KayoProg.run (__kayo_body_refine_guard_call_args args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) <;> rfl

theorem refine_guard_call_args_dispatch (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_refine_guard_call_args_step __k (.call_refine_guard_call_args args tys env untyped shadowed) = tagOutcome kayo_refine_guard_call_argsOut.ret_refine_guard_call_args (__kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refine_guard_call_args_raw_succ, refine_guard_call_args_succ]

theorem refine_guard_call_args_return_tag (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) (__out : kayo_refine_guard_call_argsOut)
    (__h : runFuel kayo_refine_guard_call_args_step __k (.call_refine_guard_call_args args tys env untyped shadowed) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_refine_guard_call_args __v ∧ __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed = .ok __v := by
  rw [refine_guard_call_args_dispatch] at __h
  cases __r : __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refine_guard_call_args_request_eval {ε : Type} (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.eval (__kayo_req_refine_guard_call_args (ε := ε) args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) =
      match __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refine_guard_call_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refine_guard_call_args_dispatch]
  cases __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed <;> rfl

theorem refine_guard_call_args_request_run (__k : Nat) (args : (List KExpr)) (tys : (List KType)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.run (__kayo_req_refine_guard_call_args (ε := Empty) args tys env untyped shadowed) (runFuel kayo_refine_guard_call_args_step __k) = __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed := by
  unfold KayoProg.run
  rw [refine_guard_call_args_request_eval]
  cases __kayo_fn_refine_guard_call_args_fuel __k args tys env untyped shadowed <;> rfl


theorem check_guard_expr_refine_zero (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_guard_expr_refine_fuel 0 e env untyped shadowed = .timeout := rfl

theorem check_guard_expr_refine_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_guard_expr_refine_step (__k + 1) (.call_check_guard_expr_refine e env untyped shadowed) =
      tagOutcome kayo_check_guard_expr_refineOut.ret_check_guard_expr_refine (KayoProg.run (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) kayo_check_guard_expr_refineOut.ret_check_guard_expr_refine

theorem check_guard_expr_refine_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_guard_expr_refine_fuel (__k + 1) e env untyped shadowed = KayoProg.run (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) := by
  unfold __kayo_fn_check_guard_expr_refine_fuel
  rw [check_guard_expr_refine_raw_succ]
  cases KayoProg.run (__kayo_body_check_guard_expr_refine e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) <;> rfl

theorem check_guard_expr_refine_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_guard_expr_refine_step __k (.call_check_guard_expr_refine e env untyped shadowed) = tagOutcome kayo_check_guard_expr_refineOut.ret_check_guard_expr_refine (__kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_guard_expr_refine_raw_succ, check_guard_expr_refine_succ]

theorem check_guard_expr_refine_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) (__out : kayo_check_guard_expr_refineOut)
    (__h : runFuel kayo_check_guard_expr_refine_step __k (.call_check_guard_expr_refine e env untyped shadowed) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_guard_expr_refine __v ∧ __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed = .ok __v := by
  rw [check_guard_expr_refine_dispatch] at __h
  cases __r : __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_guard_expr_refine_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_guard_expr_refine (ε := ε) e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) =
      match __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_guard_expr_refine KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_guard_expr_refine_dispatch]
  cases __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed <;> rfl

theorem check_guard_expr_refine_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_guard_expr_refine (ε := Empty) e env untyped shadowed) (runFuel kayo_check_guard_expr_refine_step __k) = __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed := by
  unfold KayoProg.run
  rw [check_guard_expr_refine_request_eval]
  cases __kayo_fn_check_guard_expr_refine_fuel __k e env untyped shadowed <;> rfl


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


end KayoSpec
