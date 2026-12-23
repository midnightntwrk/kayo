module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem visible_args_zero (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_args_fuel 0 n params args env = .timeout := rfl

theorem visible_args_raw_succ (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step (__k + 1) (.call_visible_args n params args env) =
      tagOutcome kayo_visible_argsOut.ret_visible_args (KayoProg.run (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k) kayo_visible_argsOut.ret_visible_args

theorem visible_args_succ (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_args_fuel (__k + 1) n params args env = KayoProg.run (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k) := by
  unfold __kayo_fn_visible_args_fuel
  rw [visible_args_raw_succ]
  cases KayoProg.run (__kayo_body_visible_args n params args env) (runFuel kayo_visible_args_step __k) <;> rfl

theorem visible_args_dispatch (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step __k (.call_visible_args n params args env) = tagOutcome kayo_visible_argsOut.ret_visible_args (__kayo_fn_visible_args_fuel __k n params args env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_args_raw_succ, visible_args_succ]

theorem visible_args_return_tag (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) (__out : kayo_visible_argsOut)
    (__h : runFuel kayo_visible_args_step __k (.call_visible_args n params args env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_args __v ∧ __kayo_fn_visible_args_fuel __k n params args env = .ok __v := by
  rw [visible_args_dispatch] at __h
  cases __r : __kayo_fn_visible_args_fuel __k n params args env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_args_request_eval {ε : Type} (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_args (ε := ε) n params args env) (runFuel kayo_visible_args_step __k) =
      match __kayo_fn_visible_args_fuel __k n params args env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_args_dispatch]
  cases __kayo_fn_visible_args_fuel __k n params args env <;> rfl

theorem visible_args_request_run (__k : Nat) (n : String) (params : (List String)) (args : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_args (ε := Empty) n params args env) (runFuel kayo_visible_args_step __k) = __kayo_fn_visible_args_fuel __k n params args env := by
  unfold KayoProg.run
  rw [visible_args_request_eval]
  cases __kayo_fn_visible_args_fuel __k n params args env <;> rfl


theorem visible_types_zero (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel 0 ts env = .timeout := rfl

theorem visible_types_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step (__k + 1) (.call_visible_types ts env) =
      tagOutcome kayo_visible_argsOut.ret_visible_types (KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) kayo_visible_argsOut.ret_visible_types

theorem visible_types_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel (__k + 1) ts env = KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) := by
  unfold __kayo_fn_visible_types_fuel
  rw [visible_types_raw_succ]
  cases KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_args_step __k) <;> rfl

theorem visible_types_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_args_step __k (.call_visible_types ts env) = tagOutcome kayo_visible_argsOut.ret_visible_types (__kayo_fn_visible_types_fuel __k ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_types_raw_succ, visible_types_succ]

theorem visible_types_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (__out : kayo_visible_argsOut)
    (__h : runFuel kayo_visible_args_step __k (.call_visible_types ts env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_types __v ∧ __kayo_fn_visible_types_fuel __k ts env = .ok __v := by
  rw [visible_types_dispatch] at __h
  cases __r : __kayo_fn_visible_types_fuel __k ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_types_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_types (ε := ε) ts env) (runFuel kayo_visible_args_step __k) =
      match __kayo_fn_visible_types_fuel __k ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_types_dispatch]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl

theorem visible_types_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_types (ε := Empty) ts env) (runFuel kayo_visible_args_step __k) = __kayo_fn_visible_types_fuel __k ts env := by
  unfold KayoProg.run
  rw [visible_types_request_eval]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl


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


end KayoSpec
