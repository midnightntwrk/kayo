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

theorem try_ok_hook_items_zero (hs : (List KHookItem)) :
    __kayo_fn_try_ok_hook_items_fuel 0 hs = .timeout := rfl

theorem try_ok_hook_items_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_try_ok_hook_items_step (__k + 1) (.call_try_ok_hook_items hs) =
      tagOutcome kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items (KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items

theorem try_ok_hook_items_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_try_ok_hook_items_fuel (__k + 1) hs = KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) := by
  unfold __kayo_fn_try_ok_hook_items_fuel
  rw [try_ok_hook_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) <;> rfl

theorem try_ok_hook_items_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_try_ok_hook_items_step __k (.call_try_ok_hook_items hs) = tagOutcome kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items (__kayo_fn_try_ok_hook_items_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_hook_items_raw_succ, try_ok_hook_items_succ]

theorem try_ok_hook_items_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_try_ok_hook_itemsOut)
    (__h : runFuel kayo_try_ok_hook_items_step __k (.call_try_ok_hook_items hs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_hook_items __v ∧ __kayo_fn_try_ok_hook_items_fuel __k hs = .ok __v := by
  rw [try_ok_hook_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_hook_items_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_hook_items_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_try_ok_hook_items (ε := ε) hs) (runFuel kayo_try_ok_hook_items_step __k) =
      match __kayo_fn_try_ok_hook_items_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_hook_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_hook_items_dispatch]
  cases __kayo_fn_try_ok_hook_items_fuel __k hs <;> rfl

theorem try_ok_hook_items_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_try_ok_hook_items (ε := Empty) hs) (runFuel kayo_try_ok_hook_items_step __k) = __kayo_fn_try_ok_hook_items_fuel __k hs := by
  unfold KayoProg.run
  rw [try_ok_hook_items_request_eval]
  cases __kayo_fn_try_ok_hook_items_fuel __k hs <;> rfl


theorem block_local_types_zero (b : KBlock) (env : CheckEnv) :
    __kayo_fn_block_local_types_fuel 0 b env = .timeout := rfl

theorem block_local_types_raw_succ (__k : Nat) (b : KBlock) (env : CheckEnv) :
    runFuel kayo_block_local_types_step (__k + 1) (.call_block_local_types b env) =
      tagOutcome kayo_block_local_typesOut.ret_block_local_types (KayoProg.run (__kayo_body_block_local_types b env) (runFuel kayo_block_local_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_block_local_types b env) (runFuel kayo_block_local_types_step __k) kayo_block_local_typesOut.ret_block_local_types

theorem block_local_types_succ (__k : Nat) (b : KBlock) (env : CheckEnv) :
    __kayo_fn_block_local_types_fuel (__k + 1) b env = KayoProg.run (__kayo_body_block_local_types b env) (runFuel kayo_block_local_types_step __k) := by
  unfold __kayo_fn_block_local_types_fuel
  rw [block_local_types_raw_succ]
  cases KayoProg.run (__kayo_body_block_local_types b env) (runFuel kayo_block_local_types_step __k) <;> rfl

theorem block_local_types_dispatch (__k : Nat) (b : KBlock) (env : CheckEnv) :
    runFuel kayo_block_local_types_step __k (.call_block_local_types b env) = tagOutcome kayo_block_local_typesOut.ret_block_local_types (__kayo_fn_block_local_types_fuel __k b env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [block_local_types_raw_succ, block_local_types_succ]

theorem block_local_types_return_tag (__k : Nat) (b : KBlock) (env : CheckEnv) (__out : kayo_block_local_typesOut)
    (__h : runFuel kayo_block_local_types_step __k (.call_block_local_types b env) = .ok __out) :
    ∃ __v : CheckEnv, __out = .ret_block_local_types __v ∧ __kayo_fn_block_local_types_fuel __k b env = .ok __v := by
  rw [block_local_types_dispatch] at __h
  cases __r : __kayo_fn_block_local_types_fuel __k b env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem block_local_types_request_eval {ε : Type} (__k : Nat) (b : KBlock) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_block_local_types (ε := ε) b env) (runFuel kayo_block_local_types_step __k) =
      match __kayo_fn_block_local_types_fuel __k b env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_block_local_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, block_local_types_dispatch]
  cases __kayo_fn_block_local_types_fuel __k b env <;> rfl

theorem block_local_types_request_run (__k : Nat) (b : KBlock) (env : CheckEnv) :
    KayoProg.run (__kayo_req_block_local_types (ε := Empty) b env) (runFuel kayo_block_local_types_step __k) = __kayo_fn_block_local_types_fuel __k b env := by
  unfold KayoProg.run
  rw [block_local_types_request_eval]
  cases __kayo_fn_block_local_types_fuel __k b env <;> rfl


theorem try_ok_machine_items_zero (items : (List KMachineItem)) :
    __kayo_fn_try_ok_machine_items_fuel 0 items = .timeout := rfl

theorem try_ok_machine_items_raw_succ (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_try_ok_machine_items_step (__k + 1) (.call_try_ok_machine_items items) =
      tagOutcome kayo_try_ok_machine_itemsOut.ret_try_ok_machine_items (KayoProg.run (__kayo_body_try_ok_machine_items items) (runFuel kayo_try_ok_machine_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_machine_items items) (runFuel kayo_try_ok_machine_items_step __k) kayo_try_ok_machine_itemsOut.ret_try_ok_machine_items

theorem try_ok_machine_items_succ (__k : Nat) (items : (List KMachineItem)) :
    __kayo_fn_try_ok_machine_items_fuel (__k + 1) items = KayoProg.run (__kayo_body_try_ok_machine_items items) (runFuel kayo_try_ok_machine_items_step __k) := by
  unfold __kayo_fn_try_ok_machine_items_fuel
  rw [try_ok_machine_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_machine_items items) (runFuel kayo_try_ok_machine_items_step __k) <;> rfl

theorem try_ok_machine_items_dispatch (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_try_ok_machine_items_step __k (.call_try_ok_machine_items items) = tagOutcome kayo_try_ok_machine_itemsOut.ret_try_ok_machine_items (__kayo_fn_try_ok_machine_items_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_machine_items_raw_succ, try_ok_machine_items_succ]

theorem try_ok_machine_items_return_tag (__k : Nat) (items : (List KMachineItem)) (__out : kayo_try_ok_machine_itemsOut)
    (__h : runFuel kayo_try_ok_machine_items_step __k (.call_try_ok_machine_items items) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_machine_items __v ∧ __kayo_fn_try_ok_machine_items_fuel __k items = .ok __v := by
  rw [try_ok_machine_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_machine_items_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_machine_items_request_eval {ε : Type} (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.eval (__kayo_req_try_ok_machine_items (ε := ε) items) (runFuel kayo_try_ok_machine_items_step __k) =
      match __kayo_fn_try_ok_machine_items_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_machine_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_machine_items_dispatch]
  cases __kayo_fn_try_ok_machine_items_fuel __k items <;> rfl

theorem try_ok_machine_items_request_run (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.run (__kayo_req_try_ok_machine_items (ε := Empty) items) (runFuel kayo_try_ok_machine_items_step __k) = __kayo_fn_try_ok_machine_items_fuel __k items := by
  unfold KayoProg.run
  rw [try_ok_machine_items_request_eval]
  cases __kayo_fn_try_ok_machine_items_fuel __k items <;> rfl


theorem least_nats_m5check_zero (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_m5check_fuel 0 ps args = .timeout := rfl

theorem least_nats_m5check_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_m5check_step (__k + 1) (.call_least_nats_m5check ps args) =
      tagOutcome kayo_least_nats_m5checkOut.ret_least_nats_m5check (KayoProg.run (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k) kayo_least_nats_m5checkOut.ret_least_nats_m5check

theorem least_nats_m5check_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_m5check_fuel (__k + 1) ps args = KayoProg.run (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k) := by
  unfold __kayo_fn_least_nats_m5check_fuel
  rw [least_nats_m5check_raw_succ]
  cases KayoProg.run (__kayo_body_least_nats_m5check ps args) (runFuel kayo_least_nats_m5check_step __k) <;> rfl

theorem least_nats_m5check_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_m5check_step __k (.call_least_nats_m5check ps args) = tagOutcome kayo_least_nats_m5checkOut.ret_least_nats_m5check (__kayo_fn_least_nats_m5check_fuel __k ps args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [least_nats_m5check_raw_succ, least_nats_m5check_succ]

theorem least_nats_m5check_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (__out : kayo_least_nats_m5checkOut)
    (__h : runFuel kayo_least_nats_m5check_step __k (.call_least_nats_m5check ps args) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_least_nats_m5check __v ∧ __kayo_fn_least_nats_m5check_fuel __k ps args = .ok __v := by
  rw [least_nats_m5check_dispatch] at __h
  cases __r : __kayo_fn_least_nats_m5check_fuel __k ps args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem least_nats_m5check_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.eval (__kayo_req_least_nats_m5check (ε := ε) ps args) (runFuel kayo_least_nats_m5check_step __k) =
      match __kayo_fn_least_nats_m5check_fuel __k ps args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_least_nats_m5check KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, least_nats_m5check_dispatch]
  cases __kayo_fn_least_nats_m5check_fuel __k ps args <;> rfl

theorem least_nats_m5check_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.run (__kayo_req_least_nats_m5check (ε := Empty) ps args) (runFuel kayo_least_nats_m5check_step __k) = __kayo_fn_least_nats_m5check_fuel __k ps args := by
  unfold KayoProg.run
  rw [least_nats_m5check_request_eval]
  cases __kayo_fn_least_nats_m5check_fuel __k ps args <;> rfl


theorem narrow_vars_zero (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_narrow_vars_fuel 0 e env vars = .timeout := rfl

theorem narrow_vars_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_narrow_vars_step (__k + 1) (.call_narrow_vars e env vars) =
      tagOutcome kayo_narrow_varsOut.ret_narrow_vars (KayoProg.run (__kayo_body_narrow_vars e env vars) (runFuel kayo_narrow_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_narrow_vars e env vars) (runFuel kayo_narrow_vars_step __k) kayo_narrow_varsOut.ret_narrow_vars

theorem narrow_vars_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_narrow_vars_fuel (__k + 1) e env vars = KayoProg.run (__kayo_body_narrow_vars e env vars) (runFuel kayo_narrow_vars_step __k) := by
  unfold __kayo_fn_narrow_vars_fuel
  rw [narrow_vars_raw_succ]
  cases KayoProg.run (__kayo_body_narrow_vars e env vars) (runFuel kayo_narrow_vars_step __k) <;> rfl

theorem narrow_vars_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_narrow_vars_step __k (.call_narrow_vars e env vars) = tagOutcome kayo_narrow_varsOut.ret_narrow_vars (__kayo_fn_narrow_vars_fuel __k e env vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [narrow_vars_raw_succ, narrow_vars_succ]

theorem narrow_vars_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) (__out : kayo_narrow_varsOut)
    (__h : runFuel kayo_narrow_vars_step __k (.call_narrow_vars e env vars) = .ok __out) :
    ∃ __v : ((KayoMap String SubValShape) × (KayoMap String SubValShape)), __out = .ret_narrow_vars __v ∧ __kayo_fn_narrow_vars_fuel __k e env vars = .ok __v := by
  rw [narrow_vars_dispatch] at __h
  cases __r : __kayo_fn_narrow_vars_fuel __k e env vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem narrow_vars_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_narrow_vars (ε := ε) e env vars) (runFuel kayo_narrow_vars_step __k) =
      match __kayo_fn_narrow_vars_fuel __k e env vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_narrow_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, narrow_vars_dispatch]
  cases __kayo_fn_narrow_vars_fuel __k e env vars <;> rfl

theorem narrow_vars_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_narrow_vars (ε := Empty) e env vars) (runFuel kayo_narrow_vars_step __k) = __kayo_fn_narrow_vars_fuel __k e env vars := by
  unfold KayoProg.run
  rw [narrow_vars_request_eval]
  cases __kayo_fn_narrow_vars_fuel __k e env vars <;> rfl


end KayoSpec
