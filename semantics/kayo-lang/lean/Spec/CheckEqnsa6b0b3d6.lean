module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


end KayoSpec
