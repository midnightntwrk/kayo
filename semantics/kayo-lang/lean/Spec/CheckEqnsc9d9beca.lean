module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem nat_equations_zero (formals : (List KType)) (actuals : (List KType)) :
    __kayo_fn_nat_equations_fuel 0 formals actuals = .timeout := rfl

theorem nat_equations_raw_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    runFuel kayo_nat_equations_step (__k + 1) (.call_nat_equations formals actuals) =
      tagOutcome kayo_nat_equationsOut.ret_nat_equations (KayoProg.run (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k) kayo_nat_equationsOut.ret_nat_equations

theorem nat_equations_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    __kayo_fn_nat_equations_fuel (__k + 1) formals actuals = KayoProg.run (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k) := by
  unfold __kayo_fn_nat_equations_fuel
  rw [nat_equations_raw_succ]
  cases KayoProg.run (__kayo_body_nat_equations formals actuals) (runFuel kayo_nat_equations_step __k) <;> rfl

theorem nat_equations_dispatch (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    runFuel kayo_nat_equations_step __k (.call_nat_equations formals actuals) = tagOutcome kayo_nat_equationsOut.ret_nat_equations (__kayo_fn_nat_equations_fuel __k formals actuals) := by
  cases __k with
  | zero => rfl
  | succ k => rw [nat_equations_raw_succ, nat_equations_succ]

theorem nat_equations_return_tag (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (__out : kayo_nat_equationsOut)
    (__h : runFuel kayo_nat_equations_step __k (.call_nat_equations formals actuals) = .ok __out) :
    ∃ __v : (List (KType × KType)), __out = .ret_nat_equations __v ∧ __kayo_fn_nat_equations_fuel __k formals actuals = .ok __v := by
  rw [nat_equations_dispatch] at __h
  cases __r : __kayo_fn_nat_equations_fuel __k formals actuals <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem nat_equations_request_eval {ε : Type} (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    KayoProg.eval (__kayo_req_nat_equations (ε := ε) formals actuals) (runFuel kayo_nat_equations_step __k) =
      match __kayo_fn_nat_equations_fuel __k formals actuals with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_nat_equations KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, nat_equations_dispatch]
  cases __kayo_fn_nat_equations_fuel __k formals actuals <;> rfl

theorem nat_equations_request_run (__k : Nat) (formals : (List KType)) (actuals : (List KType)) :
    KayoProg.run (__kayo_req_nat_equations (ε := Empty) formals actuals) (runFuel kayo_nat_equations_step __k) = __kayo_fn_nat_equations_fuel __k formals actuals := by
  unfold KayoProg.run
  rw [nat_equations_request_eval]
  cases __kayo_fn_nat_equations_fuel __k formals actuals <;> rfl


theorem desugar_hook_binds_pipes_zero (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel 0 hbs = .timeout := rfl

theorem desugar_hook_binds_pipes_raw_succ (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step (__k + 1) (.call_desugar_hook_binds_pipes hbs) =
      tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes

theorem desugar_hook_binds_pipes_succ (__k : Nat) (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel (__k + 1) hbs = KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_binds_pipes_fuel
  rw [desugar_hook_binds_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) <;> rfl

theorem desugar_hook_binds_pipes_dispatch (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (__kayo_fn_desugar_hook_binds_pipes_fuel __k hbs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_binds_pipes_raw_succ, desugar_hook_binds_pipes_succ]

theorem desugar_hook_binds_pipes_return_tag (__k : Nat) (hbs : (List KHookBind)) (__out : kayo_desugar_hook_binds_pipesOut)
    (__h : runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = .ok __out) :
    ∃ __v : (Except String (List KHookBind)), __out = .ret_desugar_hook_binds_pipes __v ∧ __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs = .ok __v := by
  rw [desugar_hook_binds_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_binds_pipes_request_eval {ε : Type} (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.eval (__kayo_req_desugar_hook_binds_pipes (ε := ε) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) =
      match __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_binds_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_binds_pipes_dispatch]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl

theorem desugar_hook_binds_pipes_request_run (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.run (__kayo_req_desugar_hook_binds_pipes (ε := Empty) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) = __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs := by
  unfold KayoProg.run
  rw [desugar_hook_binds_pipes_request_eval]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl


theorem try_ok_abi_items_zero (xs : (List KAbiItem)) :
    __kayo_fn_try_ok_abi_items_fuel 0 xs = .timeout := rfl

theorem try_ok_abi_items_raw_succ (__k : Nat) (xs : (List KAbiItem)) :
    runFuel kayo_try_ok_abi_items_step (__k + 1) (.call_try_ok_abi_items xs) =
      tagOutcome kayo_try_ok_abi_itemsOut.ret_try_ok_abi_items (KayoProg.run (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k) kayo_try_ok_abi_itemsOut.ret_try_ok_abi_items

theorem try_ok_abi_items_succ (__k : Nat) (xs : (List KAbiItem)) :
    __kayo_fn_try_ok_abi_items_fuel (__k + 1) xs = KayoProg.run (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k) := by
  unfold __kayo_fn_try_ok_abi_items_fuel
  rw [try_ok_abi_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k) <;> rfl

theorem try_ok_abi_items_dispatch (__k : Nat) (xs : (List KAbiItem)) :
    runFuel kayo_try_ok_abi_items_step __k (.call_try_ok_abi_items xs) = tagOutcome kayo_try_ok_abi_itemsOut.ret_try_ok_abi_items (__kayo_fn_try_ok_abi_items_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_abi_items_raw_succ, try_ok_abi_items_succ]

theorem try_ok_abi_items_return_tag (__k : Nat) (xs : (List KAbiItem)) (__out : kayo_try_ok_abi_itemsOut)
    (__h : runFuel kayo_try_ok_abi_items_step __k (.call_try_ok_abi_items xs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_abi_items __v ∧ __kayo_fn_try_ok_abi_items_fuel __k xs = .ok __v := by
  rw [try_ok_abi_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_abi_items_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_abi_items_request_eval {ε : Type} (__k : Nat) (xs : (List KAbiItem)) :
    KayoProg.eval (__kayo_req_try_ok_abi_items (ε := ε) xs) (runFuel kayo_try_ok_abi_items_step __k) =
      match __kayo_fn_try_ok_abi_items_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_abi_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_abi_items_dispatch]
  cases __kayo_fn_try_ok_abi_items_fuel __k xs <;> rfl

theorem try_ok_abi_items_request_run (__k : Nat) (xs : (List KAbiItem)) :
    KayoProg.run (__kayo_req_try_ok_abi_items (ε := Empty) xs) (runFuel kayo_try_ok_abi_items_step __k) = __kayo_fn_try_ok_abi_items_fuel __k xs := by
  unfold KayoProg.run
  rw [try_ok_abi_items_request_eval]
  cases __kayo_fn_try_ok_abi_items_fuel __k xs <;> rfl


end KayoSpec
