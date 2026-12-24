module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem v2_nat_unknown_zero (t : KType) :
    __kayo_fn_v2_nat_unknown_fuel 0 t = .timeout := rfl

theorem v2_nat_unknown_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_unknown_step (__k + 1) (.call_v2_nat_unknown t) =
      tagOutcome kayo_v2_nat_unknownOut.ret_v2_nat_unknown (KayoProg.run (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k) kayo_v2_nat_unknownOut.ret_v2_nat_unknown

theorem v2_nat_unknown_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_unknown_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k) := by
  unfold __kayo_fn_v2_nat_unknown_fuel
  rw [v2_nat_unknown_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_unknown t) (runFuel kayo_v2_nat_unknown_step __k) <;> rfl

theorem v2_nat_unknown_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_unknown_step __k (.call_v2_nat_unknown t) = tagOutcome kayo_v2_nat_unknownOut.ret_v2_nat_unknown (__kayo_fn_v2_nat_unknown_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_unknown_raw_succ, v2_nat_unknown_succ]

theorem v2_nat_unknown_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_unknownOut)
    (__h : runFuel kayo_v2_nat_unknown_step __k (.call_v2_nat_unknown t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_nat_unknown __v ∧ __kayo_fn_v2_nat_unknown_fuel __k t = .ok __v := by
  rw [v2_nat_unknown_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_unknown_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_unknown_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_unknown (ε := ε) t) (runFuel kayo_v2_nat_unknown_step __k) =
      match __kayo_fn_v2_nat_unknown_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_unknown KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_unknown_dispatch]
  cases __kayo_fn_v2_nat_unknown_fuel __k t <;> rfl

theorem v2_nat_unknown_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_unknown (ε := Empty) t) (runFuel kayo_v2_nat_unknown_step __k) = __kayo_fn_v2_nat_unknown_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_unknown_request_eval]
  cases __kayo_fn_v2_nat_unknown_fuel __k t <;> rfl


theorem state_match_arms_value_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel 0 arms = .timeout := rfl

theorem state_match_arms_value_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_match_arms_value arms) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_match_arms_value

theorem state_match_arms_value_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel (__k + 1) arms = KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_match_arms_value_fuel
  rw [state_match_arms_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_match_arms_value_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (__kayo_fn_state_match_arms_value_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_match_arms_value_raw_succ, state_match_arms_value_succ]

theorem state_match_arms_value_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = .ok __out) :
    ∃ __v : (List KMatchArm), __out = .ret_state_match_arms_value __v ∧ __kayo_fn_state_match_arms_value_fuel __k arms = .ok __v := by
  rw [state_match_arms_value_dispatch] at __h
  cases __r : __kayo_fn_state_match_arms_value_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_match_arms_value_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_state_match_arms_value (ε := ε) arms) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_match_arms_value_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_match_arms_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_match_arms_value_dispatch]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl

theorem state_match_arms_value_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_state_match_arms_value (ε := Empty) arms) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_match_arms_value_fuel __k arms := by
  unfold KayoProg.run
  rw [state_match_arms_value_request_eval]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl


theorem state_value_zero (s : KStateExpr) :
    __kayo_fn_state_value_fuel 0 s = .timeout := rfl

theorem state_value_raw_succ (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_value s) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_value (KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_value

theorem state_value_succ (__k : Nat) (s : KStateExpr) :
    __kayo_fn_state_value_fuel (__k + 1) s = KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_value_fuel
  rw [state_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_value_dispatch (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = tagOutcome kayo_state_match_arms_valueOut.ret_state_value (__kayo_fn_state_value_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_value_raw_succ, state_value_succ]

theorem state_value_return_tag (__k : Nat) (s : KStateExpr) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_state_value __v ∧ __kayo_fn_state_value_fuel __k s = .ok __v := by
  rw [state_value_dispatch] at __h
  cases __r : __kayo_fn_state_value_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_value_request_eval {ε : Type} (__k : Nat) (s : KStateExpr) :
    KayoProg.eval (__kayo_req_state_value (ε := ε) s) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_value_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_value_dispatch]
  cases __kayo_fn_state_value_fuel __k s <;> rfl

theorem state_value_request_run (__k : Nat) (s : KStateExpr) :
    KayoProg.run (__kayo_req_state_value (ε := Empty) s) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_value_fuel __k s := by
  unfold KayoProg.run
  rw [state_value_request_eval]
  cases __kayo_fn_state_value_fuel __k s <;> rfl


end KayoSpec
