module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_ok_rule_body_zero (body : KRuleBody) :
    __kayo_fn_try_ok_rule_body_fuel 0 body = .timeout := rfl

theorem try_ok_rule_body_raw_succ (__k : Nat) (body : KRuleBody) :
    runFuel kayo_try_ok_rule_body_step (__k + 1) (.call_try_ok_rule_body body) =
      tagOutcome kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body (KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body

theorem try_ok_rule_body_succ (__k : Nat) (body : KRuleBody) :
    __kayo_fn_try_ok_rule_body_fuel (__k + 1) body = KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) := by
  unfold __kayo_fn_try_ok_rule_body_fuel
  rw [try_ok_rule_body_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_rule_body body) (runFuel kayo_try_ok_rule_body_step __k) <;> rfl

theorem try_ok_rule_body_dispatch (__k : Nat) (body : KRuleBody) :
    runFuel kayo_try_ok_rule_body_step __k (.call_try_ok_rule_body body) = tagOutcome kayo_try_ok_rule_bodyOut.ret_try_ok_rule_body (__kayo_fn_try_ok_rule_body_fuel __k body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_rule_body_raw_succ, try_ok_rule_body_succ]

theorem try_ok_rule_body_return_tag (__k : Nat) (body : KRuleBody) (__out : kayo_try_ok_rule_bodyOut)
    (__h : runFuel kayo_try_ok_rule_body_step __k (.call_try_ok_rule_body body) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_rule_body __v ∧ __kayo_fn_try_ok_rule_body_fuel __k body = .ok __v := by
  rw [try_ok_rule_body_dispatch] at __h
  cases __r : __kayo_fn_try_ok_rule_body_fuel __k body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_rule_body_request_eval {ε : Type} (__k : Nat) (body : KRuleBody) :
    KayoProg.eval (__kayo_req_try_ok_rule_body (ε := ε) body) (runFuel kayo_try_ok_rule_body_step __k) =
      match __kayo_fn_try_ok_rule_body_fuel __k body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_rule_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_rule_body_dispatch]
  cases __kayo_fn_try_ok_rule_body_fuel __k body <;> rfl

theorem try_ok_rule_body_request_run (__k : Nat) (body : KRuleBody) :
    KayoProg.run (__kayo_req_try_ok_rule_body (ε := Empty) body) (runFuel kayo_try_ok_rule_body_step __k) = __kayo_fn_try_ok_rule_body_fuel __k body := by
  unfold KayoProg.run
  rw [try_ok_rule_body_request_eval]
  cases __kayo_fn_try_ok_rule_body_fuel __k body <;> rfl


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


theorem try_ok_top_item_zero (item : KTopItem) :
    __kayo_fn_try_ok_top_item_fuel 0 item = .timeout := rfl

theorem try_ok_top_item_raw_succ (__k : Nat) (item : KTopItem) :
    runFuel kayo_try_ok_top_item_step (__k + 1) (.call_try_ok_top_item item) =
      tagOutcome kayo_try_ok_top_itemOut.ret_try_ok_top_item (KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) kayo_try_ok_top_itemOut.ret_try_ok_top_item

theorem try_ok_top_item_succ (__k : Nat) (item : KTopItem) :
    __kayo_fn_try_ok_top_item_fuel (__k + 1) item = KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) := by
  unfold __kayo_fn_try_ok_top_item_fuel
  rw [try_ok_top_item_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_top_item item) (runFuel kayo_try_ok_top_item_step __k) <;> rfl

theorem try_ok_top_item_dispatch (__k : Nat) (item : KTopItem) :
    runFuel kayo_try_ok_top_item_step __k (.call_try_ok_top_item item) = tagOutcome kayo_try_ok_top_itemOut.ret_try_ok_top_item (__kayo_fn_try_ok_top_item_fuel __k item) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_top_item_raw_succ, try_ok_top_item_succ]

theorem try_ok_top_item_return_tag (__k : Nat) (item : KTopItem) (__out : kayo_try_ok_top_itemOut)
    (__h : runFuel kayo_try_ok_top_item_step __k (.call_try_ok_top_item item) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_top_item __v ∧ __kayo_fn_try_ok_top_item_fuel __k item = .ok __v := by
  rw [try_ok_top_item_dispatch] at __h
  cases __r : __kayo_fn_try_ok_top_item_fuel __k item <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_top_item_request_eval {ε : Type} (__k : Nat) (item : KTopItem) :
    KayoProg.eval (__kayo_req_try_ok_top_item (ε := ε) item) (runFuel kayo_try_ok_top_item_step __k) =
      match __kayo_fn_try_ok_top_item_fuel __k item with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_top_item KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_top_item_dispatch]
  cases __kayo_fn_try_ok_top_item_fuel __k item <;> rfl

theorem try_ok_top_item_request_run (__k : Nat) (item : KTopItem) :
    KayoProg.run (__kayo_req_try_ok_top_item (ε := Empty) item) (runFuel kayo_try_ok_top_item_step __k) = __kayo_fn_try_ok_top_item_fuel __k item := by
  unfold KayoProg.run
  rw [try_ok_top_item_request_eval]
  cases __kayo_fn_try_ok_top_item_fuel __k item <;> rfl


theorem try_ok_top_items_zero (items : (List KTopItem)) :
    __kayo_fn_try_ok_top_items_fuel 0 items = .timeout := rfl

theorem try_ok_top_items_raw_succ (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_try_ok_top_items_step (__k + 1) (.call_try_ok_top_items items) =
      tagOutcome kayo_try_ok_top_itemsOut.ret_try_ok_top_items (KayoProg.run (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k) kayo_try_ok_top_itemsOut.ret_try_ok_top_items

theorem try_ok_top_items_succ (__k : Nat) (items : (List KTopItem)) :
    __kayo_fn_try_ok_top_items_fuel (__k + 1) items = KayoProg.run (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k) := by
  unfold __kayo_fn_try_ok_top_items_fuel
  rw [try_ok_top_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k) <;> rfl

theorem try_ok_top_items_dispatch (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_try_ok_top_items_step __k (.call_try_ok_top_items items) = tagOutcome kayo_try_ok_top_itemsOut.ret_try_ok_top_items (__kayo_fn_try_ok_top_items_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_top_items_raw_succ, try_ok_top_items_succ]

theorem try_ok_top_items_return_tag (__k : Nat) (items : (List KTopItem)) (__out : kayo_try_ok_top_itemsOut)
    (__h : runFuel kayo_try_ok_top_items_step __k (.call_try_ok_top_items items) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_top_items __v ∧ __kayo_fn_try_ok_top_items_fuel __k items = .ok __v := by
  rw [try_ok_top_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_top_items_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_top_items_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) :
    KayoProg.eval (__kayo_req_try_ok_top_items (ε := ε) items) (runFuel kayo_try_ok_top_items_step __k) =
      match __kayo_fn_try_ok_top_items_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_top_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_top_items_dispatch]
  cases __kayo_fn_try_ok_top_items_fuel __k items <;> rfl

theorem try_ok_top_items_request_run (__k : Nat) (items : (List KTopItem)) :
    KayoProg.run (__kayo_req_try_ok_top_items (ε := Empty) items) (runFuel kayo_try_ok_top_items_step __k) = __kayo_fn_try_ok_top_items_fuel __k items := by
  unfold KayoProg.run
  rw [try_ok_top_items_request_eval]
  cases __kayo_fn_try_ok_top_items_fuel __k items <;> rfl


end KayoSpec
