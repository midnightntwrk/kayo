module
public import Spec.BuiltinsJson

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem items_zero (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_items_fuel 0 fuel cs i = .timeout := rfl

theorem items_raw_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_items_step (__k + 1) (.call_items fuel cs i) =
      tagOutcome kayo_itemsOut.ret_items (KayoProg.run (__kayo_body_items fuel cs i) (runFuel kayo_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_items fuel cs i) (runFuel kayo_items_step __k) kayo_itemsOut.ret_items

theorem items_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_items_fuel (__k + 1) fuel cs i = KayoProg.run (__kayo_body_items fuel cs i) (runFuel kayo_items_step __k) := by
  unfold __kayo_fn_items_fuel
  rw [items_raw_succ]
  cases KayoProg.run (__kayo_body_items fuel cs i) (runFuel kayo_items_step __k) <;> rfl

theorem items_dispatch (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_items_step __k (.call_items fuel cs i) = tagOutcome kayo_itemsOut.ret_items (__kayo_fn_items_fuel __k fuel cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [items_raw_succ, items_succ]

theorem items_return_tag (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) (__out : kayo_itemsOut)
    (__h : runFuel kayo_items_step __k (.call_items fuel cs i) = .ok __out) :
    ∃ __v : Scan, __out = .ret_items __v ∧ __kayo_fn_items_fuel __k fuel cs i = .ok __v := by
  rw [items_dispatch] at __h
  cases __r : __kayo_fn_items_fuel __k fuel cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem items_request_eval {ε : Type} (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_items (ε := ε) fuel cs i) (runFuel kayo_items_step __k) =
      match __kayo_fn_items_fuel __k fuel cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, items_dispatch]
  cases __kayo_fn_items_fuel __k fuel cs i <;> rfl

theorem items_request_run (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_items (ε := Empty) fuel cs i) (runFuel kayo_items_step __k) = __kayo_fn_items_fuel __k fuel cs i := by
  unfold KayoProg.run
  rw [items_request_eval]
  cases __kayo_fn_items_fuel __k fuel cs i <;> rfl


theorem members_zero (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_members_fuel 0 fuel cs i = .timeout := rfl

theorem members_raw_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_items_step (__k + 1) (.call_members fuel cs i) =
      tagOutcome kayo_itemsOut.ret_members (KayoProg.run (__kayo_body_members fuel cs i) (runFuel kayo_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_members fuel cs i) (runFuel kayo_items_step __k) kayo_itemsOut.ret_members

theorem members_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_members_fuel (__k + 1) fuel cs i = KayoProg.run (__kayo_body_members fuel cs i) (runFuel kayo_items_step __k) := by
  unfold __kayo_fn_members_fuel
  rw [members_raw_succ]
  cases KayoProg.run (__kayo_body_members fuel cs i) (runFuel kayo_items_step __k) <;> rfl

theorem members_dispatch (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_items_step __k (.call_members fuel cs i) = tagOutcome kayo_itemsOut.ret_members (__kayo_fn_members_fuel __k fuel cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [members_raw_succ, members_succ]

theorem members_return_tag (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) (__out : kayo_itemsOut)
    (__h : runFuel kayo_items_step __k (.call_members fuel cs i) = .ok __out) :
    ∃ __v : Scan, __out = .ret_members __v ∧ __kayo_fn_members_fuel __k fuel cs i = .ok __v := by
  rw [members_dispatch] at __h
  cases __r : __kayo_fn_members_fuel __k fuel cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem members_request_eval {ε : Type} (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_members (ε := ε) fuel cs i) (runFuel kayo_items_step __k) =
      match __kayo_fn_members_fuel __k fuel cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_members KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, members_dispatch]
  cases __kayo_fn_members_fuel __k fuel cs i <;> rfl

theorem members_request_run (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_members (ε := Empty) fuel cs i) (runFuel kayo_items_step __k) = __kayo_fn_members_fuel __k fuel cs i := by
  unfold KayoProg.run
  rw [members_request_eval]
  cases __kayo_fn_members_fuel __k fuel cs i <;> rfl


theorem value_zero (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_value_fuel 0 fuel cs i = .timeout := rfl

theorem value_raw_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_items_step (__k + 1) (.call_value fuel cs i) =
      tagOutcome kayo_itemsOut.ret_value (KayoProg.run (__kayo_body_value fuel cs i) (runFuel kayo_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_value fuel cs i) (runFuel kayo_items_step __k) kayo_itemsOut.ret_value

theorem value_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_value_fuel (__k + 1) fuel cs i = KayoProg.run (__kayo_body_value fuel cs i) (runFuel kayo_items_step __k) := by
  unfold __kayo_fn_value_fuel
  rw [value_raw_succ]
  cases KayoProg.run (__kayo_body_value fuel cs i) (runFuel kayo_items_step __k) <;> rfl

theorem value_dispatch (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_items_step __k (.call_value fuel cs i) = tagOutcome kayo_itemsOut.ret_value (__kayo_fn_value_fuel __k fuel cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [value_raw_succ, value_succ]

theorem value_return_tag (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) (__out : kayo_itemsOut)
    (__h : runFuel kayo_items_step __k (.call_value fuel cs i) = .ok __out) :
    ∃ __v : Scan, __out = .ret_value __v ∧ __kayo_fn_value_fuel __k fuel cs i = .ok __v := by
  rw [value_dispatch] at __h
  cases __r : __kayo_fn_value_fuel __k fuel cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem value_request_eval {ε : Type} (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_value (ε := ε) fuel cs i) (runFuel kayo_items_step __k) =
      match __kayo_fn_value_fuel __k fuel cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, value_dispatch]
  cases __kayo_fn_value_fuel __k fuel cs i <;> rfl

theorem value_request_run (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_value (ε := Empty) fuel cs i) (runFuel kayo_items_step __k) = __kayo_fn_value_fuel __k fuel cs i := by
  unfold KayoProg.run
  rw [value_request_eval]
  cases __kayo_fn_value_fuel __k fuel cs i <;> rfl


theorem digits_zero (cs : (List Int)) (i : Int) :
    __kayo_fn_digits_fuel 0 cs i = .timeout := rfl

theorem digits_raw_succ (__k : Nat) (cs : (List Int)) (i : Int) :
    runFuel kayo_digits_step (__k + 1) (.call_digits cs i) =
      tagOutcome kayo_digitsOut.ret_digits (KayoProg.run (__kayo_body_digits cs i) (runFuel kayo_digits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_digits cs i) (runFuel kayo_digits_step __k) kayo_digitsOut.ret_digits

theorem digits_succ (__k : Nat) (cs : (List Int)) (i : Int) :
    __kayo_fn_digits_fuel (__k + 1) cs i = KayoProg.run (__kayo_body_digits cs i) (runFuel kayo_digits_step __k) := by
  unfold __kayo_fn_digits_fuel
  rw [digits_raw_succ]
  cases KayoProg.run (__kayo_body_digits cs i) (runFuel kayo_digits_step __k) <;> rfl

theorem digits_dispatch (__k : Nat) (cs : (List Int)) (i : Int) :
    runFuel kayo_digits_step __k (.call_digits cs i) = tagOutcome kayo_digitsOut.ret_digits (__kayo_fn_digits_fuel __k cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [digits_raw_succ, digits_succ]

theorem digits_return_tag (__k : Nat) (cs : (List Int)) (i : Int) (__out : kayo_digitsOut)
    (__h : runFuel kayo_digits_step __k (.call_digits cs i) = .ok __out) :
    ∃ __v : Int, __out = .ret_digits __v ∧ __kayo_fn_digits_fuel __k cs i = .ok __v := by
  rw [digits_dispatch] at __h
  cases __r : __kayo_fn_digits_fuel __k cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem digits_request_eval {ε : Type} (__k : Nat) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_digits (ε := ε) cs i) (runFuel kayo_digits_step __k) =
      match __kayo_fn_digits_fuel __k cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_digits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, digits_dispatch]
  cases __kayo_fn_digits_fuel __k cs i <;> rfl

theorem digits_request_run (__k : Nat) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_digits (ε := Empty) cs i) (runFuel kayo_digits_step __k) = __kayo_fn_digits_fuel __k cs i := by
  unfold KayoProg.run
  rw [digits_request_eval]
  cases __kayo_fn_digits_fuel __k cs i <;> rfl


end KayoSpec
