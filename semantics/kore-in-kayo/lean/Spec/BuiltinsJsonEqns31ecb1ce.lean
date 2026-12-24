module
public import Spec.BuiltinsJson

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem members_zero (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_members_fuel 0 fuel cs i = .timeout := rfl

theorem members_raw_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_members_step (__k + 1) (.call_members fuel cs i) =
      tagOutcome kayo_membersOut.ret_members (KayoProg.run (__kayo_body_members fuel cs i) (runFuel kayo_members_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_members fuel cs i) (runFuel kayo_members_step __k) kayo_membersOut.ret_members

theorem members_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_members_fuel (__k + 1) fuel cs i = KayoProg.run (__kayo_body_members fuel cs i) (runFuel kayo_members_step __k) := by
  unfold __kayo_fn_members_fuel
  rw [members_raw_succ]
  cases KayoProg.run (__kayo_body_members fuel cs i) (runFuel kayo_members_step __k) <;> rfl

theorem members_dispatch (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_members_step __k (.call_members fuel cs i) = tagOutcome kayo_membersOut.ret_members (__kayo_fn_members_fuel __k fuel cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [members_raw_succ, members_succ]

theorem members_return_tag (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) (__out : kayo_membersOut)
    (__h : runFuel kayo_members_step __k (.call_members fuel cs i) = .ok __out) :
    ∃ __v : Scan, __out = .ret_members __v ∧ __kayo_fn_members_fuel __k fuel cs i = .ok __v := by
  rw [members_dispatch] at __h
  cases __r : __kayo_fn_members_fuel __k fuel cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem members_request_eval {ε : Type} (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_members (ε := ε) fuel cs i) (runFuel kayo_members_step __k) =
      match __kayo_fn_members_fuel __k fuel cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_members KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, members_dispatch]
  cases __kayo_fn_members_fuel __k fuel cs i <;> rfl

theorem members_request_run (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_members (ε := Empty) fuel cs i) (runFuel kayo_members_step __k) = __kayo_fn_members_fuel __k fuel cs i := by
  unfold KayoProg.run
  rw [members_request_eval]
  cases __kayo_fn_members_fuel __k fuel cs i <;> rfl


theorem items_zero (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_items_fuel 0 fuel cs i = .timeout := rfl

theorem items_raw_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_members_step (__k + 1) (.call_items fuel cs i) =
      tagOutcome kayo_membersOut.ret_items (KayoProg.run (__kayo_body_items fuel cs i) (runFuel kayo_members_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_items fuel cs i) (runFuel kayo_members_step __k) kayo_membersOut.ret_items

theorem items_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_items_fuel (__k + 1) fuel cs i = KayoProg.run (__kayo_body_items fuel cs i) (runFuel kayo_members_step __k) := by
  unfold __kayo_fn_items_fuel
  rw [items_raw_succ]
  cases KayoProg.run (__kayo_body_items fuel cs i) (runFuel kayo_members_step __k) <;> rfl

theorem items_dispatch (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_members_step __k (.call_items fuel cs i) = tagOutcome kayo_membersOut.ret_items (__kayo_fn_items_fuel __k fuel cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [items_raw_succ, items_succ]

theorem items_return_tag (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) (__out : kayo_membersOut)
    (__h : runFuel kayo_members_step __k (.call_items fuel cs i) = .ok __out) :
    ∃ __v : Scan, __out = .ret_items __v ∧ __kayo_fn_items_fuel __k fuel cs i = .ok __v := by
  rw [items_dispatch] at __h
  cases __r : __kayo_fn_items_fuel __k fuel cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem items_request_eval {ε : Type} (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_items (ε := ε) fuel cs i) (runFuel kayo_members_step __k) =
      match __kayo_fn_items_fuel __k fuel cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, items_dispatch]
  cases __kayo_fn_items_fuel __k fuel cs i <;> rfl

theorem items_request_run (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_items (ε := Empty) fuel cs i) (runFuel kayo_members_step __k) = __kayo_fn_items_fuel __k fuel cs i := by
  unfold KayoProg.run
  rw [items_request_eval]
  cases __kayo_fn_items_fuel __k fuel cs i <;> rfl


theorem value_zero (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_value_fuel 0 fuel cs i = .timeout := rfl

theorem value_raw_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_members_step (__k + 1) (.call_value fuel cs i) =
      tagOutcome kayo_membersOut.ret_value (KayoProg.run (__kayo_body_value fuel cs i) (runFuel kayo_members_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_value fuel cs i) (runFuel kayo_members_step __k) kayo_membersOut.ret_value

theorem value_succ (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    __kayo_fn_value_fuel (__k + 1) fuel cs i = KayoProg.run (__kayo_body_value fuel cs i) (runFuel kayo_members_step __k) := by
  unfold __kayo_fn_value_fuel
  rw [value_raw_succ]
  cases KayoProg.run (__kayo_body_value fuel cs i) (runFuel kayo_members_step __k) <;> rfl

theorem value_dispatch (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    runFuel kayo_members_step __k (.call_value fuel cs i) = tagOutcome kayo_membersOut.ret_value (__kayo_fn_value_fuel __k fuel cs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [value_raw_succ, value_succ]

theorem value_return_tag (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) (__out : kayo_membersOut)
    (__h : runFuel kayo_members_step __k (.call_value fuel cs i) = .ok __out) :
    ∃ __v : Scan, __out = .ret_value __v ∧ __kayo_fn_value_fuel __k fuel cs i = .ok __v := by
  rw [value_dispatch] at __h
  cases __r : __kayo_fn_value_fuel __k fuel cs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem value_request_eval {ε : Type} (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.eval (__kayo_req_value (ε := ε) fuel cs i) (runFuel kayo_members_step __k) =
      match __kayo_fn_value_fuel __k fuel cs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, value_dispatch]
  cases __kayo_fn_value_fuel __k fuel cs i <;> rfl

theorem value_request_run (__k : Nat) (fuel : Int) (cs : (List Int)) (i : Int) :
    KayoProg.run (__kayo_req_value (ε := Empty) fuel cs i) (runFuel kayo_members_step __k) = __kayo_fn_value_fuel __k fuel cs i := by
  unfold KayoProg.run
  rw [value_request_eval]
  cases __kayo_fn_value_fuel __k fuel cs i <;> rfl


theorem json_quoted_zero (cs : (List Int)) (i : Int) (place : Int) :
    __kayo_fn_json_quoted_fuel 0 cs i place = .timeout := rfl

theorem json_quoted_raw_succ (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    runFuel kayo_json_quoted_step (__k + 1) (.call_json_quoted cs i place) =
      tagOutcome kayo_json_quotedOut.ret_json_quoted (KayoProg.run (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k) kayo_json_quotedOut.ret_json_quoted

theorem json_quoted_succ (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    __kayo_fn_json_quoted_fuel (__k + 1) cs i place = KayoProg.run (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k) := by
  unfold __kayo_fn_json_quoted_fuel
  rw [json_quoted_raw_succ]
  cases KayoProg.run (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k) <;> rfl

theorem json_quoted_dispatch (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    runFuel kayo_json_quoted_step __k (.call_json_quoted cs i place) = tagOutcome kayo_json_quotedOut.ret_json_quoted (__kayo_fn_json_quoted_fuel __k cs i place) := by
  cases __k with
  | zero => rfl
  | succ k => rw [json_quoted_raw_succ, json_quoted_succ]

theorem json_quoted_return_tag (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) (__out : kayo_json_quotedOut)
    (__h : runFuel kayo_json_quoted_step __k (.call_json_quoted cs i place) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_json_quoted __v ∧ __kayo_fn_json_quoted_fuel __k cs i place = .ok __v := by
  rw [json_quoted_dispatch] at __h
  cases __r : __kayo_fn_json_quoted_fuel __k cs i place <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem json_quoted_request_eval {ε : Type} (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    KayoProg.eval (__kayo_req_json_quoted (ε := ε) cs i place) (runFuel kayo_json_quoted_step __k) =
      match __kayo_fn_json_quoted_fuel __k cs i place with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_json_quoted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, json_quoted_dispatch]
  cases __kayo_fn_json_quoted_fuel __k cs i place <;> rfl

theorem json_quoted_request_run (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    KayoProg.run (__kayo_req_json_quoted (ε := Empty) cs i place) (runFuel kayo_json_quoted_step __k) = __kayo_fn_json_quoted_fuel __k cs i place := by
  unfold KayoProg.run
  rw [json_quoted_request_eval]
  cases __kayo_fn_json_quoted_fuel __k cs i place <;> rfl


end KayoSpec
