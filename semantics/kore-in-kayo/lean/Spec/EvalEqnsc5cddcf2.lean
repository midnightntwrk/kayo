module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem binders_zero (p : KorePattern) (keys : (List String)) :
    __kayo_fn_binders_fuel 0 p keys = .timeout := rfl

theorem binders_raw_succ (__k : Nat) (p : KorePattern) (keys : (List String)) :
    runFuel kayo_binders_step (__k + 1) (.call_binders p keys) =
      tagOutcome kayo_bindersOut.ret_binders (KayoProg.run (__kayo_body_binders p keys) (runFuel kayo_binders_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_binders p keys) (runFuel kayo_binders_step __k) kayo_bindersOut.ret_binders

theorem binders_succ (__k : Nat) (p : KorePattern) (keys : (List String)) :
    __kayo_fn_binders_fuel (__k + 1) p keys = KayoProg.run (__kayo_body_binders p keys) (runFuel kayo_binders_step __k) := by
  unfold __kayo_fn_binders_fuel
  rw [binders_raw_succ]
  cases KayoProg.run (__kayo_body_binders p keys) (runFuel kayo_binders_step __k) <;> rfl

theorem binders_dispatch (__k : Nat) (p : KorePattern) (keys : (List String)) :
    runFuel kayo_binders_step __k (.call_binders p keys) = tagOutcome kayo_bindersOut.ret_binders (__kayo_fn_binders_fuel __k p keys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [binders_raw_succ, binders_succ]

theorem binders_return_tag (__k : Nat) (p : KorePattern) (keys : (List String)) (__out : kayo_bindersOut)
    (__h : runFuel kayo_binders_step __k (.call_binders p keys) = .ok __out) :
    ∃ __v : ((List String) × KorePattern), __out = .ret_binders __v ∧ __kayo_fn_binders_fuel __k p keys = .ok __v := by
  rw [binders_dispatch] at __h
  cases __r : __kayo_fn_binders_fuel __k p keys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem binders_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (keys : (List String)) :
    KayoProg.eval (__kayo_req_binders (ε := ε) p keys) (runFuel kayo_binders_step __k) =
      match __kayo_fn_binders_fuel __k p keys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_binders KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, binders_dispatch]
  cases __kayo_fn_binders_fuel __k p keys <;> rfl

theorem binders_request_run (__k : Nat) (p : KorePattern) (keys : (List String)) :
    KayoProg.run (__kayo_req_binders (ε := Empty) p keys) (runFuel kayo_binders_step __k) = __kayo_fn_binders_fuel __k p keys := by
  unfold KayoProg.run
  rw [binders_request_eval]
  cases __kayo_fn_binders_fuel __k p keys <;> rfl


theorem stands_called_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_stands_called_fuel 0 th p = .timeout := rfl

theorem stands_called_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_stands_called_step (__k + 1) (.call_stands_called th p) =
      tagOutcome kayo_stands_calledOut.ret_stands_called (KayoProg.run (__kayo_body_stands_called th p) (runFuel kayo_stands_called_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stands_called th p) (runFuel kayo_stands_called_step __k) kayo_stands_calledOut.ret_stands_called

theorem stands_called_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_stands_called_fuel (__k + 1) th p = KayoProg.run (__kayo_body_stands_called th p) (runFuel kayo_stands_called_step __k) := by
  unfold __kayo_fn_stands_called_fuel
  rw [stands_called_raw_succ]
  cases KayoProg.run (__kayo_body_stands_called th p) (runFuel kayo_stands_called_step __k) <;> rfl

theorem stands_called_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_stands_called_step __k (.call_stands_called th p) = tagOutcome kayo_stands_calledOut.ret_stands_called (__kayo_fn_stands_called_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stands_called_raw_succ, stands_called_succ]

theorem stands_called_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_stands_calledOut)
    (__h : runFuel kayo_stands_called_step __k (.call_stands_called th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_stands_called __v ∧ __kayo_fn_stands_called_fuel __k th p = .ok __v := by
  rw [stands_called_dispatch] at __h
  cases __r : __kayo_fn_stands_called_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stands_called_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stands_called (ε := ε) th p) (runFuel kayo_stands_called_step __k) =
      match __kayo_fn_stands_called_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stands_called KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stands_called_dispatch]
  cases __kayo_fn_stands_called_fuel __k th p <;> rfl

theorem stands_called_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_stands_called (ε := Empty) th p) (runFuel kayo_stands_called_step __k) = __kayo_fn_stands_called_fuel __k th p := by
  unfold KayoProg.run
  rw [stands_called_request_eval]
  cases __kayo_fn_stands_called_fuel __k th p <;> rfl


theorem split_equality_zero (th : Theory) (fuel : Int) (y : KorePattern) :
    __kayo_fn_split_equality_fuel 0 th fuel y = .timeout := rfl

theorem split_equality_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (y : KorePattern) :
    runFuel kayo_split_equality_step (__k + 1) (.call_split_equality th fuel y) =
      tagOutcome kayo_split_equalityOut.ret_split_equality (KayoProg.run (__kayo_body_split_equality th fuel y) (runFuel kayo_split_equality_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_split_equality th fuel y) (runFuel kayo_split_equality_step __k) kayo_split_equalityOut.ret_split_equality

theorem split_equality_succ (__k : Nat) (th : Theory) (fuel : Int) (y : KorePattern) :
    __kayo_fn_split_equality_fuel (__k + 1) th fuel y = KayoProg.run (__kayo_body_split_equality th fuel y) (runFuel kayo_split_equality_step __k) := by
  unfold __kayo_fn_split_equality_fuel
  rw [split_equality_raw_succ]
  cases KayoProg.run (__kayo_body_split_equality th fuel y) (runFuel kayo_split_equality_step __k) <;> rfl

theorem split_equality_dispatch (__k : Nat) (th : Theory) (fuel : Int) (y : KorePattern) :
    runFuel kayo_split_equality_step __k (.call_split_equality th fuel y) = tagOutcome kayo_split_equalityOut.ret_split_equality (__kayo_fn_split_equality_fuel __k th fuel y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [split_equality_raw_succ, split_equality_succ]

theorem split_equality_return_tag (__k : Nat) (th : Theory) (fuel : Int) (y : KorePattern) (__out : kayo_split_equalityOut)
    (__h : runFuel kayo_split_equality_step __k (.call_split_equality th fuel y) = .ok __out) :
    ∃ __v : (Option (List KorePattern)), __out = .ret_split_equality __v ∧ __kayo_fn_split_equality_fuel __k th fuel y = .ok __v := by
  rw [split_equality_dispatch] at __h
  cases __r : __kayo_fn_split_equality_fuel __k th fuel y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem split_equality_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (y : KorePattern) :
    KayoProg.eval (__kayo_req_split_equality (ε := ε) th fuel y) (runFuel kayo_split_equality_step __k) =
      match __kayo_fn_split_equality_fuel __k th fuel y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_split_equality KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, split_equality_dispatch]
  cases __kayo_fn_split_equality_fuel __k th fuel y <;> rfl

theorem split_equality_request_run (__k : Nat) (th : Theory) (fuel : Int) (y : KorePattern) :
    KayoProg.run (__kayo_req_split_equality (ε := Empty) th fuel y) (runFuel kayo_split_equality_step __k) = __kayo_fn_split_equality_fuel __k th fuel y := by
  unfold KayoProg.run
  rw [split_equality_request_eval]
  cases __kayo_fn_split_equality_fuel __k th fuel y <;> rfl


end KayoSpec
