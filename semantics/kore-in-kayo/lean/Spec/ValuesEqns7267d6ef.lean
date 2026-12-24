module
public import Spec.Values

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem held_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_held_fuel 0 th p = .timeout := rfl

theorem held_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_held_step (__k + 1) (.call_held th p) =
      tagOutcome kayo_heldOut.ret_held (KayoProg.run (__kayo_body_held th p) (runFuel kayo_held_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held th p) (runFuel kayo_held_step __k) kayo_heldOut.ret_held

theorem held_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_held_fuel (__k + 1) th p = KayoProg.run (__kayo_body_held th p) (runFuel kayo_held_step __k) := by
  unfold __kayo_fn_held_fuel
  rw [held_raw_succ]
  cases KayoProg.run (__kayo_body_held th p) (runFuel kayo_held_step __k) <;> rfl

theorem held_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_held_step __k (.call_held th p) = tagOutcome kayo_heldOut.ret_held (__kayo_fn_held_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_raw_succ, held_succ]

theorem held_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_heldOut)
    (__h : runFuel kayo_held_step __k (.call_held th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_held __v ∧ __kayo_fn_held_fuel __k th p = .ok __v := by
  rw [held_dispatch] at __h
  cases __r : __kayo_fn_held_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_held (ε := ε) th p) (runFuel kayo_held_step __k) =
      match __kayo_fn_held_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_dispatch]
  cases __kayo_fn_held_fuel __k th p <;> rfl

theorem held_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_held (ε := Empty) th p) (runFuel kayo_held_step __k) = __kayo_fn_held_fuel __k th p := by
  unfold KayoProg.run
  rw [held_request_eval]
  cases __kayo_fn_held_fuel __k th p <;> rfl


theorem surely_valued_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_surely_valued_fuel 0 th p = .timeout := rfl

theorem surely_valued_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_surely_valued_step (__k + 1) (.call_surely_valued th p) =
      tagOutcome kayo_surely_valuedOut.ret_surely_valued (KayoProg.run (__kayo_body_surely_valued th p) (runFuel kayo_surely_valued_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_surely_valued th p) (runFuel kayo_surely_valued_step __k) kayo_surely_valuedOut.ret_surely_valued

theorem surely_valued_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_surely_valued_fuel (__k + 1) th p = KayoProg.run (__kayo_body_surely_valued th p) (runFuel kayo_surely_valued_step __k) := by
  unfold __kayo_fn_surely_valued_fuel
  rw [surely_valued_raw_succ]
  cases KayoProg.run (__kayo_body_surely_valued th p) (runFuel kayo_surely_valued_step __k) <;> rfl

theorem surely_valued_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_surely_valued_step __k (.call_surely_valued th p) = tagOutcome kayo_surely_valuedOut.ret_surely_valued (__kayo_fn_surely_valued_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [surely_valued_raw_succ, surely_valued_succ]

theorem surely_valued_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_surely_valuedOut)
    (__h : runFuel kayo_surely_valued_step __k (.call_surely_valued th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_surely_valued __v ∧ __kayo_fn_surely_valued_fuel __k th p = .ok __v := by
  rw [surely_valued_dispatch] at __h
  cases __r : __kayo_fn_surely_valued_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem surely_valued_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_surely_valued (ε := ε) th p) (runFuel kayo_surely_valued_step __k) =
      match __kayo_fn_surely_valued_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_surely_valued KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, surely_valued_dispatch]
  cases __kayo_fn_surely_valued_fuel __k th p <;> rfl

theorem surely_valued_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_surely_valued (ε := Empty) th p) (runFuel kayo_surely_valued_step __k) = __kayo_fn_surely_valued_fuel __k th p := by
  unfold KayoProg.run
  rw [surely_valued_request_eval]
  cases __kayo_fn_surely_valued_fuel __k th p <;> rfl


theorem holds_array_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_array_fuel 0 th p = .timeout := rfl

theorem holds_array_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_array_step (__k + 1) (.call_holds_array th p) =
      tagOutcome kayo_holds_arrayOut.ret_holds_array (KayoProg.run (__kayo_body_holds_array th p) (runFuel kayo_holds_array_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_array th p) (runFuel kayo_holds_array_step __k) kayo_holds_arrayOut.ret_holds_array

theorem holds_array_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_array_fuel (__k + 1) th p = KayoProg.run (__kayo_body_holds_array th p) (runFuel kayo_holds_array_step __k) := by
  unfold __kayo_fn_holds_array_fuel
  rw [holds_array_raw_succ]
  cases KayoProg.run (__kayo_body_holds_array th p) (runFuel kayo_holds_array_step __k) <;> rfl

theorem holds_array_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_array_step __k (.call_holds_array th p) = tagOutcome kayo_holds_arrayOut.ret_holds_array (__kayo_fn_holds_array_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_array_raw_succ, holds_array_succ]

theorem holds_array_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_holds_arrayOut)
    (__h : runFuel kayo_holds_array_step __k (.call_holds_array th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_array __v ∧ __kayo_fn_holds_array_fuel __k th p = .ok __v := by
  rw [holds_array_dispatch] at __h
  cases __r : __kayo_fn_holds_array_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_array_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_array (ε := ε) th p) (runFuel kayo_holds_array_step __k) =
      match __kayo_fn_holds_array_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_array KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_array_dispatch]
  cases __kayo_fn_holds_array_fuel __k th p <;> rfl

theorem holds_array_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_array (ε := Empty) th p) (runFuel kayo_holds_array_step __k) = __kayo_fn_holds_array_fuel __k th p := by
  unfold KayoProg.run
  rw [holds_array_request_eval]
  cases __kayo_fn_holds_array_fuel __k th p <;> rfl


end KayoSpec
