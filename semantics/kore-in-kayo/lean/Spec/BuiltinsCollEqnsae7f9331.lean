module
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_unwritten_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_unwritten_fuel 0 th p = .timeout := rfl

theorem holds_unwritten_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_unwritten_step (__k + 1) (.call_holds_unwritten th p) =
      tagOutcome kayo_holds_unwrittenOut.ret_holds_unwritten (KayoProg.run (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k) kayo_holds_unwrittenOut.ret_holds_unwritten

theorem holds_unwritten_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_unwritten_fuel (__k + 1) th p = KayoProg.run (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k) := by
  unfold __kayo_fn_holds_unwritten_fuel
  rw [holds_unwritten_raw_succ]
  cases KayoProg.run (__kayo_body_holds_unwritten th p) (runFuel kayo_holds_unwritten_step __k) <;> rfl

theorem holds_unwritten_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_unwritten_step __k (.call_holds_unwritten th p) = tagOutcome kayo_holds_unwrittenOut.ret_holds_unwritten (__kayo_fn_holds_unwritten_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_unwritten_raw_succ, holds_unwritten_succ]

theorem holds_unwritten_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_holds_unwrittenOut)
    (__h : runFuel kayo_holds_unwritten_step __k (.call_holds_unwritten th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_unwritten __v ∧ __kayo_fn_holds_unwritten_fuel __k th p = .ok __v := by
  rw [holds_unwritten_dispatch] at __h
  cases __r : __kayo_fn_holds_unwritten_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_unwritten_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_unwritten (ε := ε) th p) (runFuel kayo_holds_unwritten_step __k) =
      match __kayo_fn_holds_unwritten_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_unwritten KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_unwritten_dispatch]
  cases __kayo_fn_holds_unwritten_fuel __k th p <;> rfl

theorem holds_unwritten_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_unwritten (ε := Empty) th p) (runFuel kayo_holds_unwritten_step __k) = __kayo_fn_holds_unwritten_fuel __k th p := by
  unfold KayoProg.run
  rw [holds_unwritten_request_eval]
  cases __kayo_fn_holds_unwritten_fuel __k th p <;> rfl


theorem occurs_in_zero (x : KorePattern) (p : KorePattern) :
    __kayo_fn_occurs_in_fuel 0 x p = .timeout := rfl

theorem occurs_in_raw_succ (__k : Nat) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_occurs_in_step (__k + 1) (.call_occurs_in x p) =
      tagOutcome kayo_occurs_inOut.ret_occurs_in (KayoProg.run (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k) kayo_occurs_inOut.ret_occurs_in

theorem occurs_in_succ (__k : Nat) (x : KorePattern) (p : KorePattern) :
    __kayo_fn_occurs_in_fuel (__k + 1) x p = KayoProg.run (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k) := by
  unfold __kayo_fn_occurs_in_fuel
  rw [occurs_in_raw_succ]
  cases KayoProg.run (__kayo_body_occurs_in x p) (runFuel kayo_occurs_in_step __k) <;> rfl

theorem occurs_in_dispatch (__k : Nat) (x : KorePattern) (p : KorePattern) :
    runFuel kayo_occurs_in_step __k (.call_occurs_in x p) = tagOutcome kayo_occurs_inOut.ret_occurs_in (__kayo_fn_occurs_in_fuel __k x p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [occurs_in_raw_succ, occurs_in_succ]

theorem occurs_in_return_tag (__k : Nat) (x : KorePattern) (p : KorePattern) (__out : kayo_occurs_inOut)
    (__h : runFuel kayo_occurs_in_step __k (.call_occurs_in x p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_occurs_in __v ∧ __kayo_fn_occurs_in_fuel __k x p = .ok __v := by
  rw [occurs_in_dispatch] at __h
  cases __r : __kayo_fn_occurs_in_fuel __k x p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem occurs_in_request_eval {ε : Type} (__k : Nat) (x : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_occurs_in (ε := ε) x p) (runFuel kayo_occurs_in_step __k) =
      match __kayo_fn_occurs_in_fuel __k x p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_occurs_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, occurs_in_dispatch]
  cases __kayo_fn_occurs_in_fuel __k x p <;> rfl

theorem occurs_in_request_run (__k : Nat) (x : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_occurs_in (ε := Empty) x p) (runFuel kayo_occurs_in_step __k) = __kayo_fn_occurs_in_fuel __k x p := by
  unfold KayoProg.run
  rw [occurs_in_request_eval]
  cases __kayo_fn_occurs_in_fuel __k x p <;> rfl


theorem counted_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_counted_fuel 0 th p = .timeout := rfl

theorem counted_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_counted_step (__k + 1) (.call_counted th p) =
      tagOutcome kayo_countedOut.ret_counted (KayoProg.run (__kayo_body_counted th p) (runFuel kayo_counted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_counted th p) (runFuel kayo_counted_step __k) kayo_countedOut.ret_counted

theorem counted_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_counted_fuel (__k + 1) th p = KayoProg.run (__kayo_body_counted th p) (runFuel kayo_counted_step __k) := by
  unfold __kayo_fn_counted_fuel
  rw [counted_raw_succ]
  cases KayoProg.run (__kayo_body_counted th p) (runFuel kayo_counted_step __k) <;> rfl

theorem counted_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_counted_step __k (.call_counted th p) = tagOutcome kayo_countedOut.ret_counted (__kayo_fn_counted_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [counted_raw_succ, counted_succ]

theorem counted_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_countedOut)
    (__h : runFuel kayo_counted_step __k (.call_counted th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_counted __v ∧ __kayo_fn_counted_fuel __k th p = .ok __v := by
  rw [counted_dispatch] at __h
  cases __r : __kayo_fn_counted_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem counted_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_counted (ε := ε) th p) (runFuel kayo_counted_step __k) =
      match __kayo_fn_counted_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_counted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, counted_dispatch]
  cases __kayo_fn_counted_fuel __k th p <;> rfl

theorem counted_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_counted (ε := Empty) th p) (runFuel kayo_counted_step __k) = __kayo_fn_counted_fuel __k th p := by
  unfold KayoProg.run
  rw [counted_request_eval]
  cases __kayo_fn_counted_fuel __k th p <;> rfl


theorem certain_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_certain_fuel 0 th p = .timeout := rfl

theorem certain_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_counted_step (__k + 1) (.call_certain th p) =
      tagOutcome kayo_countedOut.ret_certain (KayoProg.run (__kayo_body_certain th p) (runFuel kayo_counted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_certain th p) (runFuel kayo_counted_step __k) kayo_countedOut.ret_certain

theorem certain_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_certain_fuel (__k + 1) th p = KayoProg.run (__kayo_body_certain th p) (runFuel kayo_counted_step __k) := by
  unfold __kayo_fn_certain_fuel
  rw [certain_raw_succ]
  cases KayoProg.run (__kayo_body_certain th p) (runFuel kayo_counted_step __k) <;> rfl

theorem certain_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_counted_step __k (.call_certain th p) = tagOutcome kayo_countedOut.ret_certain (__kayo_fn_certain_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [certain_raw_succ, certain_succ]

theorem certain_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_countedOut)
    (__h : runFuel kayo_counted_step __k (.call_certain th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_certain __v ∧ __kayo_fn_certain_fuel __k th p = .ok __v := by
  rw [certain_dispatch] at __h
  cases __r : __kayo_fn_certain_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem certain_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_certain (ε := ε) th p) (runFuel kayo_counted_step __k) =
      match __kayo_fn_certain_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_certain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, certain_dispatch]
  cases __kayo_fn_certain_fuel __k th p <;> rfl

theorem certain_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_certain (ε := Empty) th p) (runFuel kayo_counted_step __k) = __kayo_fn_certain_fuel __k th p := by
  unfold KayoProg.run
  rw [certain_request_eval]
  cases __kayo_fn_certain_fuel __k th p <;> rfl


end KayoSpec
