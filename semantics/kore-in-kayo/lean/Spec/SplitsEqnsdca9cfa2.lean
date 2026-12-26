module
public import Spec.Splits

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem equation_premise_zero (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    __kayo_fn_equation_premise_fuel 0 th seen app e = .timeout := rfl

theorem equation_premise_raw_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    runFuel kayo_equation_premise_step (__k + 1) (.call_equation_premise th seen app e) =
      tagOutcome kayo_equation_premiseOut.ret_equation_premise (KayoProg.run (__kayo_body_equation_premise th seen app e) (runFuel kayo_equation_premise_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_equation_premise th seen app e) (runFuel kayo_equation_premise_step __k) kayo_equation_premiseOut.ret_equation_premise

theorem equation_premise_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    __kayo_fn_equation_premise_fuel (__k + 1) th seen app e = KayoProg.run (__kayo_body_equation_premise th seen app e) (runFuel kayo_equation_premise_step __k) := by
  unfold __kayo_fn_equation_premise_fuel
  rw [equation_premise_raw_succ]
  cases KayoProg.run (__kayo_body_equation_premise th seen app e) (runFuel kayo_equation_premise_step __k) <;> rfl

theorem equation_premise_dispatch (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    runFuel kayo_equation_premise_step __k (.call_equation_premise th seen app e) = tagOutcome kayo_equation_premiseOut.ret_equation_premise (__kayo_fn_equation_premise_fuel __k th seen app e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [equation_premise_raw_succ, equation_premise_succ]

theorem equation_premise_return_tag (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) (__out : kayo_equation_premiseOut)
    (__h : runFuel kayo_equation_premise_step __k (.call_equation_premise th seen app e) = .ok __out) :
    ∃ __v : (Option (Int × KorePattern)), __out = .ret_equation_premise __v ∧ __kayo_fn_equation_premise_fuel __k th seen app e = .ok __v := by
  rw [equation_premise_dispatch] at __h
  cases __r : __kayo_fn_equation_premise_fuel __k th seen app e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem equation_premise_request_eval {ε : Type} (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    KayoProg.eval (__kayo_req_equation_premise (ε := ε) th seen app e) (runFuel kayo_equation_premise_step __k) =
      match __kayo_fn_equation_premise_fuel __k th seen app e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_equation_premise KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, equation_premise_dispatch]
  cases __kayo_fn_equation_premise_fuel __k th seen app e <;> rfl

theorem equation_premise_request_run (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    KayoProg.run (__kayo_req_equation_premise (ε := Empty) th seen app e) (runFuel kayo_equation_premise_step __k) = __kayo_fn_equation_premise_fuel __k th seen app e := by
  unfold KayoProg.run
  rw [equation_premise_request_eval]
  cases __kayo_fn_equation_premise_fuel __k th seen app e <;> rfl


theorem first_stuck_zero (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) :
    __kayo_fn_first_stuck_fuel 0 th seen ps = .timeout := rfl

theorem first_stuck_raw_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) :
    runFuel kayo_equation_premise_step (__k + 1) (.call_first_stuck th seen ps) =
      tagOutcome kayo_equation_premiseOut.ret_first_stuck (KayoProg.run (__kayo_body_first_stuck th seen ps) (runFuel kayo_equation_premise_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_first_stuck th seen ps) (runFuel kayo_equation_premise_step __k) kayo_equation_premiseOut.ret_first_stuck

theorem first_stuck_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) :
    __kayo_fn_first_stuck_fuel (__k + 1) th seen ps = KayoProg.run (__kayo_body_first_stuck th seen ps) (runFuel kayo_equation_premise_step __k) := by
  unfold __kayo_fn_first_stuck_fuel
  rw [first_stuck_raw_succ]
  cases KayoProg.run (__kayo_body_first_stuck th seen ps) (runFuel kayo_equation_premise_step __k) <;> rfl

theorem first_stuck_dispatch (__k : Nat) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) :
    runFuel kayo_equation_premise_step __k (.call_first_stuck th seen ps) = tagOutcome kayo_equation_premiseOut.ret_first_stuck (__kayo_fn_first_stuck_fuel __k th seen ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [first_stuck_raw_succ, first_stuck_succ]

theorem first_stuck_return_tag (__k : Nat) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) (__out : kayo_equation_premiseOut)
    (__h : runFuel kayo_equation_premise_step __k (.call_first_stuck th seen ps) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_first_stuck __v ∧ __kayo_fn_first_stuck_fuel __k th seen ps = .ok __v := by
  rw [first_stuck_dispatch] at __h
  cases __r : __kayo_fn_first_stuck_fuel __k th seen ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem first_stuck_request_eval {ε : Type} (__k : Nat) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_first_stuck (ε := ε) th seen ps) (runFuel kayo_equation_premise_step __k) =
      match __kayo_fn_first_stuck_fuel __k th seen ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_first_stuck KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, first_stuck_dispatch]
  cases __kayo_fn_first_stuck_fuel __k th seen ps <;> rfl

theorem first_stuck_request_run (__k : Nat) (th : Theory) (seen : (List KorePattern)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_first_stuck (ε := Empty) th seen ps) (runFuel kayo_equation_premise_step __k) = __kayo_fn_first_stuck_fuel __k th seen ps := by
  unfold KayoProg.run
  rw [first_stuck_request_eval]
  cases __kayo_fn_first_stuck_fuel __k th seen ps <;> rfl


theorem stuck_below_zero (th : Theory) (seen : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_stuck_below_fuel 0 th seen p = .timeout := rfl

theorem stuck_below_raw_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_equation_premise_step (__k + 1) (.call_stuck_below th seen p) =
      tagOutcome kayo_equation_premiseOut.ret_stuck_below (KayoProg.run (__kayo_body_stuck_below th seen p) (runFuel kayo_equation_premise_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stuck_below th seen p) (runFuel kayo_equation_premise_step __k) kayo_equation_premiseOut.ret_stuck_below

theorem stuck_below_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_stuck_below_fuel (__k + 1) th seen p = KayoProg.run (__kayo_body_stuck_below th seen p) (runFuel kayo_equation_premise_step __k) := by
  unfold __kayo_fn_stuck_below_fuel
  rw [stuck_below_raw_succ]
  cases KayoProg.run (__kayo_body_stuck_below th seen p) (runFuel kayo_equation_premise_step __k) <;> rfl

theorem stuck_below_dispatch (__k : Nat) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_equation_premise_step __k (.call_stuck_below th seen p) = tagOutcome kayo_equation_premiseOut.ret_stuck_below (__kayo_fn_stuck_below_fuel __k th seen p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stuck_below_raw_succ, stuck_below_succ]

theorem stuck_below_return_tag (__k : Nat) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) (__out : kayo_equation_premiseOut)
    (__h : runFuel kayo_equation_premise_step __k (.call_stuck_below th seen p) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_stuck_below __v ∧ __kayo_fn_stuck_below_fuel __k th seen p = .ok __v := by
  rw [stuck_below_dispatch] at __h
  cases __r : __kayo_fn_stuck_below_fuel __k th seen p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stuck_below_request_eval {ε : Type} (__k : Nat) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stuck_below (ε := ε) th seen p) (runFuel kayo_equation_premise_step __k) =
      match __kayo_fn_stuck_below_fuel __k th seen p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stuck_below KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stuck_below_dispatch]
  cases __kayo_fn_stuck_below_fuel __k th seen p <;> rfl

theorem stuck_below_request_run (__k : Nat) (th : Theory) (seen : (List KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_stuck_below (ε := Empty) th seen p) (runFuel kayo_equation_premise_step __k) = __kayo_fn_stuck_below_fuel __k th seen p := by
  unfold KayoProg.run
  rw [stuck_below_request_eval]
  cases __kayo_fn_stuck_below_fuel __k th seen p <;> rfl


theorem written_premise_zero (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    __kayo_fn_written_premise_fuel 0 th seen app e = .timeout := rfl

theorem written_premise_raw_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    runFuel kayo_equation_premise_step (__k + 1) (.call_written_premise th seen app e) =
      tagOutcome kayo_equation_premiseOut.ret_written_premise (KayoProg.run (__kayo_body_written_premise th seen app e) (runFuel kayo_equation_premise_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_written_premise th seen app e) (runFuel kayo_equation_premise_step __k) kayo_equation_premiseOut.ret_written_premise

theorem written_premise_succ (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    __kayo_fn_written_premise_fuel (__k + 1) th seen app e = KayoProg.run (__kayo_body_written_premise th seen app e) (runFuel kayo_equation_premise_step __k) := by
  unfold __kayo_fn_written_premise_fuel
  rw [written_premise_raw_succ]
  cases KayoProg.run (__kayo_body_written_premise th seen app e) (runFuel kayo_equation_premise_step __k) <;> rfl

theorem written_premise_dispatch (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    runFuel kayo_equation_premise_step __k (.call_written_premise th seen app e) = tagOutcome kayo_equation_premiseOut.ret_written_premise (__kayo_fn_written_premise_fuel __k th seen app e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [written_premise_raw_succ, written_premise_succ]

theorem written_premise_return_tag (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) (__out : kayo_equation_premiseOut)
    (__h : runFuel kayo_equation_premise_step __k (.call_written_premise th seen app e) = .ok __out) :
    ∃ __v : (Option (Int × KorePattern)), __out = .ret_written_premise __v ∧ __kayo_fn_written_premise_fuel __k th seen app e = .ok __v := by
  rw [written_premise_dispatch] at __h
  cases __r : __kayo_fn_written_premise_fuel __k th seen app e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem written_premise_request_eval {ε : Type} (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    KayoProg.eval (__kayo_req_written_premise (ε := ε) th seen app e) (runFuel kayo_equation_premise_step __k) =
      match __kayo_fn_written_premise_fuel __k th seen app e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_written_premise KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, written_premise_dispatch]
  cases __kayo_fn_written_premise_fuel __k th seen app e <;> rfl

theorem written_premise_request_run (__k : Nat) (th : Theory) (seen : (List KorePattern)) (app : KorePattern) (e : Eqn) :
    KayoProg.run (__kayo_req_written_premise (ε := Empty) th seen app e) (runFuel kayo_equation_premise_step __k) = __kayo_fn_written_premise_fuel __k th seen app e := by
  unfold KayoProg.run
  rw [written_premise_request_eval]
  cases __kayo_fn_written_premise_fuel __k th seen app e <;> rfl


end KayoSpec
