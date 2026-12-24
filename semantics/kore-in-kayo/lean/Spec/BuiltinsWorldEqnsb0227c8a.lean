module
public import Spec.BuiltinsWorld

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_residual_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_residual_fuel 0 th p = .timeout := rfl

theorem holds_residual_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_residual_step (__k + 1) (.call_holds_residual th p) =
      tagOutcome kayo_holds_residualOut.ret_holds_residual (KayoProg.run (__kayo_body_holds_residual th p) (runFuel kayo_holds_residual_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_residual th p) (runFuel kayo_holds_residual_step __k) kayo_holds_residualOut.ret_holds_residual

theorem holds_residual_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_residual_fuel (__k + 1) th p = KayoProg.run (__kayo_body_holds_residual th p) (runFuel kayo_holds_residual_step __k) := by
  unfold __kayo_fn_holds_residual_fuel
  rw [holds_residual_raw_succ]
  cases KayoProg.run (__kayo_body_holds_residual th p) (runFuel kayo_holds_residual_step __k) <;> rfl

theorem holds_residual_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_residual_step __k (.call_holds_residual th p) = tagOutcome kayo_holds_residualOut.ret_holds_residual (__kayo_fn_holds_residual_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_residual_raw_succ, holds_residual_succ]

theorem holds_residual_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_holds_residualOut)
    (__h : runFuel kayo_holds_residual_step __k (.call_holds_residual th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_residual __v ∧ __kayo_fn_holds_residual_fuel __k th p = .ok __v := by
  rw [holds_residual_dispatch] at __h
  cases __r : __kayo_fn_holds_residual_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_residual_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_residual (ε := ε) th p) (runFuel kayo_holds_residual_step __k) =
      match __kayo_fn_holds_residual_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_residual KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_residual_dispatch]
  cases __kayo_fn_holds_residual_fuel __k th p <;> rfl

theorem holds_residual_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_residual (ε := Empty) th p) (runFuel kayo_holds_residual_step __k) = __kayo_fn_holds_residual_fuel __k th p := by
  unfold KayoProg.run
  rw [holds_residual_request_eval]
  cases __kayo_fn_holds_residual_fuel __k th p <;> rfl


theorem map_pairs_zero (th : Theory) (m : KorePattern) :
    __kayo_fn_map_pairs_fuel 0 th m = .timeout := rfl

theorem map_pairs_raw_succ (__k : Nat) (th : Theory) (m : KorePattern) :
    runFuel kayo_map_pairs_step (__k + 1) (.call_map_pairs th m) =
      tagOutcome kayo_map_pairsOut.ret_map_pairs (KayoProg.run (__kayo_body_map_pairs th m) (runFuel kayo_map_pairs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_map_pairs th m) (runFuel kayo_map_pairs_step __k) kayo_map_pairsOut.ret_map_pairs

theorem map_pairs_succ (__k : Nat) (th : Theory) (m : KorePattern) :
    __kayo_fn_map_pairs_fuel (__k + 1) th m = KayoProg.run (__kayo_body_map_pairs th m) (runFuel kayo_map_pairs_step __k) := by
  unfold __kayo_fn_map_pairs_fuel
  rw [map_pairs_raw_succ]
  cases KayoProg.run (__kayo_body_map_pairs th m) (runFuel kayo_map_pairs_step __k) <;> rfl

theorem map_pairs_dispatch (__k : Nat) (th : Theory) (m : KorePattern) :
    runFuel kayo_map_pairs_step __k (.call_map_pairs th m) = tagOutcome kayo_map_pairsOut.ret_map_pairs (__kayo_fn_map_pairs_fuel __k th m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [map_pairs_raw_succ, map_pairs_succ]

theorem map_pairs_return_tag (__k : Nat) (th : Theory) (m : KorePattern) (__out : kayo_map_pairsOut)
    (__h : runFuel kayo_map_pairs_step __k (.call_map_pairs th m) = .ok __out) :
    ∃ __v : (Option (List (KorePattern × KorePattern))), __out = .ret_map_pairs __v ∧ __kayo_fn_map_pairs_fuel __k th m = .ok __v := by
  rw [map_pairs_dispatch] at __h
  cases __r : __kayo_fn_map_pairs_fuel __k th m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem map_pairs_request_eval {ε : Type} (__k : Nat) (th : Theory) (m : KorePattern) :
    KayoProg.eval (__kayo_req_map_pairs (ε := ε) th m) (runFuel kayo_map_pairs_step __k) =
      match __kayo_fn_map_pairs_fuel __k th m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_map_pairs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, map_pairs_dispatch]
  cases __kayo_fn_map_pairs_fuel __k th m <;> rfl

theorem map_pairs_request_run (__k : Nat) (th : Theory) (m : KorePattern) :
    KayoProg.run (__kayo_req_map_pairs (ε := Empty) th m) (runFuel kayo_map_pairs_step __k) = __kayo_fn_map_pairs_fuel __k th m := by
  unfold KayoProg.run
  rw [map_pairs_request_eval]
  cases __kayo_fn_map_pairs_fuel __k th m <;> rfl


theorem pairs_meet_zero (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_pairs_meet_fuel 0 th ps qs = .timeout := rfl

theorem pairs_meet_raw_succ (__k : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_pairs_meet_step (__k + 1) (.call_pairs_meet th ps qs) =
      tagOutcome kayo_pairs_meetOut.ret_pairs_meet (KayoProg.run (__kayo_body_pairs_meet th ps qs) (runFuel kayo_pairs_meet_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pairs_meet th ps qs) (runFuel kayo_pairs_meet_step __k) kayo_pairs_meetOut.ret_pairs_meet

theorem pairs_meet_succ (__k : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_pairs_meet_fuel (__k + 1) th ps qs = KayoProg.run (__kayo_body_pairs_meet th ps qs) (runFuel kayo_pairs_meet_step __k) := by
  unfold __kayo_fn_pairs_meet_fuel
  rw [pairs_meet_raw_succ]
  cases KayoProg.run (__kayo_body_pairs_meet th ps qs) (runFuel kayo_pairs_meet_step __k) <;> rfl

theorem pairs_meet_dispatch (__k : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_pairs_meet_step __k (.call_pairs_meet th ps qs) = tagOutcome kayo_pairs_meetOut.ret_pairs_meet (__kayo_fn_pairs_meet_fuel __k th ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pairs_meet_raw_succ, pairs_meet_succ]

theorem pairs_meet_return_tag (__k : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_pairs_meetOut)
    (__h : runFuel kayo_pairs_meet_step __k (.call_pairs_meet th ps qs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_pairs_meet __v ∧ __kayo_fn_pairs_meet_fuel __k th ps qs = .ok __v := by
  rw [pairs_meet_dispatch] at __h
  cases __r : __kayo_fn_pairs_meet_fuel __k th ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pairs_meet_request_eval {ε : Type} (__k : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_pairs_meet (ε := ε) th ps qs) (runFuel kayo_pairs_meet_step __k) =
      match __kayo_fn_pairs_meet_fuel __k th ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pairs_meet KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pairs_meet_dispatch]
  cases __kayo_fn_pairs_meet_fuel __k th ps qs <;> rfl

theorem pairs_meet_request_run (__k : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_pairs_meet (ε := Empty) th ps qs) (runFuel kayo_pairs_meet_step __k) = __kayo_fn_pairs_meet_fuel __k th ps qs := by
  unfold KayoProg.run
  rw [pairs_meet_request_eval]
  cases __kayo_fn_pairs_meet_fuel __k th ps qs <;> rfl


theorem meets_standing_zero (th : Theory) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_meets_standing_fuel 0 th p t = .timeout := rfl

theorem meets_standing_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_pairs_meet_step (__k + 1) (.call_meets_standing th p t) =
      tagOutcome kayo_pairs_meetOut.ret_meets_standing (KayoProg.run (__kayo_body_meets_standing th p t) (runFuel kayo_pairs_meet_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_meets_standing th p t) (runFuel kayo_pairs_meet_step __k) kayo_pairs_meetOut.ret_meets_standing

theorem meets_standing_succ (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_meets_standing_fuel (__k + 1) th p t = KayoProg.run (__kayo_body_meets_standing th p t) (runFuel kayo_pairs_meet_step __k) := by
  unfold __kayo_fn_meets_standing_fuel
  rw [meets_standing_raw_succ]
  cases KayoProg.run (__kayo_body_meets_standing th p t) (runFuel kayo_pairs_meet_step __k) <;> rfl

theorem meets_standing_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_pairs_meet_step __k (.call_meets_standing th p t) = tagOutcome kayo_pairs_meetOut.ret_meets_standing (__kayo_fn_meets_standing_fuel __k th p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [meets_standing_raw_succ, meets_standing_succ]

theorem meets_standing_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) (__out : kayo_pairs_meetOut)
    (__h : runFuel kayo_pairs_meet_step __k (.call_meets_standing th p t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_meets_standing __v ∧ __kayo_fn_meets_standing_fuel __k th p t = .ok __v := by
  rw [meets_standing_dispatch] at __h
  cases __r : __kayo_fn_meets_standing_fuel __k th p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem meets_standing_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_meets_standing (ε := ε) th p t) (runFuel kayo_pairs_meet_step __k) =
      match __kayo_fn_meets_standing_fuel __k th p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_meets_standing KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, meets_standing_dispatch]
  cases __kayo_fn_meets_standing_fuel __k th p t <;> rfl

theorem meets_standing_request_run (__k : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_meets_standing (ε := Empty) th p t) (runFuel kayo_pairs_meet_step __k) = __kayo_fn_meets_standing_fuel __k th p t := by
  unfold KayoProg.run
  rw [meets_standing_request_eval]
  cases __kayo_fn_meets_standing_fuel __k th p t <;> rfl


theorem settled_value_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_settled_value_fuel 0 th p = .timeout := rfl

theorem settled_value_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_settled_value_step (__k + 1) (.call_settled_value th p) =
      tagOutcome kayo_settled_valueOut.ret_settled_value (KayoProg.run (__kayo_body_settled_value th p) (runFuel kayo_settled_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settled_value th p) (runFuel kayo_settled_value_step __k) kayo_settled_valueOut.ret_settled_value

theorem settled_value_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_settled_value_fuel (__k + 1) th p = KayoProg.run (__kayo_body_settled_value th p) (runFuel kayo_settled_value_step __k) := by
  unfold __kayo_fn_settled_value_fuel
  rw [settled_value_raw_succ]
  cases KayoProg.run (__kayo_body_settled_value th p) (runFuel kayo_settled_value_step __k) <;> rfl

theorem settled_value_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_settled_value_step __k (.call_settled_value th p) = tagOutcome kayo_settled_valueOut.ret_settled_value (__kayo_fn_settled_value_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settled_value_raw_succ, settled_value_succ]

theorem settled_value_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_settled_valueOut)
    (__h : runFuel kayo_settled_value_step __k (.call_settled_value th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_settled_value __v ∧ __kayo_fn_settled_value_fuel __k th p = .ok __v := by
  rw [settled_value_dispatch] at __h
  cases __r : __kayo_fn_settled_value_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settled_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_settled_value (ε := ε) th p) (runFuel kayo_settled_value_step __k) =
      match __kayo_fn_settled_value_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settled_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settled_value_dispatch]
  cases __kayo_fn_settled_value_fuel __k th p <;> rfl

theorem settled_value_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_settled_value (ε := Empty) th p) (runFuel kayo_settled_value_step __k) = __kayo_fn_settled_value_fuel __k th p := by
  unfold KayoProg.run
  rw [settled_value_request_eval]
  cases __kayo_fn_settled_value_fuel __k th p <;> rfl


end KayoSpec
