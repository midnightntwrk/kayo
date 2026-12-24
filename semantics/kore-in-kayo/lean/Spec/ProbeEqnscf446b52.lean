module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem core_of_zero (p : KorePattern) :
    __kayo_fn_core_of_fuel 0 p = .timeout := rfl

theorem core_of_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_core_of_step (__k + 1) (.call_core_of p) =
      tagOutcome kayo_core_ofOut.ret_core_of (KayoProg.run (__kayo_body_core_of p) (runFuel kayo_core_of_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_core_of p) (runFuel kayo_core_of_step __k) kayo_core_ofOut.ret_core_of

theorem core_of_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_core_of_fuel (__k + 1) p = KayoProg.run (__kayo_body_core_of p) (runFuel kayo_core_of_step __k) := by
  unfold __kayo_fn_core_of_fuel
  rw [core_of_raw_succ]
  cases KayoProg.run (__kayo_body_core_of p) (runFuel kayo_core_of_step __k) <;> rfl

theorem core_of_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_core_of_step __k (.call_core_of p) = tagOutcome kayo_core_ofOut.ret_core_of (__kayo_fn_core_of_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [core_of_raw_succ, core_of_succ]

theorem core_of_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_core_ofOut)
    (__h : runFuel kayo_core_of_step __k (.call_core_of p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_core_of __v ∧ __kayo_fn_core_of_fuel __k p = .ok __v := by
  rw [core_of_dispatch] at __h
  cases __r : __kayo_fn_core_of_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem core_of_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_core_of (ε := ε) p) (runFuel kayo_core_of_step __k) =
      match __kayo_fn_core_of_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_core_of KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, core_of_dispatch]
  cases __kayo_fn_core_of_fuel __k p <;> rfl

theorem core_of_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_core_of (ε := Empty) p) (runFuel kayo_core_of_step __k) = __kayo_fn_core_of_fuel __k p := by
  unfold KayoProg.run
  rw [core_of_request_eval]
  cases __kayo_fn_core_of_fuel __k p <;> rfl


theorem read_inside_zero (a : Ask) (p : KorePattern) :
    __kayo_fn_read_inside_fuel 0 a p = .timeout := rfl

theorem read_inside_raw_succ (__k : Nat) (a : Ask) (p : KorePattern) :
    runFuel kayo_read_inside_step (__k + 1) (.call_read_inside a p) =
      tagOutcome kayo_read_insideOut.ret_read_inside (KayoProg.run (__kayo_body_read_inside a p) (runFuel kayo_read_inside_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_read_inside a p) (runFuel kayo_read_inside_step __k) kayo_read_insideOut.ret_read_inside

theorem read_inside_succ (__k : Nat) (a : Ask) (p : KorePattern) :
    __kayo_fn_read_inside_fuel (__k + 1) a p = KayoProg.run (__kayo_body_read_inside a p) (runFuel kayo_read_inside_step __k) := by
  unfold __kayo_fn_read_inside_fuel
  rw [read_inside_raw_succ]
  cases KayoProg.run (__kayo_body_read_inside a p) (runFuel kayo_read_inside_step __k) <;> rfl

theorem read_inside_dispatch (__k : Nat) (a : Ask) (p : KorePattern) :
    runFuel kayo_read_inside_step __k (.call_read_inside a p) = tagOutcome kayo_read_insideOut.ret_read_inside (__kayo_fn_read_inside_fuel __k a p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [read_inside_raw_succ, read_inside_succ]

theorem read_inside_return_tag (__k : Nat) (a : Ask) (p : KorePattern) (__out : kayo_read_insideOut)
    (__h : runFuel kayo_read_inside_step __k (.call_read_inside a p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_read_inside __v ∧ __kayo_fn_read_inside_fuel __k a p = .ok __v := by
  rw [read_inside_dispatch] at __h
  cases __r : __kayo_fn_read_inside_fuel __k a p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem read_inside_request_eval {ε : Type} (__k : Nat) (a : Ask) (p : KorePattern) :
    KayoProg.eval (__kayo_req_read_inside (ε := ε) a p) (runFuel kayo_read_inside_step __k) =
      match __kayo_fn_read_inside_fuel __k a p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_read_inside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, read_inside_dispatch]
  cases __kayo_fn_read_inside_fuel __k a p <;> rfl

theorem read_inside_request_run (__k : Nat) (a : Ask) (p : KorePattern) :
    KayoProg.run (__kayo_req_read_inside (ε := Empty) a p) (runFuel kayo_read_inside_step __k) = __kayo_fn_read_inside_fuel __k a p := by
  unfold KayoProg.run
  rw [read_inside_request_eval]
  cases __kayo_fn_read_inside_fuel __k a p <;> rfl


theorem met_zero (a : Ask) (held : (List String)) (e : KoreEnd) :
    __kayo_fn_met_fuel 0 a held e = .timeout := rfl

theorem met_raw_succ (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    runFuel kayo_met_step (__k + 1) (.call_met a held e) =
      tagOutcome kayo_metOut.ret_met (KayoProg.run (__kayo_body_met a held e) (runFuel kayo_met_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_met a held e) (runFuel kayo_met_step __k) kayo_metOut.ret_met

theorem met_succ (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    __kayo_fn_met_fuel (__k + 1) a held e = KayoProg.run (__kayo_body_met a held e) (runFuel kayo_met_step __k) := by
  unfold __kayo_fn_met_fuel
  rw [met_raw_succ]
  cases KayoProg.run (__kayo_body_met a held e) (runFuel kayo_met_step __k) <;> rfl

theorem met_dispatch (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    runFuel kayo_met_step __k (.call_met a held e) = tagOutcome kayo_metOut.ret_met (__kayo_fn_met_fuel __k a held e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [met_raw_succ, met_succ]

theorem met_return_tag (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) (__out : kayo_metOut)
    (__h : runFuel kayo_met_step __k (.call_met a held e) = .ok __out) :
    ∃ __v : ((List String) × KoreEnd), __out = .ret_met __v ∧ __kayo_fn_met_fuel __k a held e = .ok __v := by
  rw [met_dispatch] at __h
  cases __r : __kayo_fn_met_fuel __k a held e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem met_request_eval {ε : Type} (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    KayoProg.eval (__kayo_req_met (ε := ε) a held e) (runFuel kayo_met_step __k) =
      match __kayo_fn_met_fuel __k a held e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_met KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, met_dispatch]
  cases __kayo_fn_met_fuel __k a held e <;> rfl

theorem met_request_run (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    KayoProg.run (__kayo_req_met (ε := Empty) a held e) (runFuel kayo_met_step __k) = __kayo_fn_met_fuel __k a held e := by
  unfold KayoProg.run
  rw [met_request_eval]
  cases __kayo_fn_met_fuel __k a held e <;> rfl


theorem is_condition_zero (p : KorePattern) :
    __kayo_fn_is_condition_fuel 0 p = .timeout := rfl

theorem is_condition_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_is_condition_step (__k + 1) (.call_is_condition p) =
      tagOutcome kayo_is_conditionOut.ret_is_condition (KayoProg.run (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k) kayo_is_conditionOut.ret_is_condition

theorem is_condition_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_is_condition_fuel (__k + 1) p = KayoProg.run (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k) := by
  unfold __kayo_fn_is_condition_fuel
  rw [is_condition_raw_succ]
  cases KayoProg.run (__kayo_body_is_condition p) (runFuel kayo_is_condition_step __k) <;> rfl

theorem is_condition_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_is_condition_step __k (.call_is_condition p) = tagOutcome kayo_is_conditionOut.ret_is_condition (__kayo_fn_is_condition_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [is_condition_raw_succ, is_condition_succ]

theorem is_condition_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_is_conditionOut)
    (__h : runFuel kayo_is_condition_step __k (.call_is_condition p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_is_condition __v ∧ __kayo_fn_is_condition_fuel __k p = .ok __v := by
  rw [is_condition_dispatch] at __h
  cases __r : __kayo_fn_is_condition_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem is_condition_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_is_condition (ε := ε) p) (runFuel kayo_is_condition_step __k) =
      match __kayo_fn_is_condition_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_is_condition KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, is_condition_dispatch]
  cases __kayo_fn_is_condition_fuel __k p <;> rfl

theorem is_condition_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_is_condition (ε := Empty) p) (runFuel kayo_is_condition_step __k) = __kayo_fn_is_condition_fuel __k p := by
  unfold KayoProg.run
  rw [is_condition_request_eval]
  cases __kayo_fn_is_condition_fuel __k p <;> rfl


theorem occurrences_zero (p : KorePattern) (f : String) :
    __kayo_fn_occurrences_fuel 0 p f = .timeout := rfl

theorem occurrences_raw_succ (__k : Nat) (p : KorePattern) (f : String) :
    runFuel kayo_occurrences_step (__k + 1) (.call_occurrences p f) =
      tagOutcome kayo_occurrencesOut.ret_occurrences (KayoProg.run (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k) kayo_occurrencesOut.ret_occurrences

theorem occurrences_succ (__k : Nat) (p : KorePattern) (f : String) :
    __kayo_fn_occurrences_fuel (__k + 1) p f = KayoProg.run (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k) := by
  unfold __kayo_fn_occurrences_fuel
  rw [occurrences_raw_succ]
  cases KayoProg.run (__kayo_body_occurrences p f) (runFuel kayo_occurrences_step __k) <;> rfl

theorem occurrences_dispatch (__k : Nat) (p : KorePattern) (f : String) :
    runFuel kayo_occurrences_step __k (.call_occurrences p f) = tagOutcome kayo_occurrencesOut.ret_occurrences (__kayo_fn_occurrences_fuel __k p f) := by
  cases __k with
  | zero => rfl
  | succ k => rw [occurrences_raw_succ, occurrences_succ]

theorem occurrences_return_tag (__k : Nat) (p : KorePattern) (f : String) (__out : kayo_occurrencesOut)
    (__h : runFuel kayo_occurrences_step __k (.call_occurrences p f) = .ok __out) :
    ∃ __v : Int, __out = .ret_occurrences __v ∧ __kayo_fn_occurrences_fuel __k p f = .ok __v := by
  rw [occurrences_dispatch] at __h
  cases __r : __kayo_fn_occurrences_fuel __k p f <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem occurrences_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (f : String) :
    KayoProg.eval (__kayo_req_occurrences (ε := ε) p f) (runFuel kayo_occurrences_step __k) =
      match __kayo_fn_occurrences_fuel __k p f with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_occurrences KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, occurrences_dispatch]
  cases __kayo_fn_occurrences_fuel __k p f <;> rfl

theorem occurrences_request_run (__k : Nat) (p : KorePattern) (f : String) :
    KayoProg.run (__kayo_req_occurrences (ε := Empty) p f) (runFuel kayo_occurrences_step __k) = __kayo_fn_occurrences_fuel __k p f := by
  unfold KayoProg.run
  rw [occurrences_request_eval]
  cases __kayo_fn_occurrences_fuel __k p f <;> rfl


end KayoSpec
