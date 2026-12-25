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


theorem calls_any_zero (fs : (List String)) (p : KorePattern) :
    __kayo_fn_calls_any_fuel 0 fs p = .timeout := rfl

theorem calls_any_raw_succ (__k : Nat) (fs : (List String)) (p : KorePattern) :
    runFuel kayo_calls_any_step (__k + 1) (.call_calls_any fs p) =
      tagOutcome kayo_calls_anyOut.ret_calls_any (KayoProg.run (__kayo_body_calls_any fs p) (runFuel kayo_calls_any_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_any fs p) (runFuel kayo_calls_any_step __k) kayo_calls_anyOut.ret_calls_any

theorem calls_any_succ (__k : Nat) (fs : (List String)) (p : KorePattern) :
    __kayo_fn_calls_any_fuel (__k + 1) fs p = KayoProg.run (__kayo_body_calls_any fs p) (runFuel kayo_calls_any_step __k) := by
  unfold __kayo_fn_calls_any_fuel
  rw [calls_any_raw_succ]
  cases KayoProg.run (__kayo_body_calls_any fs p) (runFuel kayo_calls_any_step __k) <;> rfl

theorem calls_any_dispatch (__k : Nat) (fs : (List String)) (p : KorePattern) :
    runFuel kayo_calls_any_step __k (.call_calls_any fs p) = tagOutcome kayo_calls_anyOut.ret_calls_any (__kayo_fn_calls_any_fuel __k fs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_any_raw_succ, calls_any_succ]

theorem calls_any_return_tag (__k : Nat) (fs : (List String)) (p : KorePattern) (__out : kayo_calls_anyOut)
    (__h : runFuel kayo_calls_any_step __k (.call_calls_any fs p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_any __v ∧ __kayo_fn_calls_any_fuel __k fs p = .ok __v := by
  rw [calls_any_dispatch] at __h
  cases __r : __kayo_fn_calls_any_fuel __k fs p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_any_request_eval {ε : Type} (__k : Nat) (fs : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls_any (ε := ε) fs p) (runFuel kayo_calls_any_step __k) =
      match __kayo_fn_calls_any_fuel __k fs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_any KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_any_dispatch]
  cases __kayo_fn_calls_any_fuel __k fs p <;> rfl

theorem calls_any_request_run (__k : Nat) (fs : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls_any (ε := Empty) fs p) (runFuel kayo_calls_any_step __k) = __kayo_fn_calls_any_fuel __k fs p := by
  unfold KayoProg.run
  rw [calls_any_request_eval]
  cases __kayo_fn_calls_any_fuel __k fs p <;> rfl


end KayoSpec
