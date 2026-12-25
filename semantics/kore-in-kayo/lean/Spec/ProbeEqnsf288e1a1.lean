module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem denies_zero (p : KorePattern) :
    __kayo_fn_denies_fuel 0 p = .timeout := rfl

theorem denies_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_denies_step (__k + 1) (.call_denies p) =
      tagOutcome kayo_deniesOut.ret_denies (KayoProg.run (__kayo_body_denies p) (runFuel kayo_denies_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_denies p) (runFuel kayo_denies_step __k) kayo_deniesOut.ret_denies

theorem denies_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_denies_fuel (__k + 1) p = KayoProg.run (__kayo_body_denies p) (runFuel kayo_denies_step __k) := by
  unfold __kayo_fn_denies_fuel
  rw [denies_raw_succ]
  cases KayoProg.run (__kayo_body_denies p) (runFuel kayo_denies_step __k) <;> rfl

theorem denies_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_denies_step __k (.call_denies p) = tagOutcome kayo_deniesOut.ret_denies (__kayo_fn_denies_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [denies_raw_succ, denies_succ]

theorem denies_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_deniesOut)
    (__h : runFuel kayo_denies_step __k (.call_denies p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_denies __v ∧ __kayo_fn_denies_fuel __k p = .ok __v := by
  rw [denies_dispatch] at __h
  cases __r : __kayo_fn_denies_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem denies_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_denies (ε := ε) p) (runFuel kayo_denies_step __k) =
      match __kayo_fn_denies_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_denies KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, denies_dispatch]
  cases __kayo_fn_denies_fuel __k p <;> rfl

theorem denies_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_denies (ε := Empty) p) (runFuel kayo_denies_step __k) = __kayo_fn_denies_fuel __k p := by
  unfold KayoProg.run
  rw [denies_request_eval]
  cases __kayo_fn_denies_fuel __k p <;> rfl


end KayoSpec
