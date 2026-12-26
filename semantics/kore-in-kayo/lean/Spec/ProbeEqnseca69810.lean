module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem read_params_zero (a : Ask) (ps : (List KoreParam)) :
    __kayo_fn_read_params_fuel 0 a ps = .timeout := rfl

theorem read_params_raw_succ (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    runFuel kayo_read_params_step (__k + 1) (.call_read_params a ps) =
      tagOutcome kayo_read_paramsOut.ret_read_params (KayoProg.run (__kayo_body_read_params a ps) (runFuel kayo_read_params_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_read_params a ps) (runFuel kayo_read_params_step __k) kayo_read_paramsOut.ret_read_params

theorem read_params_succ (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    __kayo_fn_read_params_fuel (__k + 1) a ps = KayoProg.run (__kayo_body_read_params a ps) (runFuel kayo_read_params_step __k) := by
  unfold __kayo_fn_read_params_fuel
  rw [read_params_raw_succ]
  cases KayoProg.run (__kayo_body_read_params a ps) (runFuel kayo_read_params_step __k) <;> rfl

theorem read_params_dispatch (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    runFuel kayo_read_params_step __k (.call_read_params a ps) = tagOutcome kayo_read_paramsOut.ret_read_params (__kayo_fn_read_params_fuel __k a ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [read_params_raw_succ, read_params_succ]

theorem read_params_return_tag (__k : Nat) (a : Ask) (ps : (List KoreParam)) (__out : kayo_read_paramsOut)
    (__h : runFuel kayo_read_params_step __k (.call_read_params a ps) = .ok __out) :
    ∃ __v : (List KoreParam), __out = .ret_read_params __v ∧ __kayo_fn_read_params_fuel __k a ps = .ok __v := by
  rw [read_params_dispatch] at __h
  cases __r : __kayo_fn_read_params_fuel __k a ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem read_params_request_eval {ε : Type} (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    KayoProg.eval (__kayo_req_read_params (ε := ε) a ps) (runFuel kayo_read_params_step __k) =
      match __kayo_fn_read_params_fuel __k a ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_read_params KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, read_params_dispatch]
  cases __kayo_fn_read_params_fuel __k a ps <;> rfl

theorem read_params_request_run (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    KayoProg.run (__kayo_req_read_params (ε := Empty) a ps) (runFuel kayo_read_params_step __k) = __kayo_fn_read_params_fuel __k a ps := by
  unfold KayoProg.run
  rw [read_params_request_eval]
  cases __kayo_fn_read_params_fuel __k a ps <;> rfl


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
