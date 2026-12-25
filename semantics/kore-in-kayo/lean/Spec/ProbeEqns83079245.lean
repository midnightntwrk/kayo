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


end KayoSpec
