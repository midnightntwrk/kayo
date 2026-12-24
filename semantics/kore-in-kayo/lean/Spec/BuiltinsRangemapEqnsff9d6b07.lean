module
public import Spec.BuiltinsRangemap

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem climb_zero (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (hi : Int) :
    __kayo_fn_climb_fuel 0 b xs v n hi = .timeout := rfl

theorem climb_raw_succ (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (hi : Int) :
    runFuel kayo_climb_step (__k + 1) (.call_climb b xs v n hi) =
      tagOutcome kayo_climbOut.ret_climb (KayoProg.run (__kayo_body_climb b xs v n hi) (runFuel kayo_climb_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_climb b xs v n hi) (runFuel kayo_climb_step __k) kayo_climbOut.ret_climb

theorem climb_succ (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (hi : Int) :
    __kayo_fn_climb_fuel (__k + 1) b xs v n hi = KayoProg.run (__kayo_body_climb b xs v n hi) (runFuel kayo_climb_step __k) := by
  unfold __kayo_fn_climb_fuel
  rw [climb_raw_succ]
  cases KayoProg.run (__kayo_body_climb b xs v n hi) (runFuel kayo_climb_step __k) <;> rfl

theorem climb_dispatch (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (hi : Int) :
    runFuel kayo_climb_step __k (.call_climb b xs v n hi) = tagOutcome kayo_climbOut.ret_climb (__kayo_fn_climb_fuel __k b xs v n hi) := by
  cases __k with
  | zero => rfl
  | succ k => rw [climb_raw_succ, climb_succ]

theorem climb_return_tag (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (hi : Int) (__out : kayo_climbOut)
    (__h : runFuel kayo_climb_step __k (.call_climb b xs v n hi) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_climb __v ∧ __kayo_fn_climb_fuel __k b xs v n hi = .ok __v := by
  rw [climb_dispatch] at __h
  cases __r : __kayo_fn_climb_fuel __k b xs v n hi <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem climb_request_eval {ε : Type} (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (hi : Int) :
    KayoProg.eval (__kayo_req_climb (ε := ε) b xs v n hi) (runFuel kayo_climb_step __k) =
      match __kayo_fn_climb_fuel __k b xs v n hi with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_climb KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, climb_dispatch]
  cases __kayo_fn_climb_fuel __k b xs v n hi <;> rfl

theorem climb_request_run (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (hi : Int) :
    KayoProg.run (__kayo_req_climb (ε := Empty) b xs v n hi) (runFuel kayo_climb_step __k) = __kayo_fn_climb_fuel __k b xs v n hi := by
  unfold KayoProg.run
  rw [climb_request_eval]
  cases __kayo_fn_climb_fuel __k b xs v n hi <;> rfl


end KayoSpec
