module
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem operands_zero (th : Theory) (ps : (List KorePattern)) :
    __kayo_fn_operands_fuel 0 th ps = .timeout := rfl

theorem operands_raw_succ (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    runFuel kayo_operands_step (__k + 1) (.call_operands th ps) =
      tagOutcome kayo_operandsOut.ret_operands (KayoProg.run (__kayo_body_operands th ps) (runFuel kayo_operands_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_operands th ps) (runFuel kayo_operands_step __k) kayo_operandsOut.ret_operands

theorem operands_succ (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    __kayo_fn_operands_fuel (__k + 1) th ps = KayoProg.run (__kayo_body_operands th ps) (runFuel kayo_operands_step __k) := by
  unfold __kayo_fn_operands_fuel
  rw [operands_raw_succ]
  cases KayoProg.run (__kayo_body_operands th ps) (runFuel kayo_operands_step __k) <;> rfl

theorem operands_dispatch (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    runFuel kayo_operands_step __k (.call_operands th ps) = tagOutcome kayo_operandsOut.ret_operands (__kayo_fn_operands_fuel __k th ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [operands_raw_succ, operands_succ]

theorem operands_return_tag (__k : Nat) (th : Theory) (ps : (List KorePattern)) (__out : kayo_operandsOut)
    (__h : runFuel kayo_operands_step __k (.call_operands th ps) = .ok __out) :
    ∃ __v : (Option (List (List FD))), __out = .ret_operands __v ∧ __kayo_fn_operands_fuel __k th ps = .ok __v := by
  rw [operands_dispatch] at __h
  cases __r : __kayo_fn_operands_fuel __k th ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem operands_request_eval {ε : Type} (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_operands (ε := ε) th ps) (runFuel kayo_operands_step __k) =
      match __kayo_fn_operands_fuel __k th ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_operands KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, operands_dispatch]
  cases __kayo_fn_operands_fuel __k th ps <;> rfl

theorem operands_request_run (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_operands (ε := Empty) th ps) (runFuel kayo_operands_step __k) = __kayo_fn_operands_fuel __k th ps := by
  unfold KayoProg.run
  rw [operands_request_eval]
  cases __kayo_fn_operands_fuel __k th ps <;> rfl


end KayoSpec
