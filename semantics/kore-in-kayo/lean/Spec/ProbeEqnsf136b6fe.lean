module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem doubts_literal_zero (p : KorePattern) :
    __kayo_fn_doubts_literal_fuel 0 p = .timeout := rfl

theorem doubts_literal_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_doubts_literal_step (__k + 1) (.call_doubts_literal p) =
      tagOutcome kayo_doubts_literalOut.ret_doubts_literal (KayoProg.run (__kayo_body_doubts_literal p) (runFuel kayo_doubts_literal_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_doubts_literal p) (runFuel kayo_doubts_literal_step __k) kayo_doubts_literalOut.ret_doubts_literal

theorem doubts_literal_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_doubts_literal_fuel (__k + 1) p = KayoProg.run (__kayo_body_doubts_literal p) (runFuel kayo_doubts_literal_step __k) := by
  unfold __kayo_fn_doubts_literal_fuel
  rw [doubts_literal_raw_succ]
  cases KayoProg.run (__kayo_body_doubts_literal p) (runFuel kayo_doubts_literal_step __k) <;> rfl

theorem doubts_literal_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_doubts_literal_step __k (.call_doubts_literal p) = tagOutcome kayo_doubts_literalOut.ret_doubts_literal (__kayo_fn_doubts_literal_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [doubts_literal_raw_succ, doubts_literal_succ]

theorem doubts_literal_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_doubts_literalOut)
    (__h : runFuel kayo_doubts_literal_step __k (.call_doubts_literal p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_doubts_literal __v ∧ __kayo_fn_doubts_literal_fuel __k p = .ok __v := by
  rw [doubts_literal_dispatch] at __h
  cases __r : __kayo_fn_doubts_literal_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem doubts_literal_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_doubts_literal (ε := ε) p) (runFuel kayo_doubts_literal_step __k) =
      match __kayo_fn_doubts_literal_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_doubts_literal KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, doubts_literal_dispatch]
  cases __kayo_fn_doubts_literal_fuel __k p <;> rfl

theorem doubts_literal_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_doubts_literal (ε := Empty) p) (runFuel kayo_doubts_literal_step __k) = __kayo_fn_doubts_literal_fuel __k p := by
  unfold KayoProg.run
  rw [doubts_literal_request_eval]
  cases __kayo_fn_doubts_literal_fuel __k p <;> rfl


end KayoSpec
