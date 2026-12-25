module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem cover_head_zero (p : KorePattern) :
    __kayo_fn_cover_head_fuel 0 p = .timeout := rfl

theorem cover_head_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_cover_head_step (__k + 1) (.call_cover_head p) =
      tagOutcome kayo_cover_headOut.ret_cover_head (KayoProg.run (__kayo_body_cover_head p) (runFuel kayo_cover_head_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cover_head p) (runFuel kayo_cover_head_step __k) kayo_cover_headOut.ret_cover_head

theorem cover_head_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_cover_head_fuel (__k + 1) p = KayoProg.run (__kayo_body_cover_head p) (runFuel kayo_cover_head_step __k) := by
  unfold __kayo_fn_cover_head_fuel
  rw [cover_head_raw_succ]
  cases KayoProg.run (__kayo_body_cover_head p) (runFuel kayo_cover_head_step __k) <;> rfl

theorem cover_head_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_cover_head_step __k (.call_cover_head p) = tagOutcome kayo_cover_headOut.ret_cover_head (__kayo_fn_cover_head_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cover_head_raw_succ, cover_head_succ]

theorem cover_head_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_cover_headOut)
    (__h : runFuel kayo_cover_head_step __k (.call_cover_head p) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_cover_head __v ∧ __kayo_fn_cover_head_fuel __k p = .ok __v := by
  rw [cover_head_dispatch] at __h
  cases __r : __kayo_fn_cover_head_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cover_head_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cover_head (ε := ε) p) (runFuel kayo_cover_head_step __k) =
      match __kayo_fn_cover_head_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cover_head KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cover_head_dispatch]
  cases __kayo_fn_cover_head_fuel __k p <;> rfl

theorem cover_head_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_cover_head (ε := Empty) p) (runFuel kayo_cover_head_step __k) = __kayo_fn_cover_head_fuel __k p := by
  unfold KayoProg.run
  rw [cover_head_request_eval]
  cases __kayo_fn_cover_head_fuel __k p <;> rfl


end KayoSpec
