module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_zip_zero (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_gk_zip_fuel 0 acc ps qs = .timeout := rfl

theorem gk_zip_raw_succ (__k : Nat) (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_gk_zip_step (__k + 1) (.call_gk_zip acc ps qs) =
      tagOutcome kayo_gk_zipOut.ret_gk_zip (KayoProg.run (__kayo_body_gk_zip acc ps qs) (runFuel kayo_gk_zip_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_zip acc ps qs) (runFuel kayo_gk_zip_step __k) kayo_gk_zipOut.ret_gk_zip

theorem gk_zip_succ (__k : Nat) (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_gk_zip_fuel (__k + 1) acc ps qs = KayoProg.run (__kayo_body_gk_zip acc ps qs) (runFuel kayo_gk_zip_step __k) := by
  unfold __kayo_fn_gk_zip_fuel
  rw [gk_zip_raw_succ]
  cases KayoProg.run (__kayo_body_gk_zip acc ps qs) (runFuel kayo_gk_zip_step __k) <;> rfl

theorem gk_zip_dispatch (__k : Nat) (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_gk_zip_step __k (.call_gk_zip acc ps qs) = tagOutcome kayo_gk_zipOut.ret_gk_zip (__kayo_fn_gk_zip_fuel __k acc ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_zip_raw_succ, gk_zip_succ]

theorem gk_zip_return_tag (__k : Nat) (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_gk_zipOut)
    (__h : runFuel kayo_gk_zip_step __k (.call_gk_zip acc ps qs) = .ok __out) :
    ∃ __v : (List (KorePattern × KorePattern)), __out = .ret_gk_zip __v ∧ __kayo_fn_gk_zip_fuel __k acc ps qs = .ok __v := by
  rw [gk_zip_dispatch] at __h
  cases __r : __kayo_fn_gk_zip_fuel __k acc ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_zip_request_eval {ε : Type} (__k : Nat) (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_gk_zip (ε := ε) acc ps qs) (runFuel kayo_gk_zip_step __k) =
      match __kayo_fn_gk_zip_fuel __k acc ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_zip KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_zip_dispatch]
  cases __kayo_fn_gk_zip_fuel __k acc ps qs <;> rfl

theorem gk_zip_request_run (__k : Nat) (acc : (List (KorePattern × KorePattern))) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_gk_zip (ε := Empty) acc ps qs) (runFuel kayo_gk_zip_step __k) = __kayo_fn_gk_zip_fuel __k acc ps qs := by
  unfold KayoProg.run
  rw [gk_zip_request_eval]
  cases __kayo_fn_gk_zip_fuel __k acc ps qs <;> rfl


end KayoSpec
