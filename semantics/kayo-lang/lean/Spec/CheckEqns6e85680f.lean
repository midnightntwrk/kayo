module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem v2_nat_terms_zero (t : KType) :
    __kayo_fn_v2_nat_terms_fuel 0 t = .timeout := rfl

theorem v2_nat_terms_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_terms_step (__k + 1) (.call_v2_nat_terms t) =
      tagOutcome kayo_v2_nat_termsOut.ret_v2_nat_terms (KayoProg.run (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k) kayo_v2_nat_termsOut.ret_v2_nat_terms

theorem v2_nat_terms_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_terms_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k) := by
  unfold __kayo_fn_v2_nat_terms_fuel
  rw [v2_nat_terms_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k) <;> rfl

theorem v2_nat_terms_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_terms_step __k (.call_v2_nat_terms t) = tagOutcome kayo_v2_nat_termsOut.ret_v2_nat_terms (__kayo_fn_v2_nat_terms_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_terms_raw_succ, v2_nat_terms_succ]

theorem v2_nat_terms_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_termsOut)
    (__h : runFuel kayo_v2_nat_terms_step __k (.call_v2_nat_terms t) = .ok __out) :
    ∃ __v : (Option (KayoMap String Int)), __out = .ret_v2_nat_terms __v ∧ __kayo_fn_v2_nat_terms_fuel __k t = .ok __v := by
  rw [v2_nat_terms_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_terms_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_terms_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_terms (ε := ε) t) (runFuel kayo_v2_nat_terms_step __k) =
      match __kayo_fn_v2_nat_terms_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_terms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_terms_dispatch]
  cases __kayo_fn_v2_nat_terms_fuel __k t <;> rfl

theorem v2_nat_terms_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_terms (ε := Empty) t) (runFuel kayo_v2_nat_terms_step __k) = __kayo_fn_v2_nat_terms_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_terms_request_eval]
  cases __kayo_fn_v2_nat_terms_fuel __k t <;> rfl


theorem v2_nat_fits_zero (t : KType) :
    __kayo_fn_v2_nat_fits_fuel 0 t = .timeout := rfl

theorem v2_nat_fits_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_fits_step (__k + 1) (.call_v2_nat_fits t) =
      tagOutcome kayo_v2_nat_fitsOut.ret_v2_nat_fits (KayoProg.run (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k) kayo_v2_nat_fitsOut.ret_v2_nat_fits

theorem v2_nat_fits_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_fits_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k) := by
  unfold __kayo_fn_v2_nat_fits_fuel
  rw [v2_nat_fits_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k) <;> rfl

theorem v2_nat_fits_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_fits_step __k (.call_v2_nat_fits t) = tagOutcome kayo_v2_nat_fitsOut.ret_v2_nat_fits (__kayo_fn_v2_nat_fits_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_fits_raw_succ, v2_nat_fits_succ]

theorem v2_nat_fits_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_fitsOut)
    (__h : runFuel kayo_v2_nat_fits_step __k (.call_v2_nat_fits t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_nat_fits __v ∧ __kayo_fn_v2_nat_fits_fuel __k t = .ok __v := by
  rw [v2_nat_fits_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_fits_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_fits_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_fits (ε := ε) t) (runFuel kayo_v2_nat_fits_step __k) =
      match __kayo_fn_v2_nat_fits_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_fits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_fits_dispatch]
  cases __kayo_fn_v2_nat_fits_fuel __k t <;> rfl

theorem v2_nat_fits_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_fits (ε := Empty) t) (runFuel kayo_v2_nat_fits_step __k) = __kayo_fn_v2_nat_fits_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_fits_request_eval]
  cases __kayo_fn_v2_nat_fits_fuel __k t <;> rfl


end KayoSpec
