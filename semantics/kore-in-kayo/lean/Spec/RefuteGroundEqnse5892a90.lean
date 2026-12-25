module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_lives_by_zero (cx : GkCx) (st : GkSt) (m : KorePattern) :
    __kayo_fn_gk_lives_by_fuel 0 cx st m = .timeout := rfl

theorem gk_lives_by_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (m : KorePattern) :
    runFuel kayo_gk_lives_by_step (__k + 1) (.call_gk_lives_by cx st m) =
      tagOutcome kayo_gk_lives_byOut.ret_gk_lives_by (KayoProg.run (__kayo_body_gk_lives_by cx st m) (runFuel kayo_gk_lives_by_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_lives_by cx st m) (runFuel kayo_gk_lives_by_step __k) kayo_gk_lives_byOut.ret_gk_lives_by

theorem gk_lives_by_succ (__k : Nat) (cx : GkCx) (st : GkSt) (m : KorePattern) :
    __kayo_fn_gk_lives_by_fuel (__k + 1) cx st m = KayoProg.run (__kayo_body_gk_lives_by cx st m) (runFuel kayo_gk_lives_by_step __k) := by
  unfold __kayo_fn_gk_lives_by_fuel
  rw [gk_lives_by_raw_succ]
  cases KayoProg.run (__kayo_body_gk_lives_by cx st m) (runFuel kayo_gk_lives_by_step __k) <;> rfl

theorem gk_lives_by_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (m : KorePattern) :
    runFuel kayo_gk_lives_by_step __k (.call_gk_lives_by cx st m) = tagOutcome kayo_gk_lives_byOut.ret_gk_lives_by (__kayo_fn_gk_lives_by_fuel __k cx st m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_lives_by_raw_succ, gk_lives_by_succ]

theorem gk_lives_by_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (m : KorePattern) (__out : kayo_gk_lives_byOut)
    (__h : runFuel kayo_gk_lives_by_step __k (.call_gk_lives_by cx st m) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_lives_by __v ∧ __kayo_fn_gk_lives_by_fuel __k cx st m = .ok __v := by
  rw [gk_lives_by_dispatch] at __h
  cases __r : __kayo_fn_gk_lives_by_fuel __k cx st m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_lives_by_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (m : KorePattern) :
    KayoProg.eval (__kayo_req_gk_lives_by (ε := ε) cx st m) (runFuel kayo_gk_lives_by_step __k) =
      match __kayo_fn_gk_lives_by_fuel __k cx st m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_lives_by KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_lives_by_dispatch]
  cases __kayo_fn_gk_lives_by_fuel __k cx st m <;> rfl

theorem gk_lives_by_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (m : KorePattern) :
    KayoProg.run (__kayo_req_gk_lives_by (ε := Empty) cx st m) (runFuel kayo_gk_lives_by_step __k) = __kayo_fn_gk_lives_by_fuel __k cx st m := by
  unfold KayoProg.run
  rw [gk_lives_by_request_eval]
  cases __kayo_fn_gk_lives_by_fuel __k cx st m <;> rfl


end KayoSpec
