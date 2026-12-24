module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_predicate_zero (p : KorePattern) :
    __kayo_fn_gk_predicate_fuel 0 p = .timeout := rfl

theorem gk_predicate_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_predicate_step (__k + 1) (.call_gk_predicate p) =
      tagOutcome kayo_gk_predicateOut.ret_gk_predicate (KayoProg.run (__kayo_body_gk_predicate p) (runFuel kayo_gk_predicate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_predicate p) (runFuel kayo_gk_predicate_step __k) kayo_gk_predicateOut.ret_gk_predicate

theorem gk_predicate_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_gk_predicate_fuel (__k + 1) p = KayoProg.run (__kayo_body_gk_predicate p) (runFuel kayo_gk_predicate_step __k) := by
  unfold __kayo_fn_gk_predicate_fuel
  rw [gk_predicate_raw_succ]
  cases KayoProg.run (__kayo_body_gk_predicate p) (runFuel kayo_gk_predicate_step __k) <;> rfl

theorem gk_predicate_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_predicate_step __k (.call_gk_predicate p) = tagOutcome kayo_gk_predicateOut.ret_gk_predicate (__kayo_fn_gk_predicate_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_predicate_raw_succ, gk_predicate_succ]

theorem gk_predicate_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_gk_predicateOut)
    (__h : runFuel kayo_gk_predicate_step __k (.call_gk_predicate p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_predicate __v ∧ __kayo_fn_gk_predicate_fuel __k p = .ok __v := by
  rw [gk_predicate_dispatch] at __h
  cases __r : __kayo_fn_gk_predicate_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_predicate_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_predicate (ε := ε) p) (runFuel kayo_gk_predicate_step __k) =
      match __kayo_fn_gk_predicate_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_predicate KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_predicate_dispatch]
  cases __kayo_fn_gk_predicate_fuel __k p <;> rfl

theorem gk_predicate_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_predicate (ε := Empty) p) (runFuel kayo_gk_predicate_step __k) = __kayo_fn_gk_predicate_fuel __k p := by
  unfold KayoProg.run
  rw [gk_predicate_request_eval]
  cases __kayo_fn_gk_predicate_fuel __k p <;> rfl


theorem gk_plain_form_zero (p : KorePattern) :
    __kayo_fn_gk_plain_form_fuel 0 p = .timeout := rfl

theorem gk_plain_form_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_plain_form_step (__k + 1) (.call_gk_plain_form p) =
      tagOutcome kayo_gk_plain_formOut.ret_gk_plain_form (KayoProg.run (__kayo_body_gk_plain_form p) (runFuel kayo_gk_plain_form_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_plain_form p) (runFuel kayo_gk_plain_form_step __k) kayo_gk_plain_formOut.ret_gk_plain_form

theorem gk_plain_form_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_gk_plain_form_fuel (__k + 1) p = KayoProg.run (__kayo_body_gk_plain_form p) (runFuel kayo_gk_plain_form_step __k) := by
  unfold __kayo_fn_gk_plain_form_fuel
  rw [gk_plain_form_raw_succ]
  cases KayoProg.run (__kayo_body_gk_plain_form p) (runFuel kayo_gk_plain_form_step __k) <;> rfl

theorem gk_plain_form_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_plain_form_step __k (.call_gk_plain_form p) = tagOutcome kayo_gk_plain_formOut.ret_gk_plain_form (__kayo_fn_gk_plain_form_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_plain_form_raw_succ, gk_plain_form_succ]

theorem gk_plain_form_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_gk_plain_formOut)
    (__h : runFuel kayo_gk_plain_form_step __k (.call_gk_plain_form p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_plain_form __v ∧ __kayo_fn_gk_plain_form_fuel __k p = .ok __v := by
  rw [gk_plain_form_dispatch] at __h
  cases __r : __kayo_fn_gk_plain_form_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_plain_form_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_plain_form (ε := ε) p) (runFuel kayo_gk_plain_form_step __k) =
      match __kayo_fn_gk_plain_form_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_plain_form KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_plain_form_dispatch]
  cases __kayo_fn_gk_plain_form_fuel __k p <;> rfl

theorem gk_plain_form_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_plain_form (ε := Empty) p) (runFuel kayo_gk_plain_form_step __k) = __kayo_fn_gk_plain_form_fuel __k p := by
  unfold KayoProg.run
  rw [gk_plain_form_request_eval]
  cases __kayo_fn_gk_plain_form_fuel __k p <;> rfl


end KayoSpec
