module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem valued_fact_zero (valued : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_valued_fact_fuel 0 valued p = .timeout := rfl

theorem valued_fact_raw_succ (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_valued_fact_step (__k + 1) (.call_valued_fact valued p) =
      tagOutcome kayo_valued_factOut.ret_valued_fact (KayoProg.run (__kayo_body_valued_fact valued p) (runFuel kayo_valued_fact_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_valued_fact valued p) (runFuel kayo_valued_fact_step __k) kayo_valued_factOut.ret_valued_fact

theorem valued_fact_succ (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_valued_fact_fuel (__k + 1) valued p = KayoProg.run (__kayo_body_valued_fact valued p) (runFuel kayo_valued_fact_step __k) := by
  unfold __kayo_fn_valued_fact_fuel
  rw [valued_fact_raw_succ]
  cases KayoProg.run (__kayo_body_valued_fact valued p) (runFuel kayo_valued_fact_step __k) <;> rfl

theorem valued_fact_dispatch (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_valued_fact_step __k (.call_valued_fact valued p) = tagOutcome kayo_valued_factOut.ret_valued_fact (__kayo_fn_valued_fact_fuel __k valued p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [valued_fact_raw_succ, valued_fact_succ]

theorem valued_fact_return_tag (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) (__out : kayo_valued_factOut)
    (__h : runFuel kayo_valued_fact_step __k (.call_valued_fact valued p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_valued_fact __v ∧ __kayo_fn_valued_fact_fuel __k valued p = .ok __v := by
  rw [valued_fact_dispatch] at __h
  cases __r : __kayo_fn_valued_fact_fuel __k valued p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem valued_fact_request_eval {ε : Type} (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_valued_fact (ε := ε) valued p) (runFuel kayo_valued_fact_step __k) =
      match __kayo_fn_valued_fact_fuel __k valued p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_valued_fact KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, valued_fact_dispatch]
  cases __kayo_fn_valued_fact_fuel __k valued p <;> rfl

theorem valued_fact_request_run (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_valued_fact (ε := Empty) valued p) (runFuel kayo_valued_fact_step __k) = __kayo_fn_valued_fact_fuel __k valued p := by
  unfold KayoProg.run
  rw [valued_fact_request_eval]
  cases __kayo_fn_valued_fact_fuel __k valued p <;> rfl


end KayoSpec
