module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_rule_zero (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    __kayo_fn_try_rule_fuel 0 th fuel state r = .timeout := rfl

theorem try_rule_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    runFuel kayo_try_rule_step (__k + 1) (.call_try_rule th fuel state r) =
      tagOutcome kayo_try_ruleOut.ret_try_rule (KayoProg.run (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k) kayo_try_ruleOut.ret_try_rule

theorem try_rule_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    __kayo_fn_try_rule_fuel (__k + 1) th fuel state r = KayoProg.run (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k) := by
  unfold __kayo_fn_try_rule_fuel
  rw [try_rule_raw_succ]
  cases KayoProg.run (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k) <;> rfl

theorem try_rule_dispatch (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    runFuel kayo_try_rule_step __k (.call_try_rule th fuel state r) = tagOutcome kayo_try_ruleOut.ret_try_rule (__kayo_fn_try_rule_fuel __k th fuel state r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_rule_raw_succ, try_rule_succ]

theorem try_rule_return_tag (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) (__out : kayo_try_ruleOut)
    (__h : runFuel kayo_try_rule_step __k (.call_try_rule th fuel state r) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_try_rule __v ∧ __kayo_fn_try_rule_fuel __k th fuel state r = .ok __v := by
  rw [try_rule_dispatch] at __h
  cases __r : __kayo_fn_try_rule_fuel __k th fuel state r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_rule_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    KayoProg.eval (__kayo_req_try_rule (ε := ε) th fuel state r) (runFuel kayo_try_rule_step __k) =
      match __kayo_fn_try_rule_fuel __k th fuel state r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_rule KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_rule_dispatch]
  cases __kayo_fn_try_rule_fuel __k th fuel state r <;> rfl

theorem try_rule_request_run (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    KayoProg.run (__kayo_req_try_rule (ε := Empty) th fuel state r) (runFuel kayo_try_rule_step __k) = __kayo_fn_try_rule_fuel __k th fuel state r := by
  unfold KayoProg.run
  rw [try_rule_request_eval]
  cases __kayo_fn_try_rule_fuel __k th fuel state r <;> rfl


end KayoSpec
