module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem elab_guard_zero (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) :
    __kayo_fn_elab_guard_fuel 0 env r s = .timeout := rfl

theorem elab_guard_raw_succ (__k : Nat) (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) :
    runFuel kayo_elab_guard_step (__k + 1) (.call_elab_guard env r s) =
      tagOutcome kayo_elab_guardOut.ret_elab_guard (KayoProg.run (__kayo_body_elab_guard env r s) (runFuel kayo_elab_guard_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_guard env r s) (runFuel kayo_elab_guard_step __k) kayo_elab_guardOut.ret_elab_guard

theorem elab_guard_succ (__k : Nat) (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) :
    __kayo_fn_elab_guard_fuel (__k + 1) env r s = KayoProg.run (__kayo_body_elab_guard env r s) (runFuel kayo_elab_guard_step __k) := by
  unfold __kayo_fn_elab_guard_fuel
  rw [elab_guard_raw_succ]
  cases KayoProg.run (__kayo_body_elab_guard env r s) (runFuel kayo_elab_guard_step __k) <;> rfl

theorem elab_guard_dispatch (__k : Nat) (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) :
    runFuel kayo_elab_guard_step __k (.call_elab_guard env r s) = tagOutcome kayo_elab_guardOut.ret_elab_guard (__kayo_fn_elab_guard_fuel __k env r s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_guard_raw_succ, elab_guard_succ]

theorem elab_guard_return_tag (__k : Nat) (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) (__out : kayo_elab_guardOut)
    (__h : runFuel kayo_elab_guard_step __k (.call_elab_guard env r s) = .ok __out) :
    ∃ __v : (Except String (KGrammarRhs × Elab)), __out = .ret_elab_guard __v ∧ __kayo_fn_elab_guard_fuel __k env r s = .ok __v := by
  rw [elab_guard_dispatch] at __h
  cases __r : __kayo_fn_elab_guard_fuel __k env r s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_guard_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_guard (ε := ε) env r s) (runFuel kayo_elab_guard_step __k) =
      match __kayo_fn_elab_guard_fuel __k env r s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_guard KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_guard_dispatch]
  cases __kayo_fn_elab_guard_fuel __k env r s <;> rfl

theorem elab_guard_request_run (__k : Nat) (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) :
    KayoProg.run (__kayo_req_elab_guard (ε := Empty) env r s) (runFuel kayo_elab_guard_step __k) = __kayo_fn_elab_guard_fuel __k env r s := by
  unfold KayoProg.run
  rw [elab_guard_request_eval]
  cases __kayo_fn_elab_guard_fuel __k env r s <;> rfl


end KayoSpec
