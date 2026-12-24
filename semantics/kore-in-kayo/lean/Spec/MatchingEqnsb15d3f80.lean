module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem has_colls_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_has_colls_fuel 0 th p = .timeout := rfl

theorem has_colls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_has_colls_step (__k + 1) (.call_has_colls th p) =
      tagOutcome kayo_has_collsOut.ret_has_colls (KayoProg.run (__kayo_body_has_colls th p) (runFuel kayo_has_colls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_colls th p) (runFuel kayo_has_colls_step __k) kayo_has_collsOut.ret_has_colls

theorem has_colls_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_has_colls_fuel (__k + 1) th p = KayoProg.run (__kayo_body_has_colls th p) (runFuel kayo_has_colls_step __k) := by
  unfold __kayo_fn_has_colls_fuel
  rw [has_colls_raw_succ]
  cases KayoProg.run (__kayo_body_has_colls th p) (runFuel kayo_has_colls_step __k) <;> rfl

theorem has_colls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_has_colls_step __k (.call_has_colls th p) = tagOutcome kayo_has_collsOut.ret_has_colls (__kayo_fn_has_colls_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_colls_raw_succ, has_colls_succ]

theorem has_colls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_has_collsOut)
    (__h : runFuel kayo_has_colls_step __k (.call_has_colls th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_colls __v ∧ __kayo_fn_has_colls_fuel __k th p = .ok __v := by
  rw [has_colls_dispatch] at __h
  cases __r : __kayo_fn_has_colls_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_colls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_has_colls (ε := ε) th p) (runFuel kayo_has_colls_step __k) =
      match __kayo_fn_has_colls_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_colls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_colls_dispatch]
  cases __kayo_fn_has_colls_fuel __k th p <;> rfl

theorem has_colls_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_has_colls (ε := Empty) th p) (runFuel kayo_has_colls_step __k) = __kayo_fn_has_colls_fuel __k th p := by
  unfold KayoProg.run
  rw [has_colls_request_eval]
  cases __kayo_fn_has_colls_fuel __k th p <;> rfl


end KayoSpec
