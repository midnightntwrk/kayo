module
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem doubtful_atoms_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_doubtful_atoms_fuel 0 th p = .timeout := rfl

theorem doubtful_atoms_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_doubtful_atoms_step (__k + 1) (.call_doubtful_atoms th p) =
      tagOutcome kayo_doubtful_atomsOut.ret_doubtful_atoms (KayoProg.run (__kayo_body_doubtful_atoms th p) (runFuel kayo_doubtful_atoms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_doubtful_atoms th p) (runFuel kayo_doubtful_atoms_step __k) kayo_doubtful_atomsOut.ret_doubtful_atoms

theorem doubtful_atoms_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_doubtful_atoms_fuel (__k + 1) th p = KayoProg.run (__kayo_body_doubtful_atoms th p) (runFuel kayo_doubtful_atoms_step __k) := by
  unfold __kayo_fn_doubtful_atoms_fuel
  rw [doubtful_atoms_raw_succ]
  cases KayoProg.run (__kayo_body_doubtful_atoms th p) (runFuel kayo_doubtful_atoms_step __k) <;> rfl

theorem doubtful_atoms_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_doubtful_atoms_step __k (.call_doubtful_atoms th p) = tagOutcome kayo_doubtful_atomsOut.ret_doubtful_atoms (__kayo_fn_doubtful_atoms_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [doubtful_atoms_raw_succ, doubtful_atoms_succ]

theorem doubtful_atoms_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_doubtful_atomsOut)
    (__h : runFuel kayo_doubtful_atoms_step __k (.call_doubtful_atoms th p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_doubtful_atoms __v ∧ __kayo_fn_doubtful_atoms_fuel __k th p = .ok __v := by
  rw [doubtful_atoms_dispatch] at __h
  cases __r : __kayo_fn_doubtful_atoms_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem doubtful_atoms_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_doubtful_atoms (ε := ε) th p) (runFuel kayo_doubtful_atoms_step __k) =
      match __kayo_fn_doubtful_atoms_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_doubtful_atoms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, doubtful_atoms_dispatch]
  cases __kayo_fn_doubtful_atoms_fuel __k th p <;> rfl

theorem doubtful_atoms_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_doubtful_atoms (ε := Empty) th p) (runFuel kayo_doubtful_atoms_step __k) = __kayo_fn_doubtful_atoms_fuel __k th p := by
  unfold KayoProg.run
  rw [doubtful_atoms_request_eval]
  cases __kayo_fn_doubtful_atoms_fuel __k th p <;> rfl


end KayoSpec
