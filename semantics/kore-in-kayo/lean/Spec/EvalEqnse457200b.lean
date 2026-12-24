module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem denotes_one_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_denotes_one_fuel 0 th p = .timeout := rfl

theorem denotes_one_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_denotes_one_step (__k + 1) (.call_denotes_one th p) =
      tagOutcome kayo_denotes_oneOut.ret_denotes_one (KayoProg.run (__kayo_body_denotes_one th p) (runFuel kayo_denotes_one_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_denotes_one th p) (runFuel kayo_denotes_one_step __k) kayo_denotes_oneOut.ret_denotes_one

theorem denotes_one_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_denotes_one_fuel (__k + 1) th p = KayoProg.run (__kayo_body_denotes_one th p) (runFuel kayo_denotes_one_step __k) := by
  unfold __kayo_fn_denotes_one_fuel
  rw [denotes_one_raw_succ]
  cases KayoProg.run (__kayo_body_denotes_one th p) (runFuel kayo_denotes_one_step __k) <;> rfl

theorem denotes_one_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_denotes_one_step __k (.call_denotes_one th p) = tagOutcome kayo_denotes_oneOut.ret_denotes_one (__kayo_fn_denotes_one_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [denotes_one_raw_succ, denotes_one_succ]

theorem denotes_one_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_denotes_oneOut)
    (__h : runFuel kayo_denotes_one_step __k (.call_denotes_one th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_denotes_one __v ∧ __kayo_fn_denotes_one_fuel __k th p = .ok __v := by
  rw [denotes_one_dispatch] at __h
  cases __r : __kayo_fn_denotes_one_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem denotes_one_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_denotes_one (ε := ε) th p) (runFuel kayo_denotes_one_step __k) =
      match __kayo_fn_denotes_one_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_denotes_one KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, denotes_one_dispatch]
  cases __kayo_fn_denotes_one_fuel __k th p <;> rfl

theorem denotes_one_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_denotes_one (ε := Empty) th p) (runFuel kayo_denotes_one_step __k) = __kayo_fn_denotes_one_fuel __k th p := by
  unfold KayoProg.run
  rw [denotes_one_request_eval]
  cases __kayo_fn_denotes_one_fuel __k th p <;> rfl


end KayoSpec
