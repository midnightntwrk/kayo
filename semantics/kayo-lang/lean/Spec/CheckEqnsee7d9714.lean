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

theorem try_ok_law_zero (l : KLawDecl) :
    __kayo_fn_try_ok_law_fuel 0 l = .timeout := rfl

theorem try_ok_law_raw_succ (__k : Nat) (l : KLawDecl) :
    runFuel kayo_try_ok_law_step (__k + 1) (.call_try_ok_law l) =
      tagOutcome kayo_try_ok_lawOut.ret_try_ok_law (KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) kayo_try_ok_lawOut.ret_try_ok_law

theorem try_ok_law_succ (__k : Nat) (l : KLawDecl) :
    __kayo_fn_try_ok_law_fuel (__k + 1) l = KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) := by
  unfold __kayo_fn_try_ok_law_fuel
  rw [try_ok_law_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) <;> rfl

theorem try_ok_law_dispatch (__k : Nat) (l : KLawDecl) :
    runFuel kayo_try_ok_law_step __k (.call_try_ok_law l) = tagOutcome kayo_try_ok_lawOut.ret_try_ok_law (__kayo_fn_try_ok_law_fuel __k l) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_law_raw_succ, try_ok_law_succ]

theorem try_ok_law_return_tag (__k : Nat) (l : KLawDecl) (__out : kayo_try_ok_lawOut)
    (__h : runFuel kayo_try_ok_law_step __k (.call_try_ok_law l) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_law __v ∧ __kayo_fn_try_ok_law_fuel __k l = .ok __v := by
  rw [try_ok_law_dispatch] at __h
  cases __r : __kayo_fn_try_ok_law_fuel __k l <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_law_request_eval {ε : Type} (__k : Nat) (l : KLawDecl) :
    KayoProg.eval (__kayo_req_try_ok_law (ε := ε) l) (runFuel kayo_try_ok_law_step __k) =
      match __kayo_fn_try_ok_law_fuel __k l with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_law KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_law_dispatch]
  cases __kayo_fn_try_ok_law_fuel __k l <;> rfl

theorem try_ok_law_request_run (__k : Nat) (l : KLawDecl) :
    KayoProg.run (__kayo_req_try_ok_law (ε := Empty) l) (runFuel kayo_try_ok_law_step __k) = __kayo_fn_try_ok_law_fuel __k l := by
  unfold KayoProg.run
  rw [try_ok_law_request_eval]
  cases __kayo_fn_try_ok_law_fuel __k l <;> rfl


end KayoSpec
