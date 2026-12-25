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

theorem v2_law_names_zero (l : KLawDecl) :
    __kayo_fn_v2_law_names_fuel 0 l = .timeout := rfl

theorem v2_law_names_raw_succ (__k : Nat) (l : KLawDecl) :
    runFuel kayo_v2_law_names_step (__k + 1) (.call_v2_law_names l) =
      tagOutcome kayo_v2_law_namesOut.ret_v2_law_names (KayoProg.run (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k) kayo_v2_law_namesOut.ret_v2_law_names

theorem v2_law_names_succ (__k : Nat) (l : KLawDecl) :
    __kayo_fn_v2_law_names_fuel (__k + 1) l = KayoProg.run (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k) := by
  unfold __kayo_fn_v2_law_names_fuel
  rw [v2_law_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_law_names l) (runFuel kayo_v2_law_names_step __k) <;> rfl

theorem v2_law_names_dispatch (__k : Nat) (l : KLawDecl) :
    runFuel kayo_v2_law_names_step __k (.call_v2_law_names l) = tagOutcome kayo_v2_law_namesOut.ret_v2_law_names (__kayo_fn_v2_law_names_fuel __k l) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_law_names_raw_succ, v2_law_names_succ]

theorem v2_law_names_return_tag (__k : Nat) (l : KLawDecl) (__out : kayo_v2_law_namesOut)
    (__h : runFuel kayo_v2_law_names_step __k (.call_v2_law_names l) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_law_names __v ∧ __kayo_fn_v2_law_names_fuel __k l = .ok __v := by
  rw [v2_law_names_dispatch] at __h
  cases __r : __kayo_fn_v2_law_names_fuel __k l <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_law_names_request_eval {ε : Type} (__k : Nat) (l : KLawDecl) :
    KayoProg.eval (__kayo_req_v2_law_names (ε := ε) l) (runFuel kayo_v2_law_names_step __k) =
      match __kayo_fn_v2_law_names_fuel __k l with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_law_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_law_names_dispatch]
  cases __kayo_fn_v2_law_names_fuel __k l <;> rfl

theorem v2_law_names_request_run (__k : Nat) (l : KLawDecl) :
    KayoProg.run (__kayo_req_v2_law_names (ε := Empty) l) (runFuel kayo_v2_law_names_step __k) = __kayo_fn_v2_law_names_fuel __k l := by
  unfold KayoProg.run
  rw [v2_law_names_request_eval]
  cases __kayo_fn_v2_law_names_fuel __k l <;> rfl


end KayoSpec
