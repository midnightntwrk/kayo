module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem tested_names_zero (e : KExpr) :
    __kayo_fn_tested_names_fuel 0 e = .timeout := rfl

theorem tested_names_raw_succ (__k : Nat) (e : KExpr) :
    runFuel kayo_tested_names_step (__k + 1) (.call_tested_names e) =
      tagOutcome kayo_tested_namesOut.ret_tested_names (KayoProg.run (__kayo_body_tested_names e) (runFuel kayo_tested_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tested_names e) (runFuel kayo_tested_names_step __k) kayo_tested_namesOut.ret_tested_names

theorem tested_names_succ (__k : Nat) (e : KExpr) :
    __kayo_fn_tested_names_fuel (__k + 1) e = KayoProg.run (__kayo_body_tested_names e) (runFuel kayo_tested_names_step __k) := by
  unfold __kayo_fn_tested_names_fuel
  rw [tested_names_raw_succ]
  cases KayoProg.run (__kayo_body_tested_names e) (runFuel kayo_tested_names_step __k) <;> rfl

theorem tested_names_dispatch (__k : Nat) (e : KExpr) :
    runFuel kayo_tested_names_step __k (.call_tested_names e) = tagOutcome kayo_tested_namesOut.ret_tested_names (__kayo_fn_tested_names_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tested_names_raw_succ, tested_names_succ]

theorem tested_names_return_tag (__k : Nat) (e : KExpr) (__out : kayo_tested_namesOut)
    (__h : runFuel kayo_tested_names_step __k (.call_tested_names e) = .ok __out) :
    ∃ __v : (List String), __out = .ret_tested_names __v ∧ __kayo_fn_tested_names_fuel __k e = .ok __v := by
  rw [tested_names_dispatch] at __h
  cases __r : __kayo_fn_tested_names_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tested_names_request_eval {ε : Type} (__k : Nat) (e : KExpr) :
    KayoProg.eval (__kayo_req_tested_names (ε := ε) e) (runFuel kayo_tested_names_step __k) =
      match __kayo_fn_tested_names_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tested_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tested_names_dispatch]
  cases __kayo_fn_tested_names_fuel __k e <;> rfl

theorem tested_names_request_run (__k : Nat) (e : KExpr) :
    KayoProg.run (__kayo_req_tested_names (ε := Empty) e) (runFuel kayo_tested_names_step __k) = __kayo_fn_tested_names_fuel __k e := by
  unfold KayoProg.run
  rw [tested_names_request_eval]
  cases __kayo_fn_tested_names_fuel __k e <;> rfl


end KayoSpec
