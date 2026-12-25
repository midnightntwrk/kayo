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

theorem undetermined_zero (t : KType) :
    __kayo_fn_undetermined_fuel 0 t = .timeout := rfl

theorem undetermined_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_undetermined_step (__k + 1) (.call_undetermined t) =
      tagOutcome kayo_undeterminedOut.ret_undetermined (KayoProg.run (__kayo_body_undetermined t) (runFuel kayo_undetermined_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_undetermined t) (runFuel kayo_undetermined_step __k) kayo_undeterminedOut.ret_undetermined

theorem undetermined_succ (__k : Nat) (t : KType) :
    __kayo_fn_undetermined_fuel (__k + 1) t = KayoProg.run (__kayo_body_undetermined t) (runFuel kayo_undetermined_step __k) := by
  unfold __kayo_fn_undetermined_fuel
  rw [undetermined_raw_succ]
  cases KayoProg.run (__kayo_body_undetermined t) (runFuel kayo_undetermined_step __k) <;> rfl

theorem undetermined_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_undetermined_step __k (.call_undetermined t) = tagOutcome kayo_undeterminedOut.ret_undetermined (__kayo_fn_undetermined_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [undetermined_raw_succ, undetermined_succ]

theorem undetermined_return_tag (__k : Nat) (t : KType) (__out : kayo_undeterminedOut)
    (__h : runFuel kayo_undetermined_step __k (.call_undetermined t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_undetermined __v ∧ __kayo_fn_undetermined_fuel __k t = .ok __v := by
  rw [undetermined_dispatch] at __h
  cases __r : __kayo_fn_undetermined_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem undetermined_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_undetermined (ε := ε) t) (runFuel kayo_undetermined_step __k) =
      match __kayo_fn_undetermined_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_undetermined KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, undetermined_dispatch]
  cases __kayo_fn_undetermined_fuel __k t <;> rfl

theorem undetermined_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_undetermined (ε := Empty) t) (runFuel kayo_undetermined_step __k) = __kayo_fn_undetermined_fuel __k t := by
  unfold KayoProg.run
  rw [undetermined_request_eval]
  cases __kayo_fn_undetermined_fuel __k t <;> rfl


theorem solve_equations_zero (eqs : (List (KType × KType))) (solved : (KayoMap String KType)) :
    __kayo_fn_solve_equations_fuel 0 eqs solved = .timeout := rfl

theorem solve_equations_raw_succ (__k : Nat) (eqs : (List (KType × KType))) (solved : (KayoMap String KType)) :
    runFuel kayo_solve_equations_step (__k + 1) (.call_solve_equations eqs solved) =
      tagOutcome kayo_solve_equationsOut.ret_solve_equations (KayoProg.run (__kayo_body_solve_equations eqs solved) (runFuel kayo_solve_equations_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve_equations eqs solved) (runFuel kayo_solve_equations_step __k) kayo_solve_equationsOut.ret_solve_equations

theorem solve_equations_succ (__k : Nat) (eqs : (List (KType × KType))) (solved : (KayoMap String KType)) :
    __kayo_fn_solve_equations_fuel (__k + 1) eqs solved = KayoProg.run (__kayo_body_solve_equations eqs solved) (runFuel kayo_solve_equations_step __k) := by
  unfold __kayo_fn_solve_equations_fuel
  rw [solve_equations_raw_succ]
  cases KayoProg.run (__kayo_body_solve_equations eqs solved) (runFuel kayo_solve_equations_step __k) <;> rfl

theorem solve_equations_dispatch (__k : Nat) (eqs : (List (KType × KType))) (solved : (KayoMap String KType)) :
    runFuel kayo_solve_equations_step __k (.call_solve_equations eqs solved) = tagOutcome kayo_solve_equationsOut.ret_solve_equations (__kayo_fn_solve_equations_fuel __k eqs solved) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_equations_raw_succ, solve_equations_succ]

theorem solve_equations_return_tag (__k : Nat) (eqs : (List (KType × KType))) (solved : (KayoMap String KType)) (__out : kayo_solve_equationsOut)
    (__h : runFuel kayo_solve_equations_step __k (.call_solve_equations eqs solved) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_solve_equations __v ∧ __kayo_fn_solve_equations_fuel __k eqs solved = .ok __v := by
  rw [solve_equations_dispatch] at __h
  cases __r : __kayo_fn_solve_equations_fuel __k eqs solved <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_equations_request_eval {ε : Type} (__k : Nat) (eqs : (List (KType × KType))) (solved : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_solve_equations (ε := ε) eqs solved) (runFuel kayo_solve_equations_step __k) =
      match __kayo_fn_solve_equations_fuel __k eqs solved with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve_equations KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_equations_dispatch]
  cases __kayo_fn_solve_equations_fuel __k eqs solved <;> rfl

theorem solve_equations_request_run (__k : Nat) (eqs : (List (KType × KType))) (solved : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_solve_equations (ε := Empty) eqs solved) (runFuel kayo_solve_equations_step __k) = __kayo_fn_solve_equations_fuel __k eqs solved := by
  unfold KayoProg.run
  rw [solve_equations_request_eval]
  cases __kayo_fn_solve_equations_fuel __k eqs solved <;> rfl


end KayoSpec
