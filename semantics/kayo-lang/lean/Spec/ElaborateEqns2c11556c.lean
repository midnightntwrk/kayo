module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_zero (n : String) (t : KType) (s : Elab) :
    __kayo_fn_bind_fuel 0 n t s = .timeout := rfl

theorem bind_raw_succ (__k : Nat) (n : String) (t : KType) (s : Elab) :
    runFuel kayo_bind_step (__k + 1) (.call_bind n t s) =
      tagOutcome kayo_bindOut.ret_bind (KayoProg.run (__kayo_body_bind n t s) (runFuel kayo_bind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind n t s) (runFuel kayo_bind_step __k) kayo_bindOut.ret_bind

theorem bind_succ (__k : Nat) (n : String) (t : KType) (s : Elab) :
    __kayo_fn_bind_fuel (__k + 1) n t s = KayoProg.run (__kayo_body_bind n t s) (runFuel kayo_bind_step __k) := by
  unfold __kayo_fn_bind_fuel
  rw [bind_raw_succ]
  cases KayoProg.run (__kayo_body_bind n t s) (runFuel kayo_bind_step __k) <;> rfl

theorem bind_dispatch (__k : Nat) (n : String) (t : KType) (s : Elab) :
    runFuel kayo_bind_step __k (.call_bind n t s) = tagOutcome kayo_bindOut.ret_bind (__kayo_fn_bind_fuel __k n t s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_raw_succ, bind_succ]

theorem bind_return_tag (__k : Nat) (n : String) (t : KType) (s : Elab) (__out : kayo_bindOut)
    (__h : runFuel kayo_bind_step __k (.call_bind n t s) = .ok __out) :
    ∃ __v : (Except String Elab), __out = .ret_bind __v ∧ __kayo_fn_bind_fuel __k n t s = .ok __v := by
  rw [bind_dispatch] at __h
  cases __r : __kayo_fn_bind_fuel __k n t s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_request_eval {ε : Type} (__k : Nat) (n : String) (t : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_bind (ε := ε) n t s) (runFuel kayo_bind_step __k) =
      match __kayo_fn_bind_fuel __k n t s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_dispatch]
  cases __kayo_fn_bind_fuel __k n t s <;> rfl

theorem bind_request_run (__k : Nat) (n : String) (t : KType) (s : Elab) :
    KayoProg.run (__kayo_req_bind (ε := Empty) n t s) (runFuel kayo_bind_step __k) = __kayo_fn_bind_fuel __k n t s := by
  unfold KayoProg.run
  rw [bind_request_eval]
  cases __kayo_fn_bind_fuel __k n t s <;> rfl


theorem solve_zero (form : NatForm_m7tyforms) (s : Elab) :
    __kayo_fn_solve_fuel 0 form s = .timeout := rfl

theorem solve_raw_succ (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    runFuel kayo_bind_step (__k + 1) (.call_solve form s) =
      tagOutcome kayo_bindOut.ret_solve (KayoProg.run (__kayo_body_solve form s) (runFuel kayo_bind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve form s) (runFuel kayo_bind_step __k) kayo_bindOut.ret_solve

theorem solve_succ (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    __kayo_fn_solve_fuel (__k + 1) form s = KayoProg.run (__kayo_body_solve form s) (runFuel kayo_bind_step __k) := by
  unfold __kayo_fn_solve_fuel
  rw [solve_raw_succ]
  cases KayoProg.run (__kayo_body_solve form s) (runFuel kayo_bind_step __k) <;> rfl

theorem solve_dispatch (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    runFuel kayo_bind_step __k (.call_solve form s) = tagOutcome kayo_bindOut.ret_solve (__kayo_fn_solve_fuel __k form s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_raw_succ, solve_succ]

theorem solve_return_tag (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) (__out : kayo_bindOut)
    (__h : runFuel kayo_bind_step __k (.call_solve form s) = .ok __out) :
    ∃ __v : (Except String Elab), __out = .ret_solve __v ∧ __kayo_fn_solve_fuel __k form s = .ok __v := by
  rw [solve_dispatch] at __h
  cases __r : __kayo_fn_solve_fuel __k form s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_request_eval {ε : Type} (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    KayoProg.eval (__kayo_req_solve (ε := ε) form s) (runFuel kayo_bind_step __k) =
      match __kayo_fn_solve_fuel __k form s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_dispatch]
  cases __kayo_fn_solve_fuel __k form s <;> rfl

theorem solve_request_run (__k : Nat) (form : NatForm_m7tyforms) (s : Elab) :
    KayoProg.run (__kayo_req_solve (ε := Empty) form s) (runFuel kayo_bind_step __k) = __kayo_fn_solve_fuel __k form s := by
  unfold KayoProg.run
  rw [solve_request_eval]
  cases __kayo_fn_solve_fuel __k form s <;> rfl


end KayoSpec
