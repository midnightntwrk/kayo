module
public import Spec.Loose

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem walked_zero (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) :
    __kayo_fn_walked_fuel 0 th w l0 t = .timeout := rfl

theorem walked_raw_succ (__k : Nat) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) :
    runFuel kayo_walked_step (__k + 1) (.call_walked th w l0 t) =
      tagOutcome kayo_walkedOut.ret_walked (KayoProg.run (__kayo_body_walked th w l0 t) (runFuel kayo_walked_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_walked th w l0 t) (runFuel kayo_walked_step __k) kayo_walkedOut.ret_walked

theorem walked_succ (__k : Nat) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) :
    __kayo_fn_walked_fuel (__k + 1) th w l0 t = KayoProg.run (__kayo_body_walked th w l0 t) (runFuel kayo_walked_step __k) := by
  unfold __kayo_fn_walked_fuel
  rw [walked_raw_succ]
  cases KayoProg.run (__kayo_body_walked th w l0 t) (runFuel kayo_walked_step __k) <;> rfl

theorem walked_dispatch (__k : Nat) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) :
    runFuel kayo_walked_step __k (.call_walked th w l0 t) = tagOutcome kayo_walkedOut.ret_walked (__kayo_fn_walked_fuel __k th w l0 t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [walked_raw_succ, walked_succ]

theorem walked_return_tag (__k : Nat) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) (__out : kayo_walkedOut)
    (__h : runFuel kayo_walked_step __k (.call_walked th w l0 t) = .ok __out) :
    ∃ __v : (Option Walk), __out = .ret_walked __v ∧ __kayo_fn_walked_fuel __k th w l0 t = .ok __v := by
  rw [walked_dispatch] at __h
  cases __r : __kayo_fn_walked_fuel __k th w l0 t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem walked_request_eval {ε : Type} (__k : Nat) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_walked (ε := ε) th w l0 t) (runFuel kayo_walked_step __k) =
      match __kayo_fn_walked_fuel __k th w l0 t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_walked KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, walked_dispatch]
  cases __kayo_fn_walked_fuel __k th w l0 t <;> rfl

theorem walked_request_run (__k : Nat) (th : Theory) (w : Walk) (l0 : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_walked (ε := Empty) th w l0 t) (runFuel kayo_walked_step __k) = __kayo_fn_walked_fuel __k th w l0 t := by
  unfold KayoProg.run
  rw [walked_request_eval]
  cases __kayo_fn_walked_fuel __k th w l0 t <;> rfl


theorem walked_all_zero (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    __kayo_fn_walked_all_fuel 0 th w ls ts = .timeout := rfl

theorem walked_all_raw_succ (__k : Nat) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    runFuel kayo_walked_step (__k + 1) (.call_walked_all th w ls ts) =
      tagOutcome kayo_walkedOut.ret_walked_all (KayoProg.run (__kayo_body_walked_all th w ls ts) (runFuel kayo_walked_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_walked_all th w ls ts) (runFuel kayo_walked_step __k) kayo_walkedOut.ret_walked_all

theorem walked_all_succ (__k : Nat) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    __kayo_fn_walked_all_fuel (__k + 1) th w ls ts = KayoProg.run (__kayo_body_walked_all th w ls ts) (runFuel kayo_walked_step __k) := by
  unfold __kayo_fn_walked_all_fuel
  rw [walked_all_raw_succ]
  cases KayoProg.run (__kayo_body_walked_all th w ls ts) (runFuel kayo_walked_step __k) <;> rfl

theorem walked_all_dispatch (__k : Nat) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    runFuel kayo_walked_step __k (.call_walked_all th w ls ts) = tagOutcome kayo_walkedOut.ret_walked_all (__kayo_fn_walked_all_fuel __k th w ls ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [walked_all_raw_succ, walked_all_succ]

theorem walked_all_return_tag (__k : Nat) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) (__out : kayo_walkedOut)
    (__h : runFuel kayo_walked_step __k (.call_walked_all th w ls ts) = .ok __out) :
    ∃ __v : (Option Walk), __out = .ret_walked_all __v ∧ __kayo_fn_walked_all_fuel __k th w ls ts = .ok __v := by
  rw [walked_all_dispatch] at __h
  cases __r : __kayo_fn_walked_all_fuel __k th w ls ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem walked_all_request_eval {ε : Type} (__k : Nat) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_walked_all (ε := ε) th w ls ts) (runFuel kayo_walked_step __k) =
      match __kayo_fn_walked_all_fuel __k th w ls ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_walked_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, walked_all_dispatch]
  cases __kayo_fn_walked_all_fuel __k th w ls ts <;> rfl

theorem walked_all_request_run (__k : Nat) (th : Theory) (w : Walk) (ls : (List KorePattern)) (ts : (List KorePattern)) :
    KayoProg.run (__kayo_req_walked_all (ε := Empty) th w ls ts) (runFuel kayo_walked_step __k) = __kayo_fn_walked_all_fuel __k th w ls ts := by
  unfold KayoProg.run
  rw [walked_all_request_eval]
  cases __kayo_fn_walked_all_fuel __k th w ls ts <;> rfl


theorem calls_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_fuel 0 th p = .timeout := rfl

theorem calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_step (__k + 1) (.call_calls th p) =
      tagOutcome kayo_callsOut.ret_calls (KayoProg.run (__kayo_body_calls th p) (runFuel kayo_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls th p) (runFuel kayo_calls_step __k) kayo_callsOut.ret_calls

theorem calls_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_fuel (__k + 1) th p = KayoProg.run (__kayo_body_calls th p) (runFuel kayo_calls_step __k) := by
  unfold __kayo_fn_calls_fuel
  rw [calls_raw_succ]
  cases KayoProg.run (__kayo_body_calls th p) (runFuel kayo_calls_step __k) <;> rfl

theorem calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_step __k (.call_calls th p) = tagOutcome kayo_callsOut.ret_calls (__kayo_fn_calls_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_raw_succ, calls_succ]

theorem calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_callsOut)
    (__h : runFuel kayo_calls_step __k (.call_calls th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls __v ∧ __kayo_fn_calls_fuel __k th p = .ok __v := by
  rw [calls_dispatch] at __h
  cases __r : __kayo_fn_calls_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls (ε := ε) th p) (runFuel kayo_calls_step __k) =
      match __kayo_fn_calls_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_dispatch]
  cases __kayo_fn_calls_fuel __k th p <;> rfl

theorem calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls (ε := Empty) th p) (runFuel kayo_calls_step __k) = __kayo_fn_calls_fuel __k th p := by
  unfold KayoProg.run
  rw [calls_request_eval]
  cases __kayo_fn_calls_fuel __k th p <;> rfl


end KayoSpec
