module
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_free_literal_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_free_literal_fuel 0 th p = .timeout := rfl

theorem holds_free_literal_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_free_literal_step (__k + 1) (.call_holds_free_literal th p) =
      tagOutcome kayo_holds_free_literalOut.ret_holds_free_literal (KayoProg.run (__kayo_body_holds_free_literal th p) (runFuel kayo_holds_free_literal_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_free_literal th p) (runFuel kayo_holds_free_literal_step __k) kayo_holds_free_literalOut.ret_holds_free_literal

theorem holds_free_literal_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_free_literal_fuel (__k + 1) th p = KayoProg.run (__kayo_body_holds_free_literal th p) (runFuel kayo_holds_free_literal_step __k) := by
  unfold __kayo_fn_holds_free_literal_fuel
  rw [holds_free_literal_raw_succ]
  cases KayoProg.run (__kayo_body_holds_free_literal th p) (runFuel kayo_holds_free_literal_step __k) <;> rfl

theorem holds_free_literal_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_free_literal_step __k (.call_holds_free_literal th p) = tagOutcome kayo_holds_free_literalOut.ret_holds_free_literal (__kayo_fn_holds_free_literal_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_free_literal_raw_succ, holds_free_literal_succ]

theorem holds_free_literal_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_holds_free_literalOut)
    (__h : runFuel kayo_holds_free_literal_step __k (.call_holds_free_literal th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_free_literal __v ∧ __kayo_fn_holds_free_literal_fuel __k th p = .ok __v := by
  rw [holds_free_literal_dispatch] at __h
  cases __r : __kayo_fn_holds_free_literal_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_free_literal_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_free_literal (ε := ε) th p) (runFuel kayo_holds_free_literal_step __k) =
      match __kayo_fn_holds_free_literal_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_free_literal KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_free_literal_dispatch]
  cases __kayo_fn_holds_free_literal_fuel __k th p <;> rfl

theorem holds_free_literal_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_free_literal (ε := Empty) th p) (runFuel kayo_holds_free_literal_step __k) = __kayo_fn_holds_free_literal_fuel __k th p := by
  unfold KayoProg.run
  rw [holds_free_literal_request_eval]
  cases __kayo_fn_holds_free_literal_fuel __k th p <;> rfl


theorem unwritten_sorts_zero (th : Theory) (p : KorePattern) (acc : (List KoreSort)) :
    __kayo_fn_unwritten_sorts_fuel 0 th p acc = .timeout := rfl

theorem unwritten_sorts_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KoreSort)) :
    runFuel kayo_unwritten_sorts_step (__k + 1) (.call_unwritten_sorts th p acc) =
      tagOutcome kayo_unwritten_sortsOut.ret_unwritten_sorts (KayoProg.run (__kayo_body_unwritten_sorts th p acc) (runFuel kayo_unwritten_sorts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unwritten_sorts th p acc) (runFuel kayo_unwritten_sorts_step __k) kayo_unwritten_sortsOut.ret_unwritten_sorts

theorem unwritten_sorts_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KoreSort)) :
    __kayo_fn_unwritten_sorts_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_unwritten_sorts th p acc) (runFuel kayo_unwritten_sorts_step __k) := by
  unfold __kayo_fn_unwritten_sorts_fuel
  rw [unwritten_sorts_raw_succ]
  cases KayoProg.run (__kayo_body_unwritten_sorts th p acc) (runFuel kayo_unwritten_sorts_step __k) <;> rfl

theorem unwritten_sorts_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KoreSort)) :
    runFuel kayo_unwritten_sorts_step __k (.call_unwritten_sorts th p acc) = tagOutcome kayo_unwritten_sortsOut.ret_unwritten_sorts (__kayo_fn_unwritten_sorts_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unwritten_sorts_raw_succ, unwritten_sorts_succ]

theorem unwritten_sorts_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KoreSort)) (__out : kayo_unwritten_sortsOut)
    (__h : runFuel kayo_unwritten_sorts_step __k (.call_unwritten_sorts th p acc) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_unwritten_sorts __v ∧ __kayo_fn_unwritten_sorts_fuel __k th p acc = .ok __v := by
  rw [unwritten_sorts_dispatch] at __h
  cases __r : __kayo_fn_unwritten_sorts_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unwritten_sorts_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KoreSort)) :
    KayoProg.eval (__kayo_req_unwritten_sorts (ε := ε) th p acc) (runFuel kayo_unwritten_sorts_step __k) =
      match __kayo_fn_unwritten_sorts_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unwritten_sorts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unwritten_sorts_dispatch]
  cases __kayo_fn_unwritten_sorts_fuel __k th p acc <;> rfl

theorem unwritten_sorts_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KoreSort)) :
    KayoProg.run (__kayo_req_unwritten_sorts (ε := Empty) th p acc) (runFuel kayo_unwritten_sorts_step __k) = __kayo_fn_unwritten_sorts_fuel __k th p acc := by
  unfold KayoProg.run
  rw [unwritten_sorts_request_eval]
  cases __kayo_fn_unwritten_sorts_fuel __k th p acc <;> rfl


end KayoSpec
