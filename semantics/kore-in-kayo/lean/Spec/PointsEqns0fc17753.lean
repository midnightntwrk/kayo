module
public import Spec.Points

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem calls_symbol_zero (f : String) (p : KorePattern) :
    __kayo_fn_calls_symbol_fuel 0 f p = .timeout := rfl

theorem calls_symbol_raw_succ (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_calls_symbol_step (__k + 1) (.call_calls_symbol f p) =
      tagOutcome kayo_calls_symbolOut.ret_calls_symbol (KayoProg.run (__kayo_body_calls_symbol f p) (runFuel kayo_calls_symbol_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_symbol f p) (runFuel kayo_calls_symbol_step __k) kayo_calls_symbolOut.ret_calls_symbol

theorem calls_symbol_succ (__k : Nat) (f : String) (p : KorePattern) :
    __kayo_fn_calls_symbol_fuel (__k + 1) f p = KayoProg.run (__kayo_body_calls_symbol f p) (runFuel kayo_calls_symbol_step __k) := by
  unfold __kayo_fn_calls_symbol_fuel
  rw [calls_symbol_raw_succ]
  cases KayoProg.run (__kayo_body_calls_symbol f p) (runFuel kayo_calls_symbol_step __k) <;> rfl

theorem calls_symbol_dispatch (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_calls_symbol_step __k (.call_calls_symbol f p) = tagOutcome kayo_calls_symbolOut.ret_calls_symbol (__kayo_fn_calls_symbol_fuel __k f p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_symbol_raw_succ, calls_symbol_succ]

theorem calls_symbol_return_tag (__k : Nat) (f : String) (p : KorePattern) (__out : kayo_calls_symbolOut)
    (__h : runFuel kayo_calls_symbol_step __k (.call_calls_symbol f p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_symbol __v ∧ __kayo_fn_calls_symbol_fuel __k f p = .ok __v := by
  rw [calls_symbol_dispatch] at __h
  cases __r : __kayo_fn_calls_symbol_fuel __k f p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_symbol_request_eval {ε : Type} (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls_symbol (ε := ε) f p) (runFuel kayo_calls_symbol_step __k) =
      match __kayo_fn_calls_symbol_fuel __k f p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_symbol KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_symbol_dispatch]
  cases __kayo_fn_calls_symbol_fuel __k f p <;> rfl

theorem calls_symbol_request_run (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls_symbol (ε := Empty) f p) (runFuel kayo_calls_symbol_step __k) = __kayo_fn_calls_symbol_fuel __k f p := by
  unfold KayoProg.run
  rw [calls_symbol_request_eval]
  cases __kayo_fn_calls_symbol_fuel __k f p <;> rfl


end KayoSpec
