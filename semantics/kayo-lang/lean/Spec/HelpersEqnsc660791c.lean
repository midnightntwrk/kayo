module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem parse_float_lit_val_zero (text : String) :
    __kayo_fn_parse_float_lit_val_fuel 0 text = .timeout := rfl

theorem parse_float_lit_val_raw_succ (__k : Nat) (text : String) :
    runFuel kayo_parse_float_lit_val_step (__k + 1) (.call_parse_float_lit_val text) =
      tagOutcome kayo_parse_float_lit_valOut.ret_parse_float_lit_val (KayoProg.run (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k) kayo_parse_float_lit_valOut.ret_parse_float_lit_val

theorem parse_float_lit_val_succ (__k : Nat) (text : String) :
    __kayo_fn_parse_float_lit_val_fuel (__k + 1) text = KayoProg.run (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k) := by
  unfold __kayo_fn_parse_float_lit_val_fuel
  rw [parse_float_lit_val_raw_succ]
  cases KayoProg.run (__kayo_body_parse_float_lit_val text) (runFuel kayo_parse_float_lit_val_step __k) <;> rfl

theorem parse_float_lit_val_dispatch (__k : Nat) (text : String) :
    runFuel kayo_parse_float_lit_val_step __k (.call_parse_float_lit_val text) = tagOutcome kayo_parse_float_lit_valOut.ret_parse_float_lit_val (__kayo_fn_parse_float_lit_val_fuel __k text) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_float_lit_val_raw_succ, parse_float_lit_val_succ]

theorem parse_float_lit_val_return_tag (__k : Nat) (text : String) (__out : kayo_parse_float_lit_valOut)
    (__h : runFuel kayo_parse_float_lit_val_step __k (.call_parse_float_lit_val text) = .ok __out) :
    ∃ __v : KVal, __out = .ret_parse_float_lit_val __v ∧ __kayo_fn_parse_float_lit_val_fuel __k text = .ok __v := by
  rw [parse_float_lit_val_dispatch] at __h
  cases __r : __kayo_fn_parse_float_lit_val_fuel __k text <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_float_lit_val_request_eval {ε : Type} (__k : Nat) (text : String) :
    KayoProg.eval (__kayo_req_parse_float_lit_val (ε := ε) text) (runFuel kayo_parse_float_lit_val_step __k) =
      match __kayo_fn_parse_float_lit_val_fuel __k text with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_float_lit_val KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_float_lit_val_dispatch]
  cases __kayo_fn_parse_float_lit_val_fuel __k text <;> rfl

theorem parse_float_lit_val_request_run (__k : Nat) (text : String) :
    KayoProg.run (__kayo_req_parse_float_lit_val (ε := Empty) text) (runFuel kayo_parse_float_lit_val_step __k) = __kayo_fn_parse_float_lit_val_fuel __k text := by
  unfold KayoProg.run
  rw [parse_float_lit_val_request_eval]
  cases __kayo_fn_parse_float_lit_val_fuel __k text <;> rfl


end KayoSpec
