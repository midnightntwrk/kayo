module
public import Spec.BuiltinsJson

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem json_quoted_zero (cs : (List Int)) (i : Int) (place : Int) :
    __kayo_fn_json_quoted_fuel 0 cs i place = .timeout := rfl

theorem json_quoted_raw_succ (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    runFuel kayo_json_quoted_step (__k + 1) (.call_json_quoted cs i place) =
      tagOutcome kayo_json_quotedOut.ret_json_quoted (KayoProg.run (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k) kayo_json_quotedOut.ret_json_quoted

theorem json_quoted_succ (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    __kayo_fn_json_quoted_fuel (__k + 1) cs i place = KayoProg.run (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k) := by
  unfold __kayo_fn_json_quoted_fuel
  rw [json_quoted_raw_succ]
  cases KayoProg.run (__kayo_body_json_quoted cs i place) (runFuel kayo_json_quoted_step __k) <;> rfl

theorem json_quoted_dispatch (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    runFuel kayo_json_quoted_step __k (.call_json_quoted cs i place) = tagOutcome kayo_json_quotedOut.ret_json_quoted (__kayo_fn_json_quoted_fuel __k cs i place) := by
  cases __k with
  | zero => rfl
  | succ k => rw [json_quoted_raw_succ, json_quoted_succ]

theorem json_quoted_return_tag (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) (__out : kayo_json_quotedOut)
    (__h : runFuel kayo_json_quoted_step __k (.call_json_quoted cs i place) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_json_quoted __v ∧ __kayo_fn_json_quoted_fuel __k cs i place = .ok __v := by
  rw [json_quoted_dispatch] at __h
  cases __r : __kayo_fn_json_quoted_fuel __k cs i place <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem json_quoted_request_eval {ε : Type} (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    KayoProg.eval (__kayo_req_json_quoted (ε := ε) cs i place) (runFuel kayo_json_quoted_step __k) =
      match __kayo_fn_json_quoted_fuel __k cs i place with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_json_quoted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, json_quoted_dispatch]
  cases __kayo_fn_json_quoted_fuel __k cs i place <;> rfl

theorem json_quoted_request_run (__k : Nat) (cs : (List Int)) (i : Int) (place : Int) :
    KayoProg.run (__kayo_req_json_quoted (ε := Empty) cs i place) (runFuel kayo_json_quoted_step __k) = __kayo_fn_json_quoted_fuel __k cs i place := by
  unfold KayoProg.run
  rw [json_quoted_request_eval]
  cases __kayo_fn_json_quoted_fuel __k cs i place <;> rfl


end KayoSpec
