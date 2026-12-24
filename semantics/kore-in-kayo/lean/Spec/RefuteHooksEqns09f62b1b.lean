module
public import Spec.RefuteHooks

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hk_sort_ok_zero (ss : (List KoreSentence)) (s : KoreSort) :
    __kayo_fn_hk_sort_ok_fuel 0 ss s = .timeout := rfl

theorem hk_sort_ok_raw_succ (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    runFuel kayo_hk_sort_ok_step (__k + 1) (.call_hk_sort_ok ss s) =
      tagOutcome kayo_hk_sort_okOut.ret_hk_sort_ok (KayoProg.run (__kayo_body_hk_sort_ok ss s) (runFuel kayo_hk_sort_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hk_sort_ok ss s) (runFuel kayo_hk_sort_ok_step __k) kayo_hk_sort_okOut.ret_hk_sort_ok

theorem hk_sort_ok_succ (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    __kayo_fn_hk_sort_ok_fuel (__k + 1) ss s = KayoProg.run (__kayo_body_hk_sort_ok ss s) (runFuel kayo_hk_sort_ok_step __k) := by
  unfold __kayo_fn_hk_sort_ok_fuel
  rw [hk_sort_ok_raw_succ]
  cases KayoProg.run (__kayo_body_hk_sort_ok ss s) (runFuel kayo_hk_sort_ok_step __k) <;> rfl

theorem hk_sort_ok_dispatch (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    runFuel kayo_hk_sort_ok_step __k (.call_hk_sort_ok ss s) = tagOutcome kayo_hk_sort_okOut.ret_hk_sort_ok (__kayo_fn_hk_sort_ok_fuel __k ss s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hk_sort_ok_raw_succ, hk_sort_ok_succ]

theorem hk_sort_ok_return_tag (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) (__out : kayo_hk_sort_okOut)
    (__h : runFuel kayo_hk_sort_ok_step __k (.call_hk_sort_ok ss s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_hk_sort_ok __v ∧ __kayo_fn_hk_sort_ok_fuel __k ss s = .ok __v := by
  rw [hk_sort_ok_dispatch] at __h
  cases __r : __kayo_fn_hk_sort_ok_fuel __k ss s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hk_sort_ok_request_eval {ε : Type} (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_hk_sort_ok (ε := ε) ss s) (runFuel kayo_hk_sort_ok_step __k) =
      match __kayo_fn_hk_sort_ok_fuel __k ss s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hk_sort_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hk_sort_ok_dispatch]
  cases __kayo_fn_hk_sort_ok_fuel __k ss s <;> rfl

theorem hk_sort_ok_request_run (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    KayoProg.run (__kayo_req_hk_sort_ok (ε := Empty) ss s) (runFuel kayo_hk_sort_ok_step __k) = __kayo_fn_hk_sort_ok_fuel __k ss s := by
  unfold KayoProg.run
  rw [hk_sort_ok_request_eval]
  cases __kayo_fn_hk_sort_ok_fuel __k ss s <;> rfl


theorem hk_total_calls_zero (th : Theory) (mk : HkMarks) (p : KorePattern) :
    __kayo_fn_hk_total_calls_fuel 0 th mk p = .timeout := rfl

theorem hk_total_calls_raw_succ (__k : Nat) (th : Theory) (mk : HkMarks) (p : KorePattern) :
    runFuel kayo_hk_total_calls_step (__k + 1) (.call_hk_total_calls th mk p) =
      tagOutcome kayo_hk_total_callsOut.ret_hk_total_calls (KayoProg.run (__kayo_body_hk_total_calls th mk p) (runFuel kayo_hk_total_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hk_total_calls th mk p) (runFuel kayo_hk_total_calls_step __k) kayo_hk_total_callsOut.ret_hk_total_calls

theorem hk_total_calls_succ (__k : Nat) (th : Theory) (mk : HkMarks) (p : KorePattern) :
    __kayo_fn_hk_total_calls_fuel (__k + 1) th mk p = KayoProg.run (__kayo_body_hk_total_calls th mk p) (runFuel kayo_hk_total_calls_step __k) := by
  unfold __kayo_fn_hk_total_calls_fuel
  rw [hk_total_calls_raw_succ]
  cases KayoProg.run (__kayo_body_hk_total_calls th mk p) (runFuel kayo_hk_total_calls_step __k) <;> rfl

theorem hk_total_calls_dispatch (__k : Nat) (th : Theory) (mk : HkMarks) (p : KorePattern) :
    runFuel kayo_hk_total_calls_step __k (.call_hk_total_calls th mk p) = tagOutcome kayo_hk_total_callsOut.ret_hk_total_calls (__kayo_fn_hk_total_calls_fuel __k th mk p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hk_total_calls_raw_succ, hk_total_calls_succ]

theorem hk_total_calls_return_tag (__k : Nat) (th : Theory) (mk : HkMarks) (p : KorePattern) (__out : kayo_hk_total_callsOut)
    (__h : runFuel kayo_hk_total_calls_step __k (.call_hk_total_calls th mk p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_hk_total_calls __v ∧ __kayo_fn_hk_total_calls_fuel __k th mk p = .ok __v := by
  rw [hk_total_calls_dispatch] at __h
  cases __r : __kayo_fn_hk_total_calls_fuel __k th mk p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hk_total_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (mk : HkMarks) (p : KorePattern) :
    KayoProg.eval (__kayo_req_hk_total_calls (ε := ε) th mk p) (runFuel kayo_hk_total_calls_step __k) =
      match __kayo_fn_hk_total_calls_fuel __k th mk p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hk_total_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hk_total_calls_dispatch]
  cases __kayo_fn_hk_total_calls_fuel __k th mk p <;> rfl

theorem hk_total_calls_request_run (__k : Nat) (th : Theory) (mk : HkMarks) (p : KorePattern) :
    KayoProg.run (__kayo_req_hk_total_calls (ε := Empty) th mk p) (runFuel kayo_hk_total_calls_step __k) = __kayo_fn_hk_total_calls_fuel __k th mk p := by
  unfold KayoProg.run
  rw [hk_total_calls_request_eval]
  cases __kayo_fn_hk_total_calls_fuel __k th mk p <;> rfl


end KayoSpec
