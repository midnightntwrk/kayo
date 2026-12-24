module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_fact_eqs_zero (kb : RfKb) (depth : Int) (p : KorePattern) :
    __kayo_fn_rf_fact_eqs_fuel 0 kb depth p = .timeout := rfl

theorem rf_fact_eqs_raw_succ (__k : Nat) (kb : RfKb) (depth : Int) (p : KorePattern) :
    runFuel kayo_rf_fact_eqs_step (__k + 1) (.call_rf_fact_eqs kb depth p) =
      tagOutcome kayo_rf_fact_eqsOut.ret_rf_fact_eqs (KayoProg.run (__kayo_body_rf_fact_eqs kb depth p) (runFuel kayo_rf_fact_eqs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_fact_eqs kb depth p) (runFuel kayo_rf_fact_eqs_step __k) kayo_rf_fact_eqsOut.ret_rf_fact_eqs

theorem rf_fact_eqs_succ (__k : Nat) (kb : RfKb) (depth : Int) (p : KorePattern) :
    __kayo_fn_rf_fact_eqs_fuel (__k + 1) kb depth p = KayoProg.run (__kayo_body_rf_fact_eqs kb depth p) (runFuel kayo_rf_fact_eqs_step __k) := by
  unfold __kayo_fn_rf_fact_eqs_fuel
  rw [rf_fact_eqs_raw_succ]
  cases KayoProg.run (__kayo_body_rf_fact_eqs kb depth p) (runFuel kayo_rf_fact_eqs_step __k) <;> rfl

theorem rf_fact_eqs_dispatch (__k : Nat) (kb : RfKb) (depth : Int) (p : KorePattern) :
    runFuel kayo_rf_fact_eqs_step __k (.call_rf_fact_eqs kb depth p) = tagOutcome kayo_rf_fact_eqsOut.ret_rf_fact_eqs (__kayo_fn_rf_fact_eqs_fuel __k kb depth p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_fact_eqs_raw_succ, rf_fact_eqs_succ]

theorem rf_fact_eqs_return_tag (__k : Nat) (kb : RfKb) (depth : Int) (p : KorePattern) (__out : kayo_rf_fact_eqsOut)
    (__h : runFuel kayo_rf_fact_eqs_step __k (.call_rf_fact_eqs kb depth p) = .ok __out) :
    ∃ __v : (List (KorePattern × KorePattern)), __out = .ret_rf_fact_eqs __v ∧ __kayo_fn_rf_fact_eqs_fuel __k kb depth p = .ok __v := by
  rw [rf_fact_eqs_dispatch] at __h
  cases __r : __kayo_fn_rf_fact_eqs_fuel __k kb depth p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_fact_eqs_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (depth : Int) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_fact_eqs (ε := ε) kb depth p) (runFuel kayo_rf_fact_eqs_step __k) =
      match __kayo_fn_rf_fact_eqs_fuel __k kb depth p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_fact_eqs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_fact_eqs_dispatch]
  cases __kayo_fn_rf_fact_eqs_fuel __k kb depth p <;> rfl

theorem rf_fact_eqs_request_run (__k : Nat) (kb : RfKb) (depth : Int) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_fact_eqs (ε := Empty) kb depth p) (runFuel kayo_rf_fact_eqs_step __k) = __kayo_fn_rf_fact_eqs_fuel __k kb depth p := by
  unfold KayoProg.run
  rw [rf_fact_eqs_request_eval]
  cases __kayo_fn_rf_fact_eqs_fuel __k kb depth p <;> rfl


theorem rf_inhabited_zero (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_inhabited_fuel 0 kb p = .timeout := rfl

theorem rf_inhabited_raw_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_inhabited_step (__k + 1) (.call_rf_inhabited kb p) =
      tagOutcome kayo_rf_inhabitedOut.ret_rf_inhabited (KayoProg.run (__kayo_body_rf_inhabited kb p) (runFuel kayo_rf_inhabited_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_inhabited kb p) (runFuel kayo_rf_inhabited_step __k) kayo_rf_inhabitedOut.ret_rf_inhabited

theorem rf_inhabited_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_inhabited_fuel (__k + 1) kb p = KayoProg.run (__kayo_body_rf_inhabited kb p) (runFuel kayo_rf_inhabited_step __k) := by
  unfold __kayo_fn_rf_inhabited_fuel
  rw [rf_inhabited_raw_succ]
  cases KayoProg.run (__kayo_body_rf_inhabited kb p) (runFuel kayo_rf_inhabited_step __k) <;> rfl

theorem rf_inhabited_dispatch (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_inhabited_step __k (.call_rf_inhabited kb p) = tagOutcome kayo_rf_inhabitedOut.ret_rf_inhabited (__kayo_fn_rf_inhabited_fuel __k kb p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_inhabited_raw_succ, rf_inhabited_succ]

theorem rf_inhabited_return_tag (__k : Nat) (kb : RfKb) (p : KorePattern) (__out : kayo_rf_inhabitedOut)
    (__h : runFuel kayo_rf_inhabited_step __k (.call_rf_inhabited kb p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_inhabited __v ∧ __kayo_fn_rf_inhabited_fuel __k kb p = .ok __v := by
  rw [rf_inhabited_dispatch] at __h
  cases __r : __kayo_fn_rf_inhabited_fuel __k kb p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_inhabited_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_inhabited (ε := ε) kb p) (runFuel kayo_rf_inhabited_step __k) =
      match __kayo_fn_rf_inhabited_fuel __k kb p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_inhabited KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_inhabited_dispatch]
  cases __kayo_fn_rf_inhabited_fuel __k kb p <;> rfl

theorem rf_inhabited_request_run (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_inhabited (ε := Empty) kb p) (runFuel kayo_rf_inhabited_step __k) = __kayo_fn_rf_inhabited_fuel __k kb p := by
  unfold KayoProg.run
  rw [rf_inhabited_request_eval]
  cases __kayo_fn_rf_inhabited_fuel __k kb p <;> rfl


theorem rf_sort_ok_zero (ss : (List KoreSentence)) (s : KoreSort) :
    __kayo_fn_rf_sort_ok_fuel 0 ss s = .timeout := rfl

theorem rf_sort_ok_raw_succ (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    runFuel kayo_rf_sort_ok_step (__k + 1) (.call_rf_sort_ok ss s) =
      tagOutcome kayo_rf_sort_okOut.ret_rf_sort_ok (KayoProg.run (__kayo_body_rf_sort_ok ss s) (runFuel kayo_rf_sort_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_sort_ok ss s) (runFuel kayo_rf_sort_ok_step __k) kayo_rf_sort_okOut.ret_rf_sort_ok

theorem rf_sort_ok_succ (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    __kayo_fn_rf_sort_ok_fuel (__k + 1) ss s = KayoProg.run (__kayo_body_rf_sort_ok ss s) (runFuel kayo_rf_sort_ok_step __k) := by
  unfold __kayo_fn_rf_sort_ok_fuel
  rw [rf_sort_ok_raw_succ]
  cases KayoProg.run (__kayo_body_rf_sort_ok ss s) (runFuel kayo_rf_sort_ok_step __k) <;> rfl

theorem rf_sort_ok_dispatch (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    runFuel kayo_rf_sort_ok_step __k (.call_rf_sort_ok ss s) = tagOutcome kayo_rf_sort_okOut.ret_rf_sort_ok (__kayo_fn_rf_sort_ok_fuel __k ss s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_sort_ok_raw_succ, rf_sort_ok_succ]

theorem rf_sort_ok_return_tag (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) (__out : kayo_rf_sort_okOut)
    (__h : runFuel kayo_rf_sort_ok_step __k (.call_rf_sort_ok ss s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_sort_ok __v ∧ __kayo_fn_rf_sort_ok_fuel __k ss s = .ok __v := by
  rw [rf_sort_ok_dispatch] at __h
  cases __r : __kayo_fn_rf_sort_ok_fuel __k ss s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_sort_ok_request_eval {ε : Type} (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_rf_sort_ok (ε := ε) ss s) (runFuel kayo_rf_sort_ok_step __k) =
      match __kayo_fn_rf_sort_ok_fuel __k ss s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_sort_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_sort_ok_dispatch]
  cases __kayo_fn_rf_sort_ok_fuel __k ss s <;> rfl

theorem rf_sort_ok_request_run (__k : Nat) (ss : (List KoreSentence)) (s : KoreSort) :
    KayoProg.run (__kayo_req_rf_sort_ok (ε := Empty) ss s) (runFuel kayo_rf_sort_ok_step __k) = __kayo_fn_rf_sort_ok_fuel __k ss s := by
  unfold KayoProg.run
  rw [rf_sort_ok_request_eval]
  cases __kayo_fn_rf_sort_ok_fuel __k ss s <;> rfl


end KayoSpec
