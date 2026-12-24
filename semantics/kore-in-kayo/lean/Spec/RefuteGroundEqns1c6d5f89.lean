module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_slim_zero (p : KorePattern) :
    __kayo_fn_gk_slim_fuel 0 p = .timeout := rfl

theorem gk_slim_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_slim_step (__k + 1) (.call_gk_slim p) =
      tagOutcome kayo_gk_slimOut.ret_gk_slim (KayoProg.run (__kayo_body_gk_slim p) (runFuel kayo_gk_slim_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_slim p) (runFuel kayo_gk_slim_step __k) kayo_gk_slimOut.ret_gk_slim

theorem gk_slim_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_gk_slim_fuel (__k + 1) p = KayoProg.run (__kayo_body_gk_slim p) (runFuel kayo_gk_slim_step __k) := by
  unfold __kayo_fn_gk_slim_fuel
  rw [gk_slim_raw_succ]
  cases KayoProg.run (__kayo_body_gk_slim p) (runFuel kayo_gk_slim_step __k) <;> rfl

theorem gk_slim_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_slim_step __k (.call_gk_slim p) = tagOutcome kayo_gk_slimOut.ret_gk_slim (__kayo_fn_gk_slim_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_slim_raw_succ, gk_slim_succ]

theorem gk_slim_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_gk_slimOut)
    (__h : runFuel kayo_gk_slim_step __k (.call_gk_slim p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_gk_slim __v ∧ __kayo_fn_gk_slim_fuel __k p = .ok __v := by
  rw [gk_slim_dispatch] at __h
  cases __r : __kayo_fn_gk_slim_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_slim_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_slim (ε := ε) p) (runFuel kayo_gk_slim_step __k) =
      match __kayo_fn_gk_slim_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_slim KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_slim_dispatch]
  cases __kayo_fn_gk_slim_fuel __k p <;> rfl

theorem gk_slim_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_slim (ε := Empty) p) (runFuel kayo_gk_slim_step __k) = __kayo_fn_gk_slim_fuel __k p := by
  unfold KayoProg.run
  rw [gk_slim_request_eval]
  cases __kayo_fn_gk_slim_fuel __k p <;> rfl


theorem gk_no_sets_zero (p : KorePattern) :
    __kayo_fn_gk_no_sets_fuel 0 p = .timeout := rfl

theorem gk_no_sets_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_no_sets_step (__k + 1) (.call_gk_no_sets p) =
      tagOutcome kayo_gk_no_setsOut.ret_gk_no_sets (KayoProg.run (__kayo_body_gk_no_sets p) (runFuel kayo_gk_no_sets_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_no_sets p) (runFuel kayo_gk_no_sets_step __k) kayo_gk_no_setsOut.ret_gk_no_sets

theorem gk_no_sets_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_gk_no_sets_fuel (__k + 1) p = KayoProg.run (__kayo_body_gk_no_sets p) (runFuel kayo_gk_no_sets_step __k) := by
  unfold __kayo_fn_gk_no_sets_fuel
  rw [gk_no_sets_raw_succ]
  cases KayoProg.run (__kayo_body_gk_no_sets p) (runFuel kayo_gk_no_sets_step __k) <;> rfl

theorem gk_no_sets_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_no_sets_step __k (.call_gk_no_sets p) = tagOutcome kayo_gk_no_setsOut.ret_gk_no_sets (__kayo_fn_gk_no_sets_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_no_sets_raw_succ, gk_no_sets_succ]

theorem gk_no_sets_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_gk_no_setsOut)
    (__h : runFuel kayo_gk_no_sets_step __k (.call_gk_no_sets p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_gk_no_sets __v ∧ __kayo_fn_gk_no_sets_fuel __k p = .ok __v := by
  rw [gk_no_sets_dispatch] at __h
  cases __r : __kayo_fn_gk_no_sets_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_no_sets_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_no_sets (ε := ε) p) (runFuel kayo_gk_no_sets_step __k) =
      match __kayo_fn_gk_no_sets_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_no_sets KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_no_sets_dispatch]
  cases __kayo_fn_gk_no_sets_fuel __k p <;> rfl

theorem gk_no_sets_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_no_sets (ε := Empty) p) (runFuel kayo_gk_no_sets_step __k) = __kayo_fn_gk_no_sets_fuel __k p := by
  unfold KayoProg.run
  rw [gk_no_sets_request_eval]
  cases __kayo_fn_gk_no_sets_fuel __k p <;> rfl


theorem gk_var_list_zero (bound : (List String)) (p : KorePattern) :
    __kayo_fn_gk_var_list_fuel 0 bound p = .timeout := rfl

theorem gk_var_list_raw_succ (__k : Nat) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_gk_var_list_step (__k + 1) (.call_gk_var_list bound p) =
      tagOutcome kayo_gk_var_listOut.ret_gk_var_list (KayoProg.run (__kayo_body_gk_var_list bound p) (runFuel kayo_gk_var_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_var_list bound p) (runFuel kayo_gk_var_list_step __k) kayo_gk_var_listOut.ret_gk_var_list

theorem gk_var_list_succ (__k : Nat) (bound : (List String)) (p : KorePattern) :
    __kayo_fn_gk_var_list_fuel (__k + 1) bound p = KayoProg.run (__kayo_body_gk_var_list bound p) (runFuel kayo_gk_var_list_step __k) := by
  unfold __kayo_fn_gk_var_list_fuel
  rw [gk_var_list_raw_succ]
  cases KayoProg.run (__kayo_body_gk_var_list bound p) (runFuel kayo_gk_var_list_step __k) <;> rfl

theorem gk_var_list_dispatch (__k : Nat) (bound : (List String)) (p : KorePattern) :
    runFuel kayo_gk_var_list_step __k (.call_gk_var_list bound p) = tagOutcome kayo_gk_var_listOut.ret_gk_var_list (__kayo_fn_gk_var_list_fuel __k bound p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_var_list_raw_succ, gk_var_list_succ]

theorem gk_var_list_return_tag (__k : Nat) (bound : (List String)) (p : KorePattern) (__out : kayo_gk_var_listOut)
    (__h : runFuel kayo_gk_var_list_step __k (.call_gk_var_list bound p) = .ok __out) :
    ∃ __v : (List (String × KoreSort)), __out = .ret_gk_var_list __v ∧ __kayo_fn_gk_var_list_fuel __k bound p = .ok __v := by
  rw [gk_var_list_dispatch] at __h
  cases __r : __kayo_fn_gk_var_list_fuel __k bound p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_var_list_request_eval {ε : Type} (__k : Nat) (bound : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_var_list (ε := ε) bound p) (runFuel kayo_gk_var_list_step __k) =
      match __kayo_fn_gk_var_list_fuel __k bound p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_var_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_var_list_dispatch]
  cases __kayo_fn_gk_var_list_fuel __k bound p <;> rfl

theorem gk_var_list_request_run (__k : Nat) (bound : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_var_list (ε := Empty) bound p) (runFuel kayo_gk_var_list_step __k) = __kayo_fn_gk_var_list_fuel __k bound p := by
  unfold KayoProg.run
  rw [gk_var_list_request_eval]
  cases __kayo_fn_gk_var_list_fuel __k bound p <;> rfl


end KayoSpec
