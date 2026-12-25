module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem joined_entries_zero (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) :
    __kayo_fn_joined_entries_fuel 0 env ss ts acc = .timeout := rfl

theorem joined_entries_raw_succ (__k : Nat) (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) :
    runFuel kayo_joined_entries_step (__k + 1) (.call_joined_entries env ss ts acc) =
      tagOutcome kayo_joined_entriesOut.ret_joined_entries (KayoProg.run (__kayo_body_joined_entries env ss ts acc) (runFuel kayo_joined_entries_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_joined_entries env ss ts acc) (runFuel kayo_joined_entries_step __k) kayo_joined_entriesOut.ret_joined_entries

theorem joined_entries_succ (__k : Nat) (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) :
    __kayo_fn_joined_entries_fuel (__k + 1) env ss ts acc = KayoProg.run (__kayo_body_joined_entries env ss ts acc) (runFuel kayo_joined_entries_step __k) := by
  unfold __kayo_fn_joined_entries_fuel
  rw [joined_entries_raw_succ]
  cases KayoProg.run (__kayo_body_joined_entries env ss ts acc) (runFuel kayo_joined_entries_step __k) <;> rfl

theorem joined_entries_dispatch (__k : Nat) (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) :
    runFuel kayo_joined_entries_step __k (.call_joined_entries env ss ts acc) = tagOutcome kayo_joined_entriesOut.ret_joined_entries (__kayo_fn_joined_entries_fuel __k env ss ts acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [joined_entries_raw_succ, joined_entries_succ]

theorem joined_entries_return_tag (__k : Nat) (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) (__out : kayo_joined_entriesOut)
    (__h : runFuel kayo_joined_entries_step __k (.call_joined_entries env ss ts acc) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (KayoMap String KType))), __out = .ret_joined_entries __v ∧ __kayo_fn_joined_entries_fuel __k env ss ts acc = .ok __v := by
  rw [joined_entries_dispatch] at __h
  cases __r : __kayo_fn_joined_entries_fuel __k env ss ts acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem joined_entries_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) :
    KayoProg.eval (__kayo_req_joined_entries (ε := ε) env ss ts acc) (runFuel kayo_joined_entries_step __k) =
      match __kayo_fn_joined_entries_fuel __k env ss ts acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_joined_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, joined_entries_dispatch]
  cases __kayo_fn_joined_entries_fuel __k env ss ts acc <;> rfl

theorem joined_entries_request_run (__k : Nat) (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) :
    KayoProg.run (__kayo_req_joined_entries (ε := Empty) env ss ts acc) (runFuel kayo_joined_entries_step __k) = __kayo_fn_joined_entries_fuel __k env ss ts acc := by
  unfold KayoProg.run
  rw [joined_entries_request_eval]
  cases __kayo_fn_joined_entries_fuel __k env ss ts acc <;> rfl


end KayoSpec
