module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem zip_fields_zero (names : (List String)) (ps : (List MPat)) :
    __kayo_fn_zip_fields_fuel 0 names ps = .timeout := rfl

theorem zip_fields_raw_succ (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    runFuel kayo_zip_fields_step (__k + 1) (.call_zip_fields names ps) =
      tagOutcome kayo_zip_fieldsOut.ret_zip_fields (KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) kayo_zip_fieldsOut.ret_zip_fields

theorem zip_fields_succ (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    __kayo_fn_zip_fields_fuel (__k + 1) names ps = KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) := by
  unfold __kayo_fn_zip_fields_fuel
  rw [zip_fields_raw_succ]
  cases KayoProg.run (__kayo_body_zip_fields names ps) (runFuel kayo_zip_fields_step __k) <;> rfl

theorem zip_fields_dispatch (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    runFuel kayo_zip_fields_step __k (.call_zip_fields names ps) = tagOutcome kayo_zip_fieldsOut.ret_zip_fields (__kayo_fn_zip_fields_fuel __k names ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [zip_fields_raw_succ, zip_fields_succ]

theorem zip_fields_return_tag (__k : Nat) (names : (List String)) (ps : (List MPat)) (__out : kayo_zip_fieldsOut)
    (__h : runFuel kayo_zip_fields_step __k (.call_zip_fields names ps) = .ok __out) :
    ∃ __v : (List (String × MPat)), __out = .ret_zip_fields __v ∧ __kayo_fn_zip_fields_fuel __k names ps = .ok __v := by
  rw [zip_fields_dispatch] at __h
  cases __r : __kayo_fn_zip_fields_fuel __k names ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem zip_fields_request_eval {ε : Type} (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    KayoProg.eval (__kayo_req_zip_fields (ε := ε) names ps) (runFuel kayo_zip_fields_step __k) =
      match __kayo_fn_zip_fields_fuel __k names ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_zip_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, zip_fields_dispatch]
  cases __kayo_fn_zip_fields_fuel __k names ps <;> rfl

theorem zip_fields_request_run (__k : Nat) (names : (List String)) (ps : (List MPat)) :
    KayoProg.run (__kayo_req_zip_fields (ε := Empty) names ps) (runFuel kayo_zip_fields_step __k) = __kayo_fn_zip_fields_fuel __k names ps := by
  unfold KayoProg.run
  rw [zip_fields_request_eval]
  cases __kayo_fn_zip_fields_fuel __k names ps <;> rfl


theorem v2_exec_names_zero (item : KTopItem) :
    __kayo_fn_v2_exec_names_fuel 0 item = .timeout := rfl

theorem v2_exec_names_raw_succ (__k : Nat) (item : KTopItem) :
    runFuel kayo_v2_exec_names_step (__k + 1) (.call_v2_exec_names item) =
      tagOutcome kayo_v2_exec_namesOut.ret_v2_exec_names (KayoProg.run (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k) kayo_v2_exec_namesOut.ret_v2_exec_names

theorem v2_exec_names_succ (__k : Nat) (item : KTopItem) :
    __kayo_fn_v2_exec_names_fuel (__k + 1) item = KayoProg.run (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k) := by
  unfold __kayo_fn_v2_exec_names_fuel
  rw [v2_exec_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k) <;> rfl

theorem v2_exec_names_dispatch (__k : Nat) (item : KTopItem) :
    runFuel kayo_v2_exec_names_step __k (.call_v2_exec_names item) = tagOutcome kayo_v2_exec_namesOut.ret_v2_exec_names (__kayo_fn_v2_exec_names_fuel __k item) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_exec_names_raw_succ, v2_exec_names_succ]

theorem v2_exec_names_return_tag (__k : Nat) (item : KTopItem) (__out : kayo_v2_exec_namesOut)
    (__h : runFuel kayo_v2_exec_names_step __k (.call_v2_exec_names item) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_exec_names __v ∧ __kayo_fn_v2_exec_names_fuel __k item = .ok __v := by
  rw [v2_exec_names_dispatch] at __h
  cases __r : __kayo_fn_v2_exec_names_fuel __k item <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_exec_names_request_eval {ε : Type} (__k : Nat) (item : KTopItem) :
    KayoProg.eval (__kayo_req_v2_exec_names (ε := ε) item) (runFuel kayo_v2_exec_names_step __k) =
      match __kayo_fn_v2_exec_names_fuel __k item with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_exec_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_exec_names_dispatch]
  cases __kayo_fn_v2_exec_names_fuel __k item <;> rfl

theorem v2_exec_names_request_run (__k : Nat) (item : KTopItem) :
    KayoProg.run (__kayo_req_v2_exec_names (ε := Empty) item) (runFuel kayo_v2_exec_names_step __k) = __kayo_fn_v2_exec_names_fuel __k item := by
  unfold KayoProg.run
  rw [v2_exec_names_request_eval]
  cases __kayo_fn_v2_exec_names_fuel __k item <;> rfl


end KayoSpec
