module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem visible_types_zero (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel 0 ts env = .timeout := rfl

theorem visible_types_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_types_step (__k + 1) (.call_visible_types ts env) =
      tagOutcome kayo_visible_typesOut.ret_visible_types (KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) kayo_visible_typesOut.ret_visible_types

theorem visible_types_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    __kayo_fn_visible_types_fuel (__k + 1) ts env = KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) := by
  unfold __kayo_fn_visible_types_fuel
  rw [visible_types_raw_succ]
  cases KayoProg.run (__kayo_body_visible_types ts env) (runFuel kayo_visible_types_step __k) <;> rfl

theorem visible_types_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    runFuel kayo_visible_types_step __k (.call_visible_types ts env) = tagOutcome kayo_visible_typesOut.ret_visible_types (__kayo_fn_visible_types_fuel __k ts env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visible_types_raw_succ, visible_types_succ]

theorem visible_types_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (__out : kayo_visible_typesOut)
    (__h : runFuel kayo_visible_types_step __k (.call_visible_types ts env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_visible_types __v ∧ __kayo_fn_visible_types_fuel __k ts env = .ok __v := by
  rw [visible_types_dispatch] at __h
  cases __r : __kayo_fn_visible_types_fuel __k ts env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visible_types_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_visible_types (ε := ε) ts env) (runFuel kayo_visible_types_step __k) =
      match __kayo_fn_visible_types_fuel __k ts env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visible_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visible_types_dispatch]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl

theorem visible_types_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_visible_types (ε := Empty) ts env) (runFuel kayo_visible_types_step __k) = __kayo_fn_visible_types_fuel __k ts env := by
  unfold KayoProg.run
  rw [visible_types_request_eval]
  cases __kayo_fn_visible_types_fuel __k ts env <;> rfl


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


end KayoSpec
