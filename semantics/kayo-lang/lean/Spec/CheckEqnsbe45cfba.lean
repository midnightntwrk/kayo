module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem conflicting_type_zero (t : KType) :
    __kayo_fn_conflicting_type_fuel 0 t = .timeout := rfl

theorem conflicting_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step (__k + 1) (.call_conflicting_type t) =
      tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) kayo_conflicting_typeOut.ret_conflicting_type

theorem conflicting_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_conflicting_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) := by
  unfold __kayo_fn_conflicting_type_fuel
  rw [conflicting_type_raw_succ]
  cases KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) <;> rfl

theorem conflicting_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (__kayo_fn_conflicting_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [conflicting_type_raw_succ, conflicting_type_succ]

theorem conflicting_type_return_tag (__k : Nat) (t : KType) (__out : kayo_conflicting_typeOut)
    (__h : runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_conflicting_type __v ∧ __kayo_fn_conflicting_type_fuel __k t = .ok __v := by
  rw [conflicting_type_dispatch] at __h
  cases __r : __kayo_fn_conflicting_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem conflicting_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_conflicting_type (ε := ε) t) (runFuel kayo_conflicting_type_step __k) =
      match __kayo_fn_conflicting_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_conflicting_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, conflicting_type_dispatch]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl

theorem conflicting_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_conflicting_type (ε := Empty) t) (runFuel kayo_conflicting_type_step __k) = __kayo_fn_conflicting_type_fuel __k t := by
  unfold KayoProg.run
  rw [conflicting_type_request_eval]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl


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


theorem collect_token_group_types_zero (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    __kayo_fn_collect_token_group_types_fuel 0 g decls visiting acc = .timeout := rfl

theorem collect_token_group_types_raw_succ (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    runFuel kayo_collect_token_group_types_step (__k + 1) (.call_collect_token_group_types g decls visiting acc) =
      tagOutcome kayo_collect_token_group_typesOut.ret_collect_token_group_types (KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) kayo_collect_token_group_typesOut.ret_collect_token_group_types

theorem collect_token_group_types_succ (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    __kayo_fn_collect_token_group_types_fuel (__k + 1) g decls visiting acc = KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) := by
  unfold __kayo_fn_collect_token_group_types_fuel
  rw [collect_token_group_types_raw_succ]
  cases KayoProg.run (__kayo_body_collect_token_group_types g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) <;> rfl

theorem collect_token_group_types_dispatch (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    runFuel kayo_collect_token_group_types_step __k (.call_collect_token_group_types g decls visiting acc) = tagOutcome kayo_collect_token_group_typesOut.ret_collect_token_group_types (__kayo_fn_collect_token_group_types_fuel __k g decls visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_token_group_types_raw_succ, collect_token_group_types_succ]

theorem collect_token_group_types_return_tag (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) (__out : kayo_collect_token_group_typesOut)
    (__h : runFuel kayo_collect_token_group_types_step __k (.call_collect_token_group_types g decls visiting acc) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_collect_token_group_types __v ∧ __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc = .ok __v := by
  rw [collect_token_group_types_dispatch] at __h
  cases __r : __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_token_group_types_request_eval {ε : Type} (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_collect_token_group_types (ε := ε) g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) =
      match __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_token_group_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_token_group_types_dispatch]
  cases __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rfl

theorem collect_token_group_types_request_run (__k : Nat) (g : String) (decls : (KayoMap String (List KTokenDecl))) (visiting : (KayoSet String)) (acc : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_collect_token_group_types (ε := Empty) g decls visiting acc) (runFuel kayo_collect_token_group_types_step __k) = __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc := by
  unfold KayoProg.run
  rw [collect_token_group_types_request_eval]
  cases __kayo_fn_collect_token_group_types_fuel __k g decls visiting acc <;> rfl


end KayoSpec
