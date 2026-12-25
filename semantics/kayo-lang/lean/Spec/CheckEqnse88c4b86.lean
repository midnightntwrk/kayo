module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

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


theorem v2_normal_type_zero (t : KType) :
    __kayo_fn_v2_normal_type_fuel 0 t = .timeout := rfl

theorem v2_normal_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_normal_type_step (__k + 1) (.call_v2_normal_type t) =
      tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_type (KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) kayo_v2_normal_typeOut.ret_v2_normal_type

theorem v2_normal_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_normal_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) := by
  unfold __kayo_fn_v2_normal_type_fuel
  rw [v2_normal_type_raw_succ]
  cases KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) <;> rfl

theorem v2_normal_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_normal_type_step __k (.call_v2_normal_type t) = tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_type (__kayo_fn_v2_normal_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_normal_type_raw_succ, v2_normal_type_succ]

theorem v2_normal_type_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_normal_typeOut)
    (__h : runFuel kayo_v2_normal_type_step __k (.call_v2_normal_type t) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_normal_type __v ∧ __kayo_fn_v2_normal_type_fuel __k t = .ok __v := by
  rw [v2_normal_type_dispatch] at __h
  cases __r : __kayo_fn_v2_normal_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_normal_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_normal_type (ε := ε) t) (runFuel kayo_v2_normal_type_step __k) =
      match __kayo_fn_v2_normal_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_normal_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_normal_type_dispatch]
  cases __kayo_fn_v2_normal_type_fuel __k t <;> rfl

theorem v2_normal_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_normal_type (ε := Empty) t) (runFuel kayo_v2_normal_type_step __k) = __kayo_fn_v2_normal_type_fuel __k t := by
  unfold KayoProg.run
  rw [v2_normal_type_request_eval]
  cases __kayo_fn_v2_normal_type_fuel __k t <;> rfl


theorem v2_normal_types_zero (ts : KTypeList) :
    __kayo_fn_v2_normal_types_fuel 0 ts = .timeout := rfl

theorem v2_normal_types_raw_succ (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_normal_type_step (__k + 1) (.call_v2_normal_types ts) =
      tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_types (KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) kayo_v2_normal_typeOut.ret_v2_normal_types

theorem v2_normal_types_succ (__k : Nat) (ts : KTypeList) :
    __kayo_fn_v2_normal_types_fuel (__k + 1) ts = KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) := by
  unfold __kayo_fn_v2_normal_types_fuel
  rw [v2_normal_types_raw_succ]
  cases KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) <;> rfl

theorem v2_normal_types_dispatch (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_normal_type_step __k (.call_v2_normal_types ts) = tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_types (__kayo_fn_v2_normal_types_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_normal_types_raw_succ, v2_normal_types_succ]

theorem v2_normal_types_return_tag (__k : Nat) (ts : KTypeList) (__out : kayo_v2_normal_typeOut)
    (__h : runFuel kayo_v2_normal_type_step __k (.call_v2_normal_types ts) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_normal_types __v ∧ __kayo_fn_v2_normal_types_fuel __k ts = .ok __v := by
  rw [v2_normal_types_dispatch] at __h
  cases __r : __kayo_fn_v2_normal_types_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_normal_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) :
    KayoProg.eval (__kayo_req_v2_normal_types (ε := ε) ts) (runFuel kayo_v2_normal_type_step __k) =
      match __kayo_fn_v2_normal_types_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_normal_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_normal_types_dispatch]
  cases __kayo_fn_v2_normal_types_fuel __k ts <;> rfl

theorem v2_normal_types_request_run (__k : Nat) (ts : KTypeList) :
    KayoProg.run (__kayo_req_v2_normal_types (ε := Empty) ts) (runFuel kayo_v2_normal_type_step __k) = __kayo_fn_v2_normal_types_fuel __k ts := by
  unfold KayoProg.run
  rw [v2_normal_types_request_eval]
  cases __kayo_fn_v2_normal_types_fuel __k ts <;> rfl


theorem v2_is_nat_arg_zero (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_arg_fuel 0 t consts = .timeout := rfl

theorem v2_is_nat_arg_raw_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_arg_step (__k + 1) (.call_v2_is_nat_arg t consts) =
      tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) kayo_v2_is_nat_argOut.ret_v2_is_nat_arg

theorem v2_is_nat_arg_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_arg_fuel (__k + 1) t consts = KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) := by
  unfold __kayo_fn_v2_is_nat_arg_fuel
  rw [v2_is_nat_arg_raw_succ]
  cases KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) <;> rfl

theorem v2_is_nat_arg_dispatch (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (__kayo_fn_v2_is_nat_arg_fuel __k t consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_is_nat_arg_raw_succ, v2_is_nat_arg_succ]

theorem v2_is_nat_arg_return_tag (__k : Nat) (t : KType) (consts : (KayoMap String Int)) (__out : kayo_v2_is_nat_argOut)
    (__h : runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_is_nat_arg __v ∧ __kayo_fn_v2_is_nat_arg_fuel __k t consts = .ok __v := by
  rw [v2_is_nat_arg_dispatch] at __h
  cases __r : __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_is_nat_arg_request_eval {ε : Type} (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_is_nat_arg (ε := ε) t consts) (runFuel kayo_v2_is_nat_arg_step __k) =
      match __kayo_fn_v2_is_nat_arg_fuel __k t consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_is_nat_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_is_nat_arg_dispatch]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl

theorem v2_is_nat_arg_request_run (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_is_nat_arg (ε := Empty) t consts) (runFuel kayo_v2_is_nat_arg_step __k) = __kayo_fn_v2_is_nat_arg_fuel __k t consts := by
  unfold KayoProg.run
  rw [v2_is_nat_arg_request_eval]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl


end KayoSpec
