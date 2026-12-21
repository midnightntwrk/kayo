module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem types_resource_kind_zero (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_types_resource_kind_fuel 0 ts env seen = .timeout := rfl

theorem types_resource_kind_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step (__k + 1) (.call_types_resource_kind ts env seen) =
      tagOutcome kayo_types_resource_kindOut.ret_types_resource_kind (KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k) kayo_types_resource_kindOut.ret_types_resource_kind

theorem types_resource_kind_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_types_resource_kind_fuel (__k + 1) ts env seen = KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k) := by
  unfold __kayo_fn_types_resource_kind_fuel
  rw [types_resource_kind_raw_succ]
  cases KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_types_resource_kind_step __k) <;> rfl

theorem types_resource_kind_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step __k (.call_types_resource_kind ts env seen) = tagOutcome kayo_types_resource_kindOut.ret_types_resource_kind (__kayo_fn_types_resource_kind_fuel __k ts env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_resource_kind_raw_succ, types_resource_kind_succ]

theorem types_resource_kind_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_types_resource_kindOut)
    (__h : runFuel kayo_types_resource_kind_step __k (.call_types_resource_kind ts env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_types_resource_kind __v ∧ __kayo_fn_types_resource_kind_fuel __k ts env seen = .ok __v := by
  rw [types_resource_kind_dispatch] at __h
  cases __r : __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_resource_kind_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_types_resource_kind (ε := ε) ts env seen) (runFuel kayo_types_resource_kind_step __k) =
      match __kayo_fn_types_resource_kind_fuel __k ts env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_resource_kind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_resource_kind_dispatch]
  cases __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rfl

theorem types_resource_kind_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_types_resource_kind (ε := Empty) ts env seen) (runFuel kayo_types_resource_kind_step __k) = __kayo_fn_types_resource_kind_fuel __k ts env seen := by
  unfold KayoProg.run
  rw [types_resource_kind_request_eval]
  cases __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rfl


theorem fields_resource_kind_zero (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_fields_resource_kind_fuel 0 fs env seen = .timeout := rfl

theorem fields_resource_kind_raw_succ (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step (__k + 1) (.call_fields_resource_kind fs env seen) =
      tagOutcome kayo_types_resource_kindOut.ret_fields_resource_kind (KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k) kayo_types_resource_kindOut.ret_fields_resource_kind

theorem fields_resource_kind_succ (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_fields_resource_kind_fuel (__k + 1) fs env seen = KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k) := by
  unfold __kayo_fn_fields_resource_kind_fuel
  rw [fields_resource_kind_raw_succ]
  cases KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_types_resource_kind_step __k) <;> rfl

theorem fields_resource_kind_dispatch (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step __k (.call_fields_resource_kind fs env seen) = tagOutcome kayo_types_resource_kindOut.ret_fields_resource_kind (__kayo_fn_fields_resource_kind_fuel __k fs env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fields_resource_kind_raw_succ, fields_resource_kind_succ]

theorem fields_resource_kind_return_tag (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_types_resource_kindOut)
    (__h : runFuel kayo_types_resource_kind_step __k (.call_fields_resource_kind fs env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_fields_resource_kind __v ∧ __kayo_fn_fields_resource_kind_fuel __k fs env seen = .ok __v := by
  rw [fields_resource_kind_dispatch] at __h
  cases __r : __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fields_resource_kind_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_fields_resource_kind (ε := ε) fs env seen) (runFuel kayo_types_resource_kind_step __k) =
      match __kayo_fn_fields_resource_kind_fuel __k fs env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fields_resource_kind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fields_resource_kind_dispatch]
  cases __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rfl

theorem fields_resource_kind_request_run (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_fields_resource_kind (ε := Empty) fs env seen) (runFuel kayo_types_resource_kind_step __k) = __kayo_fn_fields_resource_kind_fuel __k fs env seen := by
  unfold KayoProg.run
  rw [fields_resource_kind_request_eval]
  cases __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rfl


theorem type_resource_kind_inner_zero (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_type_resource_kind_inner_fuel 0 ty env seen = .timeout := rfl

theorem type_resource_kind_inner_raw_succ (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step (__k + 1) (.call_type_resource_kind_inner ty env seen) =
      tagOutcome kayo_types_resource_kindOut.ret_type_resource_kind_inner (KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k) kayo_types_resource_kindOut.ret_type_resource_kind_inner

theorem type_resource_kind_inner_succ (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_type_resource_kind_inner_fuel (__k + 1) ty env seen = KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k) := by
  unfold __kayo_fn_type_resource_kind_inner_fuel
  rw [type_resource_kind_inner_raw_succ]
  cases KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_types_resource_kind_step __k) <;> rfl

theorem type_resource_kind_inner_dispatch (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_types_resource_kind_step __k (.call_type_resource_kind_inner ty env seen) = tagOutcome kayo_types_resource_kindOut.ret_type_resource_kind_inner (__kayo_fn_type_resource_kind_inner_fuel __k ty env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_resource_kind_inner_raw_succ, type_resource_kind_inner_succ]

theorem type_resource_kind_inner_return_tag (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_types_resource_kindOut)
    (__h : runFuel kayo_types_resource_kind_step __k (.call_type_resource_kind_inner ty env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_type_resource_kind_inner __v ∧ __kayo_fn_type_resource_kind_inner_fuel __k ty env seen = .ok __v := by
  rw [type_resource_kind_inner_dispatch] at __h
  cases __r : __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_resource_kind_inner_request_eval {ε : Type} (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_type_resource_kind_inner (ε := ε) ty env seen) (runFuel kayo_types_resource_kind_step __k) =
      match __kayo_fn_type_resource_kind_inner_fuel __k ty env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_resource_kind_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_resource_kind_inner_dispatch]
  cases __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rfl

theorem type_resource_kind_inner_request_run (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_type_resource_kind_inner (ε := Empty) ty env seen) (runFuel kayo_types_resource_kind_step __k) = __kayo_fn_type_resource_kind_inner_fuel __k ty env seen := by
  unfold KayoProg.run
  rw [type_resource_kind_inner_request_eval]
  cases __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rfl


theorem substitute_types_zero (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel 0 ts subst = .timeout := rfl

theorem substitute_types_raw_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step (__k + 1) (.call_substitute_types ts subst) =
      tagOutcome kayo_substitute_typesOut.ret_substitute_types (KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) kayo_substitute_typesOut.ret_substitute_types

theorem substitute_types_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel (__k + 1) ts subst = KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) := by
  unfold __kayo_fn_substitute_types_fuel
  rw [substitute_types_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) <;> rfl

theorem substitute_types_dispatch (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step __k (.call_substitute_types ts subst) = tagOutcome kayo_substitute_typesOut.ret_substitute_types (__kayo_fn_substitute_types_fuel __k ts subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_types_raw_succ, substitute_types_succ]

theorem substitute_types_return_tag (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) (__out : kayo_substitute_typesOut)
    (__h : runFuel kayo_substitute_types_step __k (.call_substitute_types ts subst) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_substitute_types __v ∧ __kayo_fn_substitute_types_fuel __k ts subst = .ok __v := by
  rw [substitute_types_dispatch] at __h
  cases __r : __kayo_fn_substitute_types_fuel __k ts subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_types (ε := ε) ts subst) (runFuel kayo_substitute_types_step __k) =
      match __kayo_fn_substitute_types_fuel __k ts subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_types_dispatch]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl

theorem substitute_types_request_run (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_types (ε := Empty) ts subst) (runFuel kayo_substitute_types_step __k) = __kayo_fn_substitute_types_fuel __k ts subst := by
  unfold KayoProg.run
  rw [substitute_types_request_eval]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl


theorem substitute_type_zero (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel 0 t subst = .timeout := rfl

theorem substitute_type_raw_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step (__k + 1) (.call_substitute_type t subst) =
      tagOutcome kayo_substitute_typesOut.ret_substitute_type (KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) kayo_substitute_typesOut.ret_substitute_type

theorem substitute_type_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel (__k + 1) t subst = KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) := by
  unfold __kayo_fn_substitute_type_fuel
  rw [substitute_type_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) <;> rfl

theorem substitute_type_dispatch (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step __k (.call_substitute_type t subst) = tagOutcome kayo_substitute_typesOut.ret_substitute_type (__kayo_fn_substitute_type_fuel __k t subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_type_raw_succ, substitute_type_succ]

theorem substitute_type_return_tag (__k : Nat) (t : KType) (subst : (KayoMap String KType)) (__out : kayo_substitute_typesOut)
    (__h : runFuel kayo_substitute_types_step __k (.call_substitute_type t subst) = .ok __out) :
    ∃ __v : KType, __out = .ret_substitute_type __v ∧ __kayo_fn_substitute_type_fuel __k t subst = .ok __v := by
  rw [substitute_type_dispatch] at __h
  cases __r : __kayo_fn_substitute_type_fuel __k t subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_type_request_eval {ε : Type} (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_type (ε := ε) t subst) (runFuel kayo_substitute_types_step __k) =
      match __kayo_fn_substitute_type_fuel __k t subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_type_dispatch]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl

theorem substitute_type_request_run (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_type (ε := Empty) t subst) (runFuel kayo_substitute_types_step __k) = __kayo_fn_substitute_type_fuel __k t subst := by
  unfold KayoProg.run
  rw [substitute_type_request_eval]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl


end KayoSpec
