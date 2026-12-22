module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_machine_items_pipes_zero (items : (List KMachineItem)) :
    __kayo_fn_desugar_machine_items_pipes_fuel 0 items = .timeout := rfl

theorem desugar_machine_items_pipes_raw_succ (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_desugar_machine_items_pipes_step (__k + 1) (.call_desugar_machine_items_pipes items) =
      tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes

theorem desugar_machine_items_pipes_succ (__k : Nat) (items : (List KMachineItem)) :
    __kayo_fn_desugar_machine_items_pipes_fuel (__k + 1) items = KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_machine_items_pipes_fuel
  rw [desugar_machine_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) <;> rfl

theorem desugar_machine_items_pipes_dispatch (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items) = tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (__kayo_fn_desugar_machine_items_pipes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_machine_items_pipes_raw_succ, desugar_machine_items_pipes_succ]

theorem desugar_machine_items_pipes_return_tag (__k : Nat) (items : (List KMachineItem)) (__out : kayo_desugar_machine_items_pipesOut)
    (__h : runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items) = .ok __out) :
    ∃ __v : (Except String (List KMachineItem)), __out = .ret_desugar_machine_items_pipes __v ∧ __kayo_fn_desugar_machine_items_pipes_fuel __k items = .ok __v := by
  rw [desugar_machine_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_machine_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.eval (__kayo_req_desugar_machine_items_pipes (ε := ε) items) (runFuel kayo_desugar_machine_items_pipes_step __k) =
      match __kayo_fn_desugar_machine_items_pipes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_machine_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_machine_items_pipes_dispatch]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rfl

theorem desugar_machine_items_pipes_request_run (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.run (__kayo_req_desugar_machine_items_pipes (ε := Empty) items) (runFuel kayo_desugar_machine_items_pipes_step __k) = __kayo_fn_desugar_machine_items_pipes_fuel __k items := by
  unfold KayoProg.run
  rw [desugar_machine_items_pipes_request_eval]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rfl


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


end KayoSpec
