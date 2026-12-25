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

theorem v2_tape_types_zero (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    __kayo_fn_v2_tape_types_fuel 0 ts groups seen acc = .timeout := rfl

theorem v2_tape_types_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    runFuel kayo_v2_tape_types_step (__k + 1) (.call_v2_tape_types ts groups seen acc) =
      tagOutcome kayo_v2_tape_typesOut.ret_v2_tape_types (KayoProg.run (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) kayo_v2_tape_typesOut.ret_v2_tape_types

theorem v2_tape_types_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    __kayo_fn_v2_tape_types_fuel (__k + 1) ts groups seen acc = KayoProg.run (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) := by
  unfold __kayo_fn_v2_tape_types_fuel
  rw [v2_tape_types_raw_succ]
  cases KayoProg.run (__kayo_body_v2_tape_types ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) <;> rfl

theorem v2_tape_types_dispatch (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    runFuel kayo_v2_tape_types_step __k (.call_v2_tape_types ts groups seen acc) = tagOutcome kayo_v2_tape_typesOut.ret_v2_tape_types (__kayo_fn_v2_tape_types_fuel __k ts groups seen acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_tape_types_raw_succ, v2_tape_types_succ]

theorem v2_tape_types_return_tag (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) (__out : kayo_v2_tape_typesOut)
    (__h : runFuel kayo_v2_tape_types_step __k (.call_v2_tape_types ts groups seen acc) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_v2_tape_types __v ∧ __kayo_fn_v2_tape_types_fuel __k ts groups seen acc = .ok __v := by
  rw [v2_tape_types_dispatch] at __h
  cases __r : __kayo_fn_v2_tape_types_fuel __k ts groups seen acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_tape_types_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    KayoProg.eval (__kayo_req_v2_tape_types (ε := ε) ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) =
      match __kayo_fn_v2_tape_types_fuel __k ts groups seen acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_tape_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_tape_types_dispatch]
  cases __kayo_fn_v2_tape_types_fuel __k ts groups seen acc <;> rfl

theorem v2_tape_types_request_run (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (acc : (List KType)) :
    KayoProg.run (__kayo_req_v2_tape_types (ε := Empty) ts groups seen acc) (runFuel kayo_v2_tape_types_step __k) = __kayo_fn_v2_tape_types_fuel __k ts groups seen acc := by
  unfold KayoProg.run
  rw [v2_tape_types_request_eval]
  cases __kayo_fn_v2_tape_types_fuel __k ts groups seen acc <;> rfl


theorem import_scope_zero (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) :
    __kayo_fn_import_scope_fuel 0 name scopes mods path = .timeout := rfl

theorem import_scope_raw_succ (__k : Nat) (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) :
    runFuel kayo_import_scope_step (__k + 1) (.call_import_scope name scopes mods path) =
      tagOutcome kayo_import_scopeOut.ret_import_scope (KayoProg.run (__kayo_body_import_scope name scopes mods path) (runFuel kayo_import_scope_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_import_scope name scopes mods path) (runFuel kayo_import_scope_step __k) kayo_import_scopeOut.ret_import_scope

theorem import_scope_succ (__k : Nat) (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) :
    __kayo_fn_import_scope_fuel (__k + 1) name scopes mods path = KayoProg.run (__kayo_body_import_scope name scopes mods path) (runFuel kayo_import_scope_step __k) := by
  unfold __kayo_fn_import_scope_fuel
  rw [import_scope_raw_succ]
  cases KayoProg.run (__kayo_body_import_scope name scopes mods path) (runFuel kayo_import_scope_step __k) <;> rfl

theorem import_scope_dispatch (__k : Nat) (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) :
    runFuel kayo_import_scope_step __k (.call_import_scope name scopes mods path) = tagOutcome kayo_import_scopeOut.ret_import_scope (__kayo_fn_import_scope_fuel __k name scopes mods path) := by
  cases __k with
  | zero => rfl
  | succ k => rw [import_scope_raw_succ, import_scope_succ]

theorem import_scope_return_tag (__k : Nat) (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) (__out : kayo_import_scopeOut)
    (__h : runFuel kayo_import_scope_step __k (.call_import_scope name scopes mods path) = .ok __out) :
    ∃ __v : (Option NatScope), __out = .ret_import_scope __v ∧ __kayo_fn_import_scope_fuel __k name scopes mods path = .ok __v := by
  rw [import_scope_dispatch] at __h
  cases __r : __kayo_fn_import_scope_fuel __k name scopes mods path <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem import_scope_request_eval {ε : Type} (__k : Nat) (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) :
    KayoProg.eval (__kayo_req_import_scope (ε := ε) name scopes mods path) (runFuel kayo_import_scope_step __k) =
      match __kayo_fn_import_scope_fuel __k name scopes mods path with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_import_scope KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, import_scope_dispatch]
  cases __kayo_fn_import_scope_fuel __k name scopes mods path <;> rfl

theorem import_scope_request_run (__k : Nat) (name : String) (scopes : (KayoMap String NatScope)) (mods : (List (String × (List KTopItem)))) (path : (KayoSet String)) :
    KayoProg.run (__kayo_req_import_scope (ε := Empty) name scopes mods path) (runFuel kayo_import_scope_step __k) = __kayo_fn_import_scope_fuel __k name scopes mods path := by
  unfold KayoProg.run
  rw [import_scope_request_eval]
  cases __kayo_fn_import_scope_fuel __k name scopes mods path <;> rfl


theorem try_ok_abi_items_zero (xs : (List KAbiItem)) :
    __kayo_fn_try_ok_abi_items_fuel 0 xs = .timeout := rfl

theorem try_ok_abi_items_raw_succ (__k : Nat) (xs : (List KAbiItem)) :
    runFuel kayo_try_ok_abi_items_step (__k + 1) (.call_try_ok_abi_items xs) =
      tagOutcome kayo_try_ok_abi_itemsOut.ret_try_ok_abi_items (KayoProg.run (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k) kayo_try_ok_abi_itemsOut.ret_try_ok_abi_items

theorem try_ok_abi_items_succ (__k : Nat) (xs : (List KAbiItem)) :
    __kayo_fn_try_ok_abi_items_fuel (__k + 1) xs = KayoProg.run (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k) := by
  unfold __kayo_fn_try_ok_abi_items_fuel
  rw [try_ok_abi_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_abi_items xs) (runFuel kayo_try_ok_abi_items_step __k) <;> rfl

theorem try_ok_abi_items_dispatch (__k : Nat) (xs : (List KAbiItem)) :
    runFuel kayo_try_ok_abi_items_step __k (.call_try_ok_abi_items xs) = tagOutcome kayo_try_ok_abi_itemsOut.ret_try_ok_abi_items (__kayo_fn_try_ok_abi_items_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_abi_items_raw_succ, try_ok_abi_items_succ]

theorem try_ok_abi_items_return_tag (__k : Nat) (xs : (List KAbiItem)) (__out : kayo_try_ok_abi_itemsOut)
    (__h : runFuel kayo_try_ok_abi_items_step __k (.call_try_ok_abi_items xs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_abi_items __v ∧ __kayo_fn_try_ok_abi_items_fuel __k xs = .ok __v := by
  rw [try_ok_abi_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_abi_items_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_abi_items_request_eval {ε : Type} (__k : Nat) (xs : (List KAbiItem)) :
    KayoProg.eval (__kayo_req_try_ok_abi_items (ε := ε) xs) (runFuel kayo_try_ok_abi_items_step __k) =
      match __kayo_fn_try_ok_abi_items_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_abi_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_abi_items_dispatch]
  cases __kayo_fn_try_ok_abi_items_fuel __k xs <;> rfl

theorem try_ok_abi_items_request_run (__k : Nat) (xs : (List KAbiItem)) :
    KayoProg.run (__kayo_req_try_ok_abi_items (ε := Empty) xs) (runFuel kayo_try_ok_abi_items_step __k) = __kayo_fn_try_ok_abi_items_fuel __k xs := by
  unfold KayoProg.run
  rw [try_ok_abi_items_request_eval]
  cases __kayo_fn_try_ok_abi_items_fuel __k xs <;> rfl


theorem check_builtin_type_arities_zero (ts : (List KType)) :
    __kayo_fn_check_builtin_type_arities_fuel 0 ts = .timeout := rfl

theorem check_builtin_type_arities_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_check_builtin_type_arities_step (__k + 1) (.call_check_builtin_type_arities ts) =
      tagOutcome kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities (KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities

theorem check_builtin_type_arities_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_check_builtin_type_arities_fuel (__k + 1) ts = KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) := by
  unfold __kayo_fn_check_builtin_type_arities_fuel
  rw [check_builtin_type_arities_raw_succ]
  cases KayoProg.run (__kayo_body_check_builtin_type_arities ts) (runFuel kayo_check_builtin_type_arities_step __k) <;> rfl

theorem check_builtin_type_arities_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_check_builtin_type_arities_step __k (.call_check_builtin_type_arities ts) = tagOutcome kayo_check_builtin_type_aritiesOut.ret_check_builtin_type_arities (__kayo_fn_check_builtin_type_arities_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_builtin_type_arities_raw_succ, check_builtin_type_arities_succ]

theorem check_builtin_type_arities_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_check_builtin_type_aritiesOut)
    (__h : runFuel kayo_check_builtin_type_arities_step __k (.call_check_builtin_type_arities ts) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_builtin_type_arities __v ∧ __kayo_fn_check_builtin_type_arities_fuel __k ts = .ok __v := by
  rw [check_builtin_type_arities_dispatch] at __h
  cases __r : __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_builtin_type_arities_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_check_builtin_type_arities (ε := ε) ts) (runFuel kayo_check_builtin_type_arities_step __k) =
      match __kayo_fn_check_builtin_type_arities_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_builtin_type_arities KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_builtin_type_arities_dispatch]
  cases __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rfl

theorem check_builtin_type_arities_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_check_builtin_type_arities (ε := Empty) ts) (runFuel kayo_check_builtin_type_arities_step __k) = __kayo_fn_check_builtin_type_arities_fuel __k ts := by
  unfold KayoProg.run
  rw [check_builtin_type_arities_request_eval]
  cases __kayo_fn_check_builtin_type_arities_fuel __k ts <;> rfl


theorem v2_type_apps_zero (t : KType) (acc : (List (String × (List KType)))) :
    __kayo_fn_v2_type_apps_fuel 0 t acc = .timeout := rfl

theorem v2_type_apps_raw_succ (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    runFuel kayo_v2_type_apps_step (__k + 1) (.call_v2_type_apps t acc) =
      tagOutcome kayo_v2_type_appsOut.ret_v2_type_apps (KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) kayo_v2_type_appsOut.ret_v2_type_apps

theorem v2_type_apps_succ (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    __kayo_fn_v2_type_apps_fuel (__k + 1) t acc = KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) := by
  unfold __kayo_fn_v2_type_apps_fuel
  rw [v2_type_apps_raw_succ]
  cases KayoProg.run (__kayo_body_v2_type_apps t acc) (runFuel kayo_v2_type_apps_step __k) <;> rfl

theorem v2_type_apps_dispatch (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    runFuel kayo_v2_type_apps_step __k (.call_v2_type_apps t acc) = tagOutcome kayo_v2_type_appsOut.ret_v2_type_apps (__kayo_fn_v2_type_apps_fuel __k t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_type_apps_raw_succ, v2_type_apps_succ]

theorem v2_type_apps_return_tag (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) (__out : kayo_v2_type_appsOut)
    (__h : runFuel kayo_v2_type_apps_step __k (.call_v2_type_apps t acc) = .ok __out) :
    ∃ __v : (List (String × (List KType))), __out = .ret_v2_type_apps __v ∧ __kayo_fn_v2_type_apps_fuel __k t acc = .ok __v := by
  rw [v2_type_apps_dispatch] at __h
  cases __r : __kayo_fn_v2_type_apps_fuel __k t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_type_apps_request_eval {ε : Type} (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    KayoProg.eval (__kayo_req_v2_type_apps (ε := ε) t acc) (runFuel kayo_v2_type_apps_step __k) =
      match __kayo_fn_v2_type_apps_fuel __k t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_type_apps KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_type_apps_dispatch]
  cases __kayo_fn_v2_type_apps_fuel __k t acc <;> rfl

theorem v2_type_apps_request_run (__k : Nat) (t : KType) (acc : (List (String × (List KType)))) :
    KayoProg.run (__kayo_req_v2_type_apps (ε := Empty) t acc) (runFuel kayo_v2_type_apps_step __k) = __kayo_fn_v2_type_apps_fuel __k t acc := by
  unfold KayoProg.run
  rw [v2_type_apps_request_eval]
  cases __kayo_fn_v2_type_apps_fuel __k t acc <;> rfl


end KayoSpec
