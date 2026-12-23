module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_ok_hook_items_zero (hs : (List KHookItem)) :
    __kayo_fn_try_ok_hook_items_fuel 0 hs = .timeout := rfl

theorem try_ok_hook_items_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_try_ok_hook_items_step (__k + 1) (.call_try_ok_hook_items hs) =
      tagOutcome kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items (KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items

theorem try_ok_hook_items_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_try_ok_hook_items_fuel (__k + 1) hs = KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) := by
  unfold __kayo_fn_try_ok_hook_items_fuel
  rw [try_ok_hook_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) <;> rfl

theorem try_ok_hook_items_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_try_ok_hook_items_step __k (.call_try_ok_hook_items hs) = tagOutcome kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items (__kayo_fn_try_ok_hook_items_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_hook_items_raw_succ, try_ok_hook_items_succ]

theorem try_ok_hook_items_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_try_ok_hook_itemsOut)
    (__h : runFuel kayo_try_ok_hook_items_step __k (.call_try_ok_hook_items hs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_hook_items __v ∧ __kayo_fn_try_ok_hook_items_fuel __k hs = .ok __v := by
  rw [try_ok_hook_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_hook_items_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_hook_items_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_try_ok_hook_items (ε := ε) hs) (runFuel kayo_try_ok_hook_items_step __k) =
      match __kayo_fn_try_ok_hook_items_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_hook_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_hook_items_dispatch]
  cases __kayo_fn_try_ok_hook_items_fuel __k hs <;> rfl

theorem try_ok_hook_items_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_try_ok_hook_items (ε := Empty) hs) (runFuel kayo_try_ok_hook_items_step __k) = __kayo_fn_try_ok_hook_items_fuel __k hs := by
  unfold KayoProg.run
  rw [try_ok_hook_items_request_eval]
  cases __kayo_fn_try_ok_hook_items_fuel __k hs <;> rfl


theorem infer_record_zero (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel 0 n ds fs env ls cur_tapes = .timeout := rfl

theorem infer_record_raw_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_record n ds fs env ls cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_record (KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_record

theorem infer_record_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel (__k + 1) n ds fs env ls cur_tapes = KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_record_fuel
  rw [infer_record_raw_succ]
  cases KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_record_dispatch (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_record n ds fs env ls cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_record (__kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_record_raw_succ, infer_record_succ]

theorem infer_record_return_tag (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_record n ds fs env ls cur_tapes) = .ok __out) :
    ∃ __v : KType, __out = .ret_infer_record __v ∧ __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes = .ok __v := by
  rw [infer_record_dispatch] at __h
  cases __r : __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_record_request_eval {ε : Type} (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_record (ε := ε) n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_record KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_record_dispatch]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl

theorem infer_record_request_run (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_record (ε := Empty) n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_record_request_eval]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl


theorem infer_call_zero (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel 0 n op args env ls cur_tapes = .timeout := rfl

theorem infer_call_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_call n op args env ls cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_call (KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_call

theorem infer_call_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel (__k + 1) n op args env ls cur_tapes = KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_call_fuel
  rw [infer_call_raw_succ]
  cases KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_call_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_call n op args env ls cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_call (__kayo_fn_infer_call_fuel __k n op args env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_call_raw_succ, infer_call_succ]

theorem infer_call_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_call n op args env ls cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_call __v ∧ __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes = .ok __v := by
  rw [infer_call_dispatch] at __h
  cases __r : __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_call_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_call (ε := ε) n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_call_dispatch]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl

theorem infer_call_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_call (ε := Empty) n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_call_request_eval]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl


theorem infer_simple_expr_type_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel 0 e env var_tys cur_tapes = .timeout := rfl

theorem infer_simple_expr_type_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_simple_expr_type e env var_tys cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_simple_expr_type (KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_simple_expr_type

theorem infer_simple_expr_type_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel (__k + 1) e env var_tys cur_tapes = KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_simple_expr_type_fuel
  rw [infer_simple_expr_type_raw_succ]
  cases KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_simple_expr_type_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_simple_expr_type (__kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_simple_expr_type_raw_succ, infer_simple_expr_type_succ]

theorem infer_simple_expr_type_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_simple_expr_type __v ∧ __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes = .ok __v := by
  rw [infer_simple_expr_type_dispatch] at __h
  cases __r : __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_simple_expr_type_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_simple_expr_type (ε := ε) e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_simple_expr_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_simple_expr_type_dispatch]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl

theorem infer_simple_expr_type_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_simple_expr_type (ε := Empty) e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes := by
  unfold KayoProg.run
  rw [infer_simple_expr_type_request_eval]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl


end KayoSpec
