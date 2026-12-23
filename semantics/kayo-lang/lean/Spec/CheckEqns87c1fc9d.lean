module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_hook_binds_pipes_zero (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel 0 hbs = .timeout := rfl

theorem desugar_hook_binds_pipes_raw_succ (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step (__k + 1) (.call_desugar_hook_binds_pipes hbs) =
      tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes

theorem desugar_hook_binds_pipes_succ (__k : Nat) (hbs : (List KHookBind)) :
    __kayo_fn_desugar_hook_binds_pipes_fuel (__k + 1) hbs = KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_binds_pipes_fuel
  rw [desugar_hook_binds_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) <;> rfl

theorem desugar_hook_binds_pipes_dispatch (__k : Nat) (hbs : (List KHookBind)) :
    runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (__kayo_fn_desugar_hook_binds_pipes_fuel __k hbs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_binds_pipes_raw_succ, desugar_hook_binds_pipes_succ]

theorem desugar_hook_binds_pipes_return_tag (__k : Nat) (hbs : (List KHookBind)) (__out : kayo_desugar_hook_binds_pipesOut)
    (__h : runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs) = .ok __out) :
    ∃ __v : (Except String (List KHookBind)), __out = .ret_desugar_hook_binds_pipes __v ∧ __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs = .ok __v := by
  rw [desugar_hook_binds_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_binds_pipes_request_eval {ε : Type} (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.eval (__kayo_req_desugar_hook_binds_pipes (ε := ε) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) =
      match __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_binds_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_binds_pipes_dispatch]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl

theorem desugar_hook_binds_pipes_request_run (__k : Nat) (hbs : (List KHookBind)) :
    KayoProg.run (__kayo_req_desugar_hook_binds_pipes (ε := Empty) hbs) (runFuel kayo_desugar_hook_binds_pipes_step __k) = __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs := by
  unfold KayoProg.run
  rw [desugar_hook_binds_pipes_request_eval]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs <;> rfl


theorem check_hier_fixpoint_zero (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    __kayo_fn_check_hier_fixpoint_fuel 0 rls tps env ts_by_state iters = .timeout := rfl

theorem check_hier_fixpoint_raw_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    runFuel kayo_check_hier_fixpoint_step (__k + 1) (.call_check_hier_fixpoint rls tps env ts_by_state iters) =
      tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) kayo_check_hier_fixpointOut.ret_check_hier_fixpoint

theorem check_hier_fixpoint_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    __kayo_fn_check_hier_fixpoint_fuel (__k + 1) rls tps env ts_by_state iters = KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) := by
  unfold __kayo_fn_check_hier_fixpoint_fuel
  rw [check_hier_fixpoint_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) <;> rfl

theorem check_hier_fixpoint_dispatch (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env ts_by_state iters) = tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (__kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_fixpoint_raw_succ, check_hier_fixpoint_succ]

theorem check_hier_fixpoint_return_tag (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) (__out : kayo_check_hier_fixpointOut)
    (__h : runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env ts_by_state iters) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_hier_fixpoint __v ∧ __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters = .ok __v := by
  rw [check_hier_fixpoint_dispatch] at __h
  cases __r : __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_fixpoint_request_eval {ε : Type} (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    KayoProg.eval (__kayo_req_check_hier_fixpoint (ε := ε) rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) =
      match __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_fixpoint KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_fixpoint_dispatch]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rfl

theorem check_hier_fixpoint_request_run (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (ts_by_state : (KayoMap String (KayoMap String (List String)))) (iters : Int) :
    KayoProg.run (__kayo_req_check_hier_fixpoint (ε := Empty) rls tps env ts_by_state iters) (runFuel kayo_check_hier_fixpoint_step __k) = __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters := by
  unfold KayoProg.run
  rw [check_hier_fixpoint_request_eval]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env ts_by_state iters <;> rfl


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


theorem diff_scope_zero (ds : (List KTapeDiff)) (env : CheckEnv) :
    __kayo_fn_diff_scope_fuel 0 ds env = .timeout := rfl

theorem diff_scope_raw_succ (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    runFuel kayo_diff_scope_step (__k + 1) (.call_diff_scope ds env) =
      tagOutcome kayo_diff_scopeOut.ret_diff_scope (KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) kayo_diff_scopeOut.ret_diff_scope

theorem diff_scope_succ (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    __kayo_fn_diff_scope_fuel (__k + 1) ds env = KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) := by
  unfold __kayo_fn_diff_scope_fuel
  rw [diff_scope_raw_succ]
  cases KayoProg.run (__kayo_body_diff_scope ds env) (runFuel kayo_diff_scope_step __k) <;> rfl

theorem diff_scope_dispatch (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    runFuel kayo_diff_scope_step __k (.call_diff_scope ds env) = tagOutcome kayo_diff_scopeOut.ret_diff_scope (__kayo_fn_diff_scope_fuel __k ds env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [diff_scope_raw_succ, diff_scope_succ]

theorem diff_scope_return_tag (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) (__out : kayo_diff_scopeOut)
    (__h : runFuel kayo_diff_scope_step __k (.call_diff_scope ds env) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_diff_scope __v ∧ __kayo_fn_diff_scope_fuel __k ds env = .ok __v := by
  rw [diff_scope_dispatch] at __h
  cases __r : __kayo_fn_diff_scope_fuel __k ds env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem diff_scope_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_diff_scope (ε := ε) ds env) (runFuel kayo_diff_scope_step __k) =
      match __kayo_fn_diff_scope_fuel __k ds env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_diff_scope KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, diff_scope_dispatch]
  cases __kayo_fn_diff_scope_fuel __k ds env <;> rfl

theorem diff_scope_request_run (__k : Nat) (ds : (List KTapeDiff)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_diff_scope (ε := Empty) ds env) (runFuel kayo_diff_scope_step __k) = __kayo_fn_diff_scope_fuel __k ds env := by
  unfold KayoProg.run
  rw [diff_scope_request_eval]
  cases __kayo_fn_diff_scope_fuel __k ds env <;> rfl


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


end KayoSpec
