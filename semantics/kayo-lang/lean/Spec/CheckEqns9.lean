module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem resolve_match_arms_names_zero (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_match_arms_names_fuel 0 arms bound env = .timeout := rfl

theorem resolve_match_arms_names_raw_succ (__k : Nat) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step (__k + 1) (.call_resolve_match_arms_names arms bound env) =
      tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_match_arms_names (KayoProg.run (__kayo_body_resolve_match_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_match_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) kayo_resolve_match_arms_namesOut.ret_resolve_match_arms_names

theorem resolve_match_arms_names_succ (__k : Nat) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_match_arms_names_fuel (__k + 1) arms bound env = KayoProg.run (__kayo_body_resolve_match_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) := by
  unfold __kayo_fn_resolve_match_arms_names_fuel
  rw [resolve_match_arms_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_match_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) <;> rfl

theorem resolve_match_arms_names_dispatch (__k : Nat) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_match_arms_names arms bound env) = tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_match_arms_names (__kayo_fn_resolve_match_arms_names_fuel __k arms bound env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_match_arms_names_raw_succ, resolve_match_arms_names_succ]

theorem resolve_match_arms_names_return_tag (__k : Nat) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_match_arms_namesOut)
    (__h : runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_match_arms_names arms bound env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_match_arms_names __v ∧ __kayo_fn_resolve_match_arms_names_fuel __k arms bound env = .ok __v := by
  rw [resolve_match_arms_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_match_arms_names_fuel __k arms bound env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_match_arms_names_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_match_arms_names (ε := ε) arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) =
      match __kayo_fn_resolve_match_arms_names_fuel __k arms bound env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_match_arms_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_match_arms_names_dispatch]
  cases __kayo_fn_resolve_match_arms_names_fuel __k arms bound env <;> rfl

theorem resolve_match_arms_names_request_run (__k : Nat) (arms : (List KMatchArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_match_arms_names (ε := Empty) arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) = __kayo_fn_resolve_match_arms_names_fuel __k arms bound env := by
  unfold KayoProg.run
  rw [resolve_match_arms_names_request_eval]
  cases __kayo_fn_resolve_match_arms_names_fuel __k arms bound env <;> rfl


theorem resolve_list_elems_names_zero (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_list_elems_names_fuel 0 es bound env = .timeout := rfl

theorem resolve_list_elems_names_raw_succ (__k : Nat) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step (__k + 1) (.call_resolve_list_elems_names es bound env) =
      tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_list_elems_names (KayoProg.run (__kayo_body_resolve_list_elems_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_list_elems_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k) kayo_resolve_match_arms_namesOut.ret_resolve_list_elems_names

theorem resolve_list_elems_names_succ (__k : Nat) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_list_elems_names_fuel (__k + 1) es bound env = KayoProg.run (__kayo_body_resolve_list_elems_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k) := by
  unfold __kayo_fn_resolve_list_elems_names_fuel
  rw [resolve_list_elems_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_list_elems_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k) <;> rfl

theorem resolve_list_elems_names_dispatch (__k : Nat) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_list_elems_names es bound env) = tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_list_elems_names (__kayo_fn_resolve_list_elems_names_fuel __k es bound env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_list_elems_names_raw_succ, resolve_list_elems_names_succ]

theorem resolve_list_elems_names_return_tag (__k : Nat) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_match_arms_namesOut)
    (__h : runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_list_elems_names es bound env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_list_elems_names __v ∧ __kayo_fn_resolve_list_elems_names_fuel __k es bound env = .ok __v := by
  rw [resolve_list_elems_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_list_elems_names_fuel __k es bound env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_list_elems_names_request_eval {ε : Type} (__k : Nat) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_list_elems_names (ε := ε) es bound env) (runFuel kayo_resolve_match_arms_names_step __k) =
      match __kayo_fn_resolve_list_elems_names_fuel __k es bound env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_list_elems_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_list_elems_names_dispatch]
  cases __kayo_fn_resolve_list_elems_names_fuel __k es bound env <;> rfl

theorem resolve_list_elems_names_request_run (__k : Nat) (es : (List KListElem)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_list_elems_names (ε := Empty) es bound env) (runFuel kayo_resolve_match_arms_names_step __k) = __kayo_fn_resolve_list_elems_names_fuel __k es bound env := by
  unfold KayoProg.run
  rw [resolve_list_elems_names_request_eval]
  cases __kayo_fn_resolve_list_elems_names_fuel __k es bound env <;> rfl


theorem resolve_handle_arms_names_zero (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_handle_arms_names_fuel 0 arms bound env = .timeout := rfl

theorem resolve_handle_arms_names_raw_succ (__k : Nat) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step (__k + 1) (.call_resolve_handle_arms_names arms bound env) =
      tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_handle_arms_names (KayoProg.run (__kayo_body_resolve_handle_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_handle_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) kayo_resolve_match_arms_namesOut.ret_resolve_handle_arms_names

theorem resolve_handle_arms_names_succ (__k : Nat) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_handle_arms_names_fuel (__k + 1) arms bound env = KayoProg.run (__kayo_body_resolve_handle_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) := by
  unfold __kayo_fn_resolve_handle_arms_names_fuel
  rw [resolve_handle_arms_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_handle_arms_names arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) <;> rfl

theorem resolve_handle_arms_names_dispatch (__k : Nat) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_handle_arms_names arms bound env) = tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_handle_arms_names (__kayo_fn_resolve_handle_arms_names_fuel __k arms bound env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_handle_arms_names_raw_succ, resolve_handle_arms_names_succ]

theorem resolve_handle_arms_names_return_tag (__k : Nat) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_match_arms_namesOut)
    (__h : runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_handle_arms_names arms bound env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_handle_arms_names __v ∧ __kayo_fn_resolve_handle_arms_names_fuel __k arms bound env = .ok __v := by
  rw [resolve_handle_arms_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_handle_arms_names_fuel __k arms bound env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_handle_arms_names_request_eval {ε : Type} (__k : Nat) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_handle_arms_names (ε := ε) arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) =
      match __kayo_fn_resolve_handle_arms_names_fuel __k arms bound env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_handle_arms_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_handle_arms_names_dispatch]
  cases __kayo_fn_resolve_handle_arms_names_fuel __k arms bound env <;> rfl

theorem resolve_handle_arms_names_request_run (__k : Nat) (arms : (List KHandleArm)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_handle_arms_names (ε := Empty) arms bound env) (runFuel kayo_resolve_match_arms_names_step __k) = __kayo_fn_resolve_handle_arms_names_fuel __k arms bound env := by
  unfold KayoProg.run
  rw [resolve_handle_arms_names_request_eval]
  cases __kayo_fn_resolve_handle_arms_names_fuel __k arms bound env <;> rfl


theorem resolve_field_inits_names_zero (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_field_inits_names_fuel 0 fs bound env = .timeout := rfl

theorem resolve_field_inits_names_raw_succ (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step (__k + 1) (.call_resolve_field_inits_names fs bound env) =
      tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_field_inits_names (KayoProg.run (__kayo_body_resolve_field_inits_names fs bound env) (runFuel kayo_resolve_match_arms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_field_inits_names fs bound env) (runFuel kayo_resolve_match_arms_names_step __k) kayo_resolve_match_arms_namesOut.ret_resolve_field_inits_names

theorem resolve_field_inits_names_succ (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_field_inits_names_fuel (__k + 1) fs bound env = KayoProg.run (__kayo_body_resolve_field_inits_names fs bound env) (runFuel kayo_resolve_match_arms_names_step __k) := by
  unfold __kayo_fn_resolve_field_inits_names_fuel
  rw [resolve_field_inits_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_field_inits_names fs bound env) (runFuel kayo_resolve_match_arms_names_step __k) <;> rfl

theorem resolve_field_inits_names_dispatch (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_field_inits_names fs bound env) = tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_field_inits_names (__kayo_fn_resolve_field_inits_names_fuel __k fs bound env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_field_inits_names_raw_succ, resolve_field_inits_names_succ]

theorem resolve_field_inits_names_return_tag (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_match_arms_namesOut)
    (__h : runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_field_inits_names fs bound env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_field_inits_names __v ∧ __kayo_fn_resolve_field_inits_names_fuel __k fs bound env = .ok __v := by
  rw [resolve_field_inits_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_field_inits_names_fuel __k fs bound env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_field_inits_names_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_field_inits_names (ε := ε) fs bound env) (runFuel kayo_resolve_match_arms_names_step __k) =
      match __kayo_fn_resolve_field_inits_names_fuel __k fs bound env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_field_inits_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_field_inits_names_dispatch]
  cases __kayo_fn_resolve_field_inits_names_fuel __k fs bound env <;> rfl

theorem resolve_field_inits_names_request_run (__k : Nat) (fs : (List KFieldInit)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_field_inits_names (ε := Empty) fs bound env) (runFuel kayo_resolve_match_arms_names_step __k) = __kayo_fn_resolve_field_inits_names_fuel __k fs bound env := by
  unfold KayoProg.run
  rw [resolve_field_inits_names_request_eval]
  cases __kayo_fn_resolve_field_inits_names_fuel __k fs bound env <;> rfl


theorem resolve_expr_list_names_zero (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_list_names_fuel 0 es bound env = .timeout := rfl

theorem resolve_expr_list_names_raw_succ (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step (__k + 1) (.call_resolve_expr_list_names es bound env) =
      tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_expr_list_names (KayoProg.run (__kayo_body_resolve_expr_list_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_expr_list_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k) kayo_resolve_match_arms_namesOut.ret_resolve_expr_list_names

theorem resolve_expr_list_names_succ (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_list_names_fuel (__k + 1) es bound env = KayoProg.run (__kayo_body_resolve_expr_list_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k) := by
  unfold __kayo_fn_resolve_expr_list_names_fuel
  rw [resolve_expr_list_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_expr_list_names es bound env) (runFuel kayo_resolve_match_arms_names_step __k) <;> rfl

theorem resolve_expr_list_names_dispatch (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_expr_list_names es bound env) = tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_expr_list_names (__kayo_fn_resolve_expr_list_names_fuel __k es bound env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_expr_list_names_raw_succ, resolve_expr_list_names_succ]

theorem resolve_expr_list_names_return_tag (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_match_arms_namesOut)
    (__h : runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_expr_list_names es bound env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_expr_list_names __v ∧ __kayo_fn_resolve_expr_list_names_fuel __k es bound env = .ok __v := by
  rw [resolve_expr_list_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_expr_list_names_fuel __k es bound env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_expr_list_names_request_eval {ε : Type} (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_expr_list_names (ε := ε) es bound env) (runFuel kayo_resolve_match_arms_names_step __k) =
      match __kayo_fn_resolve_expr_list_names_fuel __k es bound env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_expr_list_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_expr_list_names_dispatch]
  cases __kayo_fn_resolve_expr_list_names_fuel __k es bound env <;> rfl

theorem resolve_expr_list_names_request_run (__k : Nat) (es : (List KExpr)) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_expr_list_names (ε := Empty) es bound env) (runFuel kayo_resolve_match_arms_names_step __k) = __kayo_fn_resolve_expr_list_names_fuel __k es bound env := by
  unfold KayoProg.run
  rw [resolve_expr_list_names_request_eval]
  cases __kayo_fn_resolve_expr_list_names_fuel __k es bound env <;> rfl


theorem resolve_expr_names_zero (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_names_fuel 0 e locals env = .timeout := rfl

theorem resolve_expr_names_raw_succ (__k : Nat) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step (__k + 1) (.call_resolve_expr_names e locals env) =
      tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_expr_names (KayoProg.run (__kayo_body_resolve_expr_names e locals env) (runFuel kayo_resolve_match_arms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_expr_names e locals env) (runFuel kayo_resolve_match_arms_names_step __k) kayo_resolve_match_arms_namesOut.ret_resolve_expr_names

theorem resolve_expr_names_succ (__k : Nat) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_expr_names_fuel (__k + 1) e locals env = KayoProg.run (__kayo_body_resolve_expr_names e locals env) (runFuel kayo_resolve_match_arms_names_step __k) := by
  unfold __kayo_fn_resolve_expr_names_fuel
  rw [resolve_expr_names_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_expr_names e locals env) (runFuel kayo_resolve_match_arms_names_step __k) <;> rfl

theorem resolve_expr_names_dispatch (__k : Nat) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_expr_names e locals env) = tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_expr_names (__kayo_fn_resolve_expr_names_fuel __k e locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_expr_names_raw_succ, resolve_expr_names_succ]

theorem resolve_expr_names_return_tag (__k : Nat) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_match_arms_namesOut)
    (__h : runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_expr_names e locals env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_resolve_expr_names __v ∧ __kayo_fn_resolve_expr_names_fuel __k e locals env = .ok __v := by
  rw [resolve_expr_names_dispatch] at __h
  cases __r : __kayo_fn_resolve_expr_names_fuel __k e locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_expr_names_request_eval {ε : Type} (__k : Nat) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_expr_names (ε := ε) e locals env) (runFuel kayo_resolve_match_arms_names_step __k) =
      match __kayo_fn_resolve_expr_names_fuel __k e locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_expr_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_expr_names_dispatch]
  cases __kayo_fn_resolve_expr_names_fuel __k e locals env <;> rfl

theorem resolve_expr_names_request_run (__k : Nat) (e : KExpr) (locals : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_expr_names (ε := Empty) e locals env) (runFuel kayo_resolve_match_arms_names_step __k) = __kayo_fn_resolve_expr_names_fuel __k e locals env := by
  unfold KayoProg.run
  rw [resolve_expr_names_request_eval]
  cases __kayo_fn_resolve_expr_names_fuel __k e locals env <;> rfl


theorem resolve_block_names_env_zero (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_block_names_env_fuel 0 b bound env = .timeout := rfl

theorem resolve_block_names_env_raw_succ (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step (__k + 1) (.call_resolve_block_names_env b bound env) =
      tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_block_names_env (KayoProg.run (__kayo_body_resolve_block_names_env b bound env) (runFuel kayo_resolve_match_arms_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_block_names_env b bound env) (runFuel kayo_resolve_match_arms_names_step __k) kayo_resolve_match_arms_namesOut.ret_resolve_block_names_env

theorem resolve_block_names_env_succ (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_resolve_block_names_env_fuel (__k + 1) b bound env = KayoProg.run (__kayo_body_resolve_block_names_env b bound env) (runFuel kayo_resolve_match_arms_names_step __k) := by
  unfold __kayo_fn_resolve_block_names_env_fuel
  rw [resolve_block_names_env_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_block_names_env b bound env) (runFuel kayo_resolve_match_arms_names_step __k) <;> rfl

theorem resolve_block_names_env_dispatch (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_block_names_env b bound env) = tagOutcome kayo_resolve_match_arms_namesOut.ret_resolve_block_names_env (__kayo_fn_resolve_block_names_env_fuel __k b bound env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_block_names_env_raw_succ, resolve_block_names_env_succ]

theorem resolve_block_names_env_return_tag (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) (__out : kayo_resolve_match_arms_namesOut)
    (__h : runFuel kayo_resolve_match_arms_names_step __k (.call_resolve_block_names_env b bound env) = .ok __out) :
    ∃ __v : (Except String (KayoSet String)), __out = .ret_resolve_block_names_env __v ∧ __kayo_fn_resolve_block_names_env_fuel __k b bound env = .ok __v := by
  rw [resolve_block_names_env_dispatch] at __h
  cases __r : __kayo_fn_resolve_block_names_env_fuel __k b bound env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_block_names_env_request_eval {ε : Type} (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_resolve_block_names_env (ε := ε) b bound env) (runFuel kayo_resolve_match_arms_names_step __k) =
      match __kayo_fn_resolve_block_names_env_fuel __k b bound env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_block_names_env KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_block_names_env_dispatch]
  cases __kayo_fn_resolve_block_names_env_fuel __k b bound env <;> rfl

theorem resolve_block_names_env_request_run (__k : Nat) (b : KBlock) (bound : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_resolve_block_names_env (ε := Empty) b bound env) (runFuel kayo_resolve_match_arms_names_step __k) = __kayo_fn_resolve_block_names_env_fuel __k b bound env := by
  unfold KayoProg.run
  rw [resolve_block_names_env_request_eval]
  cases __kayo_fn_resolve_block_names_env_fuel __k b bound env <;> rfl


end KayoSpec
