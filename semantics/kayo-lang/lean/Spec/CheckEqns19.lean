module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem expand_tapes_guarded_zero (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    __kayo_fn_expand_tapes_guarded_fuel 0 ts env acc check_pools visiting = .timeout := rfl

theorem expand_tapes_guarded_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    runFuel kayo_expand_tapes_guarded_step (__k + 1) (.call_expand_tapes_guarded ts env acc check_pools visiting) =
      tagOutcome kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded (KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded

theorem expand_tapes_guarded_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    __kayo_fn_expand_tapes_guarded_fuel (__k + 1) ts env acc check_pools visiting = KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) := by
  unfold __kayo_fn_expand_tapes_guarded_fuel
  rw [expand_tapes_guarded_raw_succ]
  cases KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) <;> rfl

theorem expand_tapes_guarded_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    runFuel kayo_expand_tapes_guarded_step __k (.call_expand_tapes_guarded ts env acc check_pools visiting) = tagOutcome kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded (__kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_tapes_guarded_raw_succ, expand_tapes_guarded_succ]

theorem expand_tapes_guarded_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) (__out : kayo_expand_tapes_guardedOut)
    (__h : runFuel kayo_expand_tapes_guarded_step __k (.call_expand_tapes_guarded ts env acc check_pools visiting) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (Bool × KType))), __out = .ret_expand_tapes_guarded __v ∧ __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting = .ok __v := by
  rw [expand_tapes_guarded_dispatch] at __h
  cases __r : __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_tapes_guarded_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    KayoProg.eval (__kayo_req_expand_tapes_guarded (ε := ε) ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) =
      match __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_tapes_guarded KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_tapes_guarded_dispatch]
  cases __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rfl

theorem expand_tapes_guarded_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    KayoProg.run (__kayo_req_expand_tapes_guarded (ε := Empty) ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) = __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting := by
  unfold KayoProg.run
  rw [expand_tapes_guarded_request_eval]
  cases __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rfl


theorem state_match_arms_value_zero (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel 0 arms = .timeout := rfl

theorem state_match_arms_value_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_match_arms_value arms) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_match_arms_value

theorem state_match_arms_value_succ (__k : Nat) (arms : (List KStateMatchArm)) :
    __kayo_fn_state_match_arms_value_fuel (__k + 1) arms = KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_match_arms_value_fuel
  rw [state_match_arms_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_match_arms_value arms) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_match_arms_value_dispatch (__k : Nat) (arms : (List KStateMatchArm)) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = tagOutcome kayo_state_match_arms_valueOut.ret_state_match_arms_value (__kayo_fn_state_match_arms_value_fuel __k arms) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_match_arms_value_raw_succ, state_match_arms_value_succ]

theorem state_match_arms_value_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_match_arms_value arms) = .ok __out) :
    ∃ __v : (List KMatchArm), __out = .ret_state_match_arms_value __v ∧ __kayo_fn_state_match_arms_value_fuel __k arms = .ok __v := by
  rw [state_match_arms_value_dispatch] at __h
  cases __r : __kayo_fn_state_match_arms_value_fuel __k arms <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_match_arms_value_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.eval (__kayo_req_state_match_arms_value (ε := ε) arms) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_match_arms_value_fuel __k arms with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_match_arms_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_match_arms_value_dispatch]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl

theorem state_match_arms_value_request_run (__k : Nat) (arms : (List KStateMatchArm)) :
    KayoProg.run (__kayo_req_state_match_arms_value (ε := Empty) arms) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_match_arms_value_fuel __k arms := by
  unfold KayoProg.run
  rw [state_match_arms_value_request_eval]
  cases __kayo_fn_state_match_arms_value_fuel __k arms <;> rfl


theorem state_value_zero (s : KStateExpr) :
    __kayo_fn_state_value_fuel 0 s = .timeout := rfl

theorem state_value_raw_succ (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step (__k + 1) (.call_state_value s) =
      tagOutcome kayo_state_match_arms_valueOut.ret_state_value (KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) kayo_state_match_arms_valueOut.ret_state_value

theorem state_value_succ (__k : Nat) (s : KStateExpr) :
    __kayo_fn_state_value_fuel (__k + 1) s = KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) := by
  unfold __kayo_fn_state_value_fuel
  rw [state_value_raw_succ]
  cases KayoProg.run (__kayo_body_state_value s) (runFuel kayo_state_match_arms_value_step __k) <;> rfl

theorem state_value_dispatch (__k : Nat) (s : KStateExpr) :
    runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = tagOutcome kayo_state_match_arms_valueOut.ret_state_value (__kayo_fn_state_value_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_value_raw_succ, state_value_succ]

theorem state_value_return_tag (__k : Nat) (s : KStateExpr) (__out : kayo_state_match_arms_valueOut)
    (__h : runFuel kayo_state_match_arms_value_step __k (.call_state_value s) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_state_value __v ∧ __kayo_fn_state_value_fuel __k s = .ok __v := by
  rw [state_value_dispatch] at __h
  cases __r : __kayo_fn_state_value_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_value_request_eval {ε : Type} (__k : Nat) (s : KStateExpr) :
    KayoProg.eval (__kayo_req_state_value (ε := ε) s) (runFuel kayo_state_match_arms_value_step __k) =
      match __kayo_fn_state_value_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_value_dispatch]
  cases __kayo_fn_state_value_fuel __k s <;> rfl

theorem state_value_request_run (__k : Nat) (s : KStateExpr) :
    KayoProg.run (__kayo_req_state_value (ε := Empty) s) (runFuel kayo_state_match_arms_value_step __k) = __kayo_fn_state_value_fuel __k s := by
  unfold KayoProg.run
  rw [state_value_request_eval]
  cases __kayo_fn_state_value_fuel __k s <;> rfl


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


theorem check_machine_decl_with_seen_zero (md : KMachineDecl) (env : CheckEnv) (resolving : (KayoSet String)) :
    __kayo_fn_check_machine_decl_with_seen_fuel 0 md env resolving = .timeout := rfl

theorem check_machine_decl_with_seen_raw_succ (__k : Nat) (md : KMachineDecl) (env : CheckEnv) (resolving : (KayoSet String)) :
    runFuel kayo_check_machine_decl_with_seen_step (__k + 1) (.call_check_machine_decl_with_seen md env resolving) =
      tagOutcome kayo_check_machine_decl_with_seenOut.ret_check_machine_decl_with_seen (KayoProg.run (__kayo_body_check_machine_decl_with_seen md env resolving) (runFuel kayo_check_machine_decl_with_seen_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_machine_decl_with_seen md env resolving) (runFuel kayo_check_machine_decl_with_seen_step __k) kayo_check_machine_decl_with_seenOut.ret_check_machine_decl_with_seen

theorem check_machine_decl_with_seen_succ (__k : Nat) (md : KMachineDecl) (env : CheckEnv) (resolving : (KayoSet String)) :
    __kayo_fn_check_machine_decl_with_seen_fuel (__k + 1) md env resolving = KayoProg.run (__kayo_body_check_machine_decl_with_seen md env resolving) (runFuel kayo_check_machine_decl_with_seen_step __k) := by
  unfold __kayo_fn_check_machine_decl_with_seen_fuel
  rw [check_machine_decl_with_seen_raw_succ]
  cases KayoProg.run (__kayo_body_check_machine_decl_with_seen md env resolving) (runFuel kayo_check_machine_decl_with_seen_step __k) <;> rfl

theorem check_machine_decl_with_seen_dispatch (__k : Nat) (md : KMachineDecl) (env : CheckEnv) (resolving : (KayoSet String)) :
    runFuel kayo_check_machine_decl_with_seen_step __k (.call_check_machine_decl_with_seen md env resolving) = tagOutcome kayo_check_machine_decl_with_seenOut.ret_check_machine_decl_with_seen (__kayo_fn_check_machine_decl_with_seen_fuel __k md env resolving) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_machine_decl_with_seen_raw_succ, check_machine_decl_with_seen_succ]

theorem check_machine_decl_with_seen_return_tag (__k : Nat) (md : KMachineDecl) (env : CheckEnv) (resolving : (KayoSet String)) (__out : kayo_check_machine_decl_with_seenOut)
    (__h : runFuel kayo_check_machine_decl_with_seen_step __k (.call_check_machine_decl_with_seen md env resolving) = .ok __out) :
    ∃ __v : (Except String CheckEnv), __out = .ret_check_machine_decl_with_seen __v ∧ __kayo_fn_check_machine_decl_with_seen_fuel __k md env resolving = .ok __v := by
  rw [check_machine_decl_with_seen_dispatch] at __h
  cases __r : __kayo_fn_check_machine_decl_with_seen_fuel __k md env resolving <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_machine_decl_with_seen_request_eval {ε : Type} (__k : Nat) (md : KMachineDecl) (env : CheckEnv) (resolving : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_machine_decl_with_seen (ε := ε) md env resolving) (runFuel kayo_check_machine_decl_with_seen_step __k) =
      match __kayo_fn_check_machine_decl_with_seen_fuel __k md env resolving with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_machine_decl_with_seen KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_machine_decl_with_seen_dispatch]
  cases __kayo_fn_check_machine_decl_with_seen_fuel __k md env resolving <;> rfl

theorem check_machine_decl_with_seen_request_run (__k : Nat) (md : KMachineDecl) (env : CheckEnv) (resolving : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_machine_decl_with_seen (ε := Empty) md env resolving) (runFuel kayo_check_machine_decl_with_seen_step __k) = __kayo_fn_check_machine_decl_with_seen_fuel __k md env resolving := by
  unfold KayoProg.run
  rw [check_machine_decl_with_seen_request_eval]
  cases __kayo_fn_check_machine_decl_with_seen_fuel __k md env resolving <;> rfl


end KayoSpec
