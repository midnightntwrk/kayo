module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem elab_zero (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_fuel 0 env e want s = .timeout := rfl

theorem elab_raw_succ (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab env e want s) =
      tagOutcome kayo_elabOut.ret_elab (KayoProg.run (__kayo_body_elab env e want s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab env e want s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab

theorem elab_succ (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_fuel (__k + 1) env e want s = KayoProg.run (__kayo_body_elab env e want s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_fuel
  rw [elab_raw_succ]
  cases KayoProg.run (__kayo_body_elab env e want s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_dispatch (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab env e want s) = tagOutcome kayo_elabOut.ret_elab (__kayo_fn_elab_fuel __k env e want s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_raw_succ, elab_succ]

theorem elab_return_tag (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab env e want s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KType × Elab))), __out = .ret_elab __v ∧ __kayo_fn_elab_fuel __k env e want s = .ok __v := by
  rw [elab_dispatch] at __h
  cases __r : __kayo_fn_elab_fuel __k env e want s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab (ε := ε) env e want s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_fuel __k env e want s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_dispatch]
  cases __kayo_fn_elab_fuel __k env e want s <;> rfl

theorem elab_request_run (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab (ε := Empty) env e want s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_fuel __k env e want s := by
  unfold KayoProg.run
  rw [elab_request_eval]
  cases __kayo_fn_elab_fuel __k env e want s <;> rfl


theorem elab_args_zero (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) :
    __kayo_fn_elab_args_fuel 0 env es ps s = .timeout := rfl

theorem elab_args_raw_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_args env es ps s) =
      tagOutcome kayo_elabOut.ret_elab_args (KayoProg.run (__kayo_body_elab_args env es ps s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_args env es ps s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_args

theorem elab_args_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) :
    __kayo_fn_elab_args_fuel (__k + 1) env es ps s = KayoProg.run (__kayo_body_elab_args env es ps s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_args_fuel
  rw [elab_args_raw_succ]
  cases KayoProg.run (__kayo_body_elab_args env es ps s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_args_dispatch (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_args env es ps s) = tagOutcome kayo_elabOut.ret_elab_args (__kayo_fn_elab_args_fuel __k env es ps s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_args_raw_succ, elab_args_succ]

theorem elab_args_return_tag (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_args env es ps s) = .ok __out) :
    ∃ __v : (Except String ((List KExpr) × Elab)), __out = .ret_elab_args __v ∧ __kayo_fn_elab_args_fuel __k env es ps s = .ok __v := by
  rw [elab_args_dispatch] at __h
  cases __r : __kayo_fn_elab_args_fuel __k env es ps s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_args_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_args (ε := ε) env es ps s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_args_fuel __k env es ps s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_args_dispatch]
  cases __kayo_fn_elab_args_fuel __k env es ps s <;> rfl

theorem elab_args_request_run (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_args (ε := Empty) env es ps s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_args_fuel __k env es ps s := by
  unfold KayoProg.run
  rw [elab_args_request_eval]
  cases __kayo_fn_elab_args_fuel __k env es ps s <;> rfl


theorem elab_arms_zero (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    __kayo_fn_elab_arms_fuel 0 env arms rows x t want sofar s = .timeout := rfl

theorem elab_arms_raw_succ (__k : Nat) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_arms env arms rows x t want sofar s) =
      tagOutcome kayo_elabOut.ret_elab_arms (KayoProg.run (__kayo_body_elab_arms env arms rows x t want sofar s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_arms env arms rows x t want sofar s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_arms

theorem elab_arms_succ (__k : Nat) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    __kayo_fn_elab_arms_fuel (__k + 1) env arms rows x t want sofar s = KayoProg.run (__kayo_body_elab_arms env arms rows x t want sofar s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_arms_fuel
  rw [elab_arms_raw_succ]
  cases KayoProg.run (__kayo_body_elab_arms env arms rows x t want sofar s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_arms_dispatch (__k : Nat) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_arms env arms rows x t want sofar s) = tagOutcome kayo_elabOut.ret_elab_arms (__kayo_fn_elab_arms_fuel __k env arms rows x t want sofar s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_arms_raw_succ, elab_arms_succ]

theorem elab_arms_return_tag (__k : Nat) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_arms env arms rows x t want sofar s) = .ok __out) :
    ∃ __v : (Except String ((List KMatchArm) × ((Option KType) × Elab))), __out = .ret_elab_arms __v ∧ __kayo_fn_elab_arms_fuel __k env arms rows x t want sofar s = .ok __v := by
  rw [elab_arms_dispatch] at __h
  cases __r : __kayo_fn_elab_arms_fuel __k env arms rows x t want sofar s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_arms_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_arms (ε := ε) env arms rows x t want sofar s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_arms_fuel __k env arms rows x t want sofar s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_arms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_arms_dispatch]
  cases __kayo_fn_elab_arms_fuel __k env arms rows x t want sofar s <;> rfl

theorem elab_arms_request_run (__k : Nat) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_arms (ε := Empty) env arms rows x t want sofar s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_arms_fuel __k env arms rows x t want sofar s := by
  unfold KayoProg.run
  rw [elab_arms_request_eval]
  cases __kayo_fn_elab_arms_fuel __k env arms rows x t want sofar s <;> rfl


theorem elab_at_zero (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) :
    __kayo_fn_elab_at_fuel 0 env es params ret want same s = .timeout := rfl

theorem elab_at_raw_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_at env es params ret want same s) =
      tagOutcome kayo_elabOut.ret_elab_at (KayoProg.run (__kayo_body_elab_at env es params ret want same s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_at env es params ret want same s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_at

theorem elab_at_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) :
    __kayo_fn_elab_at_fuel (__k + 1) env es params ret want same s = KayoProg.run (__kayo_body_elab_at env es params ret want same s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_at_fuel
  rw [elab_at_raw_succ]
  cases KayoProg.run (__kayo_body_elab_at env es params ret want same s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_at_dispatch (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_at env es params ret want same s) = tagOutcome kayo_elabOut.ret_elab_at (__kayo_fn_elab_at_fuel __k env es params ret want same s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_at_raw_succ, elab_at_succ]

theorem elab_at_return_tag (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_at env es params ret want same s) = .ok __out) :
    ∃ __v : (Except String ((List KExpr) × (KType × Elab))), __out = .ret_elab_at __v ∧ __kayo_fn_elab_at_fuel __k env es params ret want same s = .ok __v := by
  rw [elab_at_dispatch] at __h
  cases __r : __kayo_fn_elab_at_fuel __k env es params ret want same s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_at_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_at (ε := ε) env es params ret want same s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_at_fuel __k env es params ret want same s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_at KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_at_dispatch]
  cases __kayo_fn_elab_at_fuel __k env es params ret want same s <;> rfl

theorem elab_at_request_run (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) :
    KayoProg.run (__kayo_req_elab_at (ε := Empty) env es params ret want same s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_at_fuel __k env es params ret want same s := by
  unfold KayoProg.run
  rw [elab_at_request_eval]
  cases __kayo_fn_elab_at_fuel __k env es params ret want same s <;> rfl


theorem elab_block_zero (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_block_fuel 0 env b want s = .timeout := rfl

theorem elab_block_raw_succ (__k : Nat) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_block env b want s) =
      tagOutcome kayo_elabOut.ret_elab_block (KayoProg.run (__kayo_body_elab_block env b want s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_block env b want s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_block

theorem elab_block_succ (__k : Nat) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_block_fuel (__k + 1) env b want s = KayoProg.run (__kayo_body_elab_block env b want s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_block_fuel
  rw [elab_block_raw_succ]
  cases KayoProg.run (__kayo_body_elab_block env b want s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_block_dispatch (__k : Nat) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_block env b want s) = tagOutcome kayo_elabOut.ret_elab_block (__kayo_fn_elab_block_fuel __k env b want s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_block_raw_succ, elab_block_succ]

theorem elab_block_return_tag (__k : Nat) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_block env b want s) = .ok __out) :
    ∃ __v : (Except String (KBlock × (KType × Elab))), __out = .ret_elab_block __v ∧ __kayo_fn_elab_block_fuel __k env b want s = .ok __v := by
  rw [elab_block_dispatch] at __h
  cases __r : __kayo_fn_elab_block_fuel __k env b want s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_block_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_block (ε := ε) env b want s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_block_fuel __k env b want s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_block_dispatch]
  cases __kayo_fn_elab_block_fuel __k env b want s <;> rfl

theorem elab_block_request_run (__k : Nat) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_block (ε := Empty) env b want s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_block_fuel __k env b want s := by
  unfold KayoProg.run
  rw [elab_block_request_eval]
  cases __kayo_fn_elab_block_fuel __k env b want s <;> rfl


theorem elab_bools_zero (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) :
    __kayo_fn_elab_bools_fuel 0 env a b after s = .timeout := rfl

theorem elab_bools_raw_succ (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_bools env a b after s) =
      tagOutcome kayo_elabOut.ret_elab_bools (KayoProg.run (__kayo_body_elab_bools env a b after s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_bools env a b after s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_bools

theorem elab_bools_succ (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) :
    __kayo_fn_elab_bools_fuel (__k + 1) env a b after s = KayoProg.run (__kayo_body_elab_bools env a b after s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_bools_fuel
  rw [elab_bools_raw_succ]
  cases KayoProg.run (__kayo_body_elab_bools env a b after s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_bools_dispatch (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_bools env a b after s) = tagOutcome kayo_elabOut.ret_elab_bools (__kayo_fn_elab_bools_fuel __k env a b after s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_bools_raw_succ, elab_bools_succ]

theorem elab_bools_return_tag (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_bools env a b after s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KExpr × Elab))), __out = .ret_elab_bools __v ∧ __kayo_fn_elab_bools_fuel __k env a b after s = .ok __v := by
  rw [elab_bools_dispatch] at __h
  cases __r : __kayo_fn_elab_bools_fuel __k env a b after s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_bools_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_bools (ε := ε) env a b after s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_bools_fuel __k env a b after s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_bools KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_bools_dispatch]
  cases __kayo_fn_elab_bools_fuel __k env a b after s <;> rfl

theorem elab_bools_request_run (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_bools (ε := Empty) env a b after s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_bools_fuel __k env a b after s := by
  unfold KayoProg.run
  rw [elab_bools_request_eval]
  cases __kayo_fn_elab_bools_fuel __k env a b after s <;> rfl


theorem elab_branch_zero (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    __kayo_fn_elab_branch_fuel 0 env e want sofar s = .timeout := rfl

theorem elab_branch_raw_succ (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_branch env e want sofar s) =
      tagOutcome kayo_elabOut.ret_elab_branch (KayoProg.run (__kayo_body_elab_branch env e want sofar s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_branch env e want sofar s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_branch

theorem elab_branch_succ (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    __kayo_fn_elab_branch_fuel (__k + 1) env e want sofar s = KayoProg.run (__kayo_body_elab_branch env e want sofar s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_branch_fuel
  rw [elab_branch_raw_succ]
  cases KayoProg.run (__kayo_body_elab_branch env e want sofar s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_branch_dispatch (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_branch env e want sofar s) = tagOutcome kayo_elabOut.ret_elab_branch (__kayo_fn_elab_branch_fuel __k env e want sofar s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_branch_raw_succ, elab_branch_succ]

theorem elab_branch_return_tag (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_branch env e want sofar s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KType × Elab))), __out = .ret_elab_branch __v ∧ __kayo_fn_elab_branch_fuel __k env e want sofar s = .ok __v := by
  rw [elab_branch_dispatch] at __h
  cases __r : __kayo_fn_elab_branch_fuel __k env e want sofar s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_branch_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_branch (ε := ε) env e want sofar s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_branch_fuel __k env e want sofar s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_branch KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_branch_dispatch]
  cases __kayo_fn_elab_branch_fuel __k env e want sofar s <;> rfl

theorem elab_branch_request_run (__k : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_branch (ε := Empty) env e want sofar s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_branch_fuel __k env e want sofar s := by
  unfold KayoProg.run
  rw [elab_branch_request_eval]
  cases __kayo_fn_elab_branch_fuel __k env e want sofar s <;> rfl


theorem elab_call_zero (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_call_fuel 0 env sig ts «given» es want s = .timeout := rfl

theorem elab_call_raw_succ (__k : Nat) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_call env sig ts «given» es want s) =
      tagOutcome kayo_elabOut.ret_elab_call (KayoProg.run (__kayo_body_elab_call env sig ts «given» es want s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_call env sig ts «given» es want s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_call

theorem elab_call_succ (__k : Nat) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_call_fuel (__k + 1) env sig ts «given» es want s = KayoProg.run (__kayo_body_elab_call env sig ts «given» es want s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_call_fuel
  rw [elab_call_raw_succ]
  cases KayoProg.run (__kayo_body_elab_call env sig ts «given» es want s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_call_dispatch (__k : Nat) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_call env sig ts «given» es want s) = tagOutcome kayo_elabOut.ret_elab_call (__kayo_fn_elab_call_fuel __k env sig ts «given» es want s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_call_raw_succ, elab_call_succ]

theorem elab_call_return_tag (__k : Nat) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_call env sig ts «given» es want s) = .ok __out) :
    ∃ __v : (Except String ((List KExpr) × (KType × Elab))), __out = .ret_elab_call __v ∧ __kayo_fn_elab_call_fuel __k env sig ts «given» es want s = .ok __v := by
  rw [elab_call_dispatch] at __h
  cases __r : __kayo_fn_elab_call_fuel __k env sig ts «given» es want s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_call_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_call (ε := ε) env sig ts «given» es want s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_call_fuel __k env sig ts «given» es want s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_call_dispatch]
  cases __kayo_fn_elab_call_fuel __k env sig ts «given» es want s <;> rfl

theorem elab_call_request_run (__k : Nat) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_call (ε := Empty) env sig ts «given» es want s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_call_fuel __k env sig ts «given» es want s := by
  unfold KayoProg.run
  rw [elab_call_request_eval]
  cases __kayo_fn_elab_call_fuel __k env sig ts «given» es want s <;> rfl


theorem elab_each_zero (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) :
    __kayo_fn_elab_each_fuel 0 env es wants s = .timeout := rfl

theorem elab_each_raw_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_each env es wants s) =
      tagOutcome kayo_elabOut.ret_elab_each (KayoProg.run (__kayo_body_elab_each env es wants s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_each env es wants s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_each

theorem elab_each_succ (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) :
    __kayo_fn_elab_each_fuel (__k + 1) env es wants s = KayoProg.run (__kayo_body_elab_each env es wants s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_each_fuel
  rw [elab_each_raw_succ]
  cases KayoProg.run (__kayo_body_elab_each env es wants s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_each_dispatch (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_each env es wants s) = tagOutcome kayo_elabOut.ret_elab_each (__kayo_fn_elab_each_fuel __k env es wants s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_each_raw_succ, elab_each_succ]

theorem elab_each_return_tag (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_each env es wants s) = .ok __out) :
    ∃ __v : (Except String ((List KExpr) × ((List KType) × Elab))), __out = .ret_elab_each __v ∧ __kayo_fn_elab_each_fuel __k env es wants s = .ok __v := by
  rw [elab_each_dispatch] at __h
  cases __r : __kayo_fn_elab_each_fuel __k env es wants s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_each_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_each (ε := ε) env es wants s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_each_fuel __k env es wants s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_each KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_each_dispatch]
  cases __kayo_fn_elab_each_fuel __k env es wants s <;> rfl

theorem elab_each_request_run (__k : Nat) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) :
    KayoProg.run (__kayo_req_elab_each (ε := Empty) env es wants s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_each_fuel __k env es wants s := by
  unfold KayoProg.run
  rw [elab_each_request_eval]
  cases __kayo_fn_elab_each_fuel __k env es wants s <;> rfl


theorem elab_each_init_zero (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) :
    __kayo_fn_elab_each_init_fuel 0 env fs ds whole s = .timeout := rfl

theorem elab_each_init_raw_succ (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_each_init env fs ds whole s) =
      tagOutcome kayo_elabOut.ret_elab_each_init (KayoProg.run (__kayo_body_elab_each_init env fs ds whole s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_each_init env fs ds whole s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_each_init

theorem elab_each_init_succ (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) :
    __kayo_fn_elab_each_init_fuel (__k + 1) env fs ds whole s = KayoProg.run (__kayo_body_elab_each_init env fs ds whole s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_each_init_fuel
  rw [elab_each_init_raw_succ]
  cases KayoProg.run (__kayo_body_elab_each_init env fs ds whole s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_each_init_dispatch (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_each_init env fs ds whole s) = tagOutcome kayo_elabOut.ret_elab_each_init (__kayo_fn_elab_each_init_fuel __k env fs ds whole s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_each_init_raw_succ, elab_each_init_succ]

theorem elab_each_init_return_tag (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_each_init env fs ds whole s) = .ok __out) :
    ∃ __v : (Except String ((List KFieldInit) × Elab)), __out = .ret_elab_each_init __v ∧ __kayo_fn_elab_each_init_fuel __k env fs ds whole s = .ok __v := by
  rw [elab_each_init_dispatch] at __h
  cases __r : __kayo_fn_elab_each_init_fuel __k env fs ds whole s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_each_init_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_each_init (ε := ε) env fs ds whole s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_each_init_fuel __k env fs ds whole s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_each_init KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_each_init_dispatch]
  cases __kayo_fn_elab_each_init_fuel __k env fs ds whole s <;> rfl

theorem elab_each_init_request_run (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) :
    KayoProg.run (__kayo_req_elab_each_init (ε := Empty) env fs ds whole s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_each_init_fuel __k env fs ds whole s := by
  unfold KayoProg.run
  rw [elab_each_init_request_eval]
  cases __kayo_fn_elab_each_init_fuel __k env fs ds whole s <;> rfl


theorem elab_elems_zero (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    __kayo_fn_elab_elems_fuel 0 env es want sofar s = .timeout := rfl

theorem elab_elems_raw_succ (__k : Nat) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_elems env es want sofar s) =
      tagOutcome kayo_elabOut.ret_elab_elems (KayoProg.run (__kayo_body_elab_elems env es want sofar s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_elems env es want sofar s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_elems

theorem elab_elems_succ (__k : Nat) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    __kayo_fn_elab_elems_fuel (__k + 1) env es want sofar s = KayoProg.run (__kayo_body_elab_elems env es want sofar s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_elems_fuel
  rw [elab_elems_raw_succ]
  cases KayoProg.run (__kayo_body_elab_elems env es want sofar s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_elems_dispatch (__k : Nat) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_elems env es want sofar s) = tagOutcome kayo_elabOut.ret_elab_elems (__kayo_fn_elab_elems_fuel __k env es want sofar s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_elems_raw_succ, elab_elems_succ]

theorem elab_elems_return_tag (__k : Nat) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_elems env es want sofar s) = .ok __out) :
    ∃ __v : (Except String ((List KListElem) × ((Option KType) × Elab))), __out = .ret_elab_elems __v ∧ __kayo_fn_elab_elems_fuel __k env es want sofar s = .ok __v := by
  rw [elab_elems_dispatch] at __h
  cases __r : __kayo_fn_elab_elems_fuel __k env es want sofar s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_elems_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_elems (ε := ε) env es want sofar s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_elems_fuel __k env es want sofar s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_elems KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_elems_dispatch]
  cases __kayo_fn_elab_elems_fuel __k env es want sofar s <;> rfl

theorem elab_elems_request_run (__k : Nat) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_elems (ε := Empty) env es want sofar s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_elems_fuel __k env es want sofar s := by
  unfold KayoProg.run
  rw [elab_elems_request_eval]
  cases __kayo_fn_elab_elems_fuel __k env es want sofar s <;> rfl


theorem elab_fold_zero (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_fold_fuel 0 env xs init f want s = .timeout := rfl

theorem elab_fold_raw_succ (__k : Nat) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_fold env xs init f want s) =
      tagOutcome kayo_elabOut.ret_elab_fold (KayoProg.run (__kayo_body_elab_fold env xs init f want s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_fold env xs init f want s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_fold

theorem elab_fold_succ (__k : Nat) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_fold_fuel (__k + 1) env xs init f want s = KayoProg.run (__kayo_body_elab_fold env xs init f want s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_fold_fuel
  rw [elab_fold_raw_succ]
  cases KayoProg.run (__kayo_body_elab_fold env xs init f want s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_fold_dispatch (__k : Nat) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_fold env xs init f want s) = tagOutcome kayo_elabOut.ret_elab_fold (__kayo_fn_elab_fold_fuel __k env xs init f want s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_fold_raw_succ, elab_fold_succ]

theorem elab_fold_return_tag (__k : Nat) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_fold env xs init f want s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KType × Elab))), __out = .ret_elab_fold __v ∧ __kayo_fn_elab_fold_fuel __k env xs init f want s = .ok __v := by
  rw [elab_fold_dispatch] at __h
  cases __r : __kayo_fn_elab_fold_fuel __k env xs init f want s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_fold_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_fold (ε := ε) env xs init f want s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_fold_fuel __k env xs init f want s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_fold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_fold_dispatch]
  cases __kayo_fn_elab_fold_fuel __k env xs init f want s <;> rfl

theorem elab_fold_request_run (__k : Nat) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_fold (ε := Empty) env xs init f want s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_fold_fuel __k env xs init f want s := by
  unfold KayoProg.run
  rw [elab_fold_request_eval]
  cases __kayo_fn_elab_fold_fuel __k env xs init f want s <;> rfl


theorem elab_handlers_zero (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) :
    __kayo_fn_elab_handlers_fuel 0 env arms m s = .timeout := rfl

theorem elab_handlers_raw_succ (__k : Nat) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_handlers env arms m s) =
      tagOutcome kayo_elabOut.ret_elab_handlers (KayoProg.run (__kayo_body_elab_handlers env arms m s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_handlers env arms m s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_handlers

theorem elab_handlers_succ (__k : Nat) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) :
    __kayo_fn_elab_handlers_fuel (__k + 1) env arms m s = KayoProg.run (__kayo_body_elab_handlers env arms m s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_handlers_fuel
  rw [elab_handlers_raw_succ]
  cases KayoProg.run (__kayo_body_elab_handlers env arms m s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_handlers_dispatch (__k : Nat) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_handlers env arms m s) = tagOutcome kayo_elabOut.ret_elab_handlers (__kayo_fn_elab_handlers_fuel __k env arms m s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_handlers_raw_succ, elab_handlers_succ]

theorem elab_handlers_return_tag (__k : Nat) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_handlers env arms m s) = .ok __out) :
    ∃ __v : (Except String ((List KHandleArm) × Elab)), __out = .ret_elab_handlers __v ∧ __kayo_fn_elab_handlers_fuel __k env arms m s = .ok __v := by
  rw [elab_handlers_dispatch] at __h
  cases __r : __kayo_fn_elab_handlers_fuel __k env arms m s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_handlers_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_handlers (ε := ε) env arms m s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_handlers_fuel __k env arms m s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_handlers KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_handlers_dispatch]
  cases __kayo_fn_elab_handlers_fuel __k env arms m s <;> rfl

theorem elab_handlers_request_run (__k : Nat) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) :
    KayoProg.run (__kayo_req_elab_handlers (ε := Empty) env arms m s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_handlers_fuel __k env arms m s := by
  unfold KayoProg.run
  rw [elab_handlers_request_eval]
  cases __kayo_fn_elab_handlers_fuel __k env arms m s <;> rfl


theorem elab_inits_zero (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) :
    __kayo_fn_elab_inits_fuel 0 env fs ds whole spread s = .timeout := rfl

theorem elab_inits_raw_succ (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_inits env fs ds whole spread s) =
      tagOutcome kayo_elabOut.ret_elab_inits (KayoProg.run (__kayo_body_elab_inits env fs ds whole spread s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_inits env fs ds whole spread s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_inits

theorem elab_inits_succ (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) :
    __kayo_fn_elab_inits_fuel (__k + 1) env fs ds whole spread s = KayoProg.run (__kayo_body_elab_inits env fs ds whole spread s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_inits_fuel
  rw [elab_inits_raw_succ]
  cases KayoProg.run (__kayo_body_elab_inits env fs ds whole spread s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_inits_dispatch (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_inits env fs ds whole spread s) = tagOutcome kayo_elabOut.ret_elab_inits (__kayo_fn_elab_inits_fuel __k env fs ds whole spread s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_inits_raw_succ, elab_inits_succ]

theorem elab_inits_return_tag (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_inits env fs ds whole spread s) = .ok __out) :
    ∃ __v : (Except String ((List KFieldInit) × Elab)), __out = .ret_elab_inits __v ∧ __kayo_fn_elab_inits_fuel __k env fs ds whole spread s = .ok __v := by
  rw [elab_inits_dispatch] at __h
  cases __r : __kayo_fn_elab_inits_fuel __k env fs ds whole spread s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_inits_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_inits (ε := ε) env fs ds whole spread s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_inits_fuel __k env fs ds whole spread s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_inits_dispatch]
  cases __kayo_fn_elab_inits_fuel __k env fs ds whole spread s <;> rfl

theorem elab_inits_request_run (__k : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) :
    KayoProg.run (__kayo_req_elab_inits (ε := Empty) env fs ds whole spread s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_inits_fuel __k env fs ds whole spread s := by
  unfold KayoProg.run
  rw [elab_inits_request_eval]
  cases __kayo_fn_elab_inits_fuel __k env fs ds whole spread s <;> rfl


theorem elab_lambda_zero (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_lambda_fuel 0 env ps b want s = .timeout := rfl

theorem elab_lambda_raw_succ (__k : Nat) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_lambda env ps b want s) =
      tagOutcome kayo_elabOut.ret_elab_lambda (KayoProg.run (__kayo_body_elab_lambda env ps b want s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_lambda env ps b want s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_lambda

theorem elab_lambda_succ (__k : Nat) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_lambda_fuel (__k + 1) env ps b want s = KayoProg.run (__kayo_body_elab_lambda env ps b want s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_lambda_fuel
  rw [elab_lambda_raw_succ]
  cases KayoProg.run (__kayo_body_elab_lambda env ps b want s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_lambda_dispatch (__k : Nat) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_lambda env ps b want s) = tagOutcome kayo_elabOut.ret_elab_lambda (__kayo_fn_elab_lambda_fuel __k env ps b want s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_lambda_raw_succ, elab_lambda_succ]

theorem elab_lambda_return_tag (__k : Nat) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_lambda env ps b want s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KType × Elab))), __out = .ret_elab_lambda __v ∧ __kayo_fn_elab_lambda_fuel __k env ps b want s = .ok __v := by
  rw [elab_lambda_dispatch] at __h
  cases __r : __kayo_fn_elab_lambda_fuel __k env ps b want s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_lambda_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_lambda (ε := ε) env ps b want s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_lambda_fuel __k env ps b want s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_lambda KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_lambda_dispatch]
  cases __kayo_fn_elab_lambda_fuel __k env ps b want s <;> rfl

theorem elab_lambda_request_run (__k : Nat) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_lambda (ε := Empty) env ps b want s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_lambda_fuel __k env ps b want s := by
  unfold KayoProg.run
  rw [elab_lambda_request_eval]
  cases __kayo_fn_elab_lambda_fuel __k env ps b want s <;> rfl


theorem elab_machine_zero (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) :
    __kayo_fn_elab_machine_fuel 0 env n ts fs s = .timeout := rfl

theorem elab_machine_raw_succ (__k : Nat) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_machine env n ts fs s) =
      tagOutcome kayo_elabOut.ret_elab_machine (KayoProg.run (__kayo_body_elab_machine env n ts fs s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_machine env n ts fs s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_machine

theorem elab_machine_succ (__k : Nat) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) :
    __kayo_fn_elab_machine_fuel (__k + 1) env n ts fs s = KayoProg.run (__kayo_body_elab_machine env n ts fs s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_machine_fuel
  rw [elab_machine_raw_succ]
  cases KayoProg.run (__kayo_body_elab_machine env n ts fs s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_machine_dispatch (__k : Nat) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_machine env n ts fs s) = tagOutcome kayo_elabOut.ret_elab_machine (__kayo_fn_elab_machine_fuel __k env n ts fs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_machine_raw_succ, elab_machine_succ]

theorem elab_machine_return_tag (__k : Nat) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_machine env n ts fs s) = .ok __out) :
    ∃ __v : (Except String (KType × ((List KFieldInit) × Elab))), __out = .ret_elab_machine __v ∧ __kayo_fn_elab_machine_fuel __k env n ts fs s = .ok __v := by
  rw [elab_machine_dispatch] at __h
  cases __r : __kayo_fn_elab_machine_fuel __k env n ts fs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_machine_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_machine (ε := ε) env n ts fs s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_machine_fuel __k env n ts fs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_machine KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_machine_dispatch]
  cases __kayo_fn_elab_machine_fuel __k env n ts fs s <;> rfl

theorem elab_machine_request_run (__k : Nat) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_machine (ε := Empty) env n ts fs s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_machine_fuel __k env n ts fs s := by
  unfold KayoProg.run
  rw [elab_machine_request_eval]
  cases __kayo_fn_elab_machine_fuel __k env n ts fs s <;> rfl


theorem elab_operation_zero (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_operation_fuel 0 env n op «given» es want s = .timeout := rfl

theorem elab_operation_raw_succ (__k : Nat) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_operation env n op «given» es want s) =
      tagOutcome kayo_elabOut.ret_elab_operation (KayoProg.run (__kayo_body_elab_operation env n op «given» es want s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_operation env n op «given» es want s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_operation

theorem elab_operation_succ (__k : Nat) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    __kayo_fn_elab_operation_fuel (__k + 1) env n op «given» es want s = KayoProg.run (__kayo_body_elab_operation env n op «given» es want s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_operation_fuel
  rw [elab_operation_raw_succ]
  cases KayoProg.run (__kayo_body_elab_operation env n op «given» es want s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_operation_dispatch (__k : Nat) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_operation env n op «given» es want s) = tagOutcome kayo_elabOut.ret_elab_operation (__kayo_fn_elab_operation_fuel __k env n op «given» es want s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_operation_raw_succ, elab_operation_succ]

theorem elab_operation_return_tag (__k : Nat) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_operation env n op «given» es want s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KType × Elab))), __out = .ret_elab_operation __v ∧ __kayo_fn_elab_operation_fuel __k env n op «given» es want s = .ok __v := by
  rw [elab_operation_dispatch] at __h
  cases __r : __kayo_fn_elab_operation_fuel __k env n op «given» es want s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_operation_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_operation (ε := ε) env n op «given» es want s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_operation_fuel __k env n op «given» es want s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_operation KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_operation_dispatch]
  cases __kayo_fn_elab_operation_fuel __k env n op «given» es want s <;> rfl

theorem elab_operation_request_run (__k : Nat) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_operation (ε := Empty) env n op «given» es want s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_operation_fuel __k env n op «given» es want s := by
  unfold KayoProg.run
  rw [elab_operation_request_eval]
  cases __kayo_fn_elab_operation_fuel __k env n op «given» es want s <;> rfl


theorem elab_opt_where_zero (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) :
    __kayo_fn_elab_opt_where_fuel 0 env b ret s = .timeout := rfl

theorem elab_opt_where_raw_succ (__k : Nat) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_opt_where env b ret s) =
      tagOutcome kayo_elabOut.ret_elab_opt_where (KayoProg.run (__kayo_body_elab_opt_where env b ret s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_opt_where env b ret s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_opt_where

theorem elab_opt_where_succ (__k : Nat) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) :
    __kayo_fn_elab_opt_where_fuel (__k + 1) env b ret s = KayoProg.run (__kayo_body_elab_opt_where env b ret s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_opt_where_fuel
  rw [elab_opt_where_raw_succ]
  cases KayoProg.run (__kayo_body_elab_opt_where env b ret s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_opt_where_dispatch (__k : Nat) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_opt_where env b ret s) = tagOutcome kayo_elabOut.ret_elab_opt_where (__kayo_fn_elab_opt_where_fuel __k env b ret s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_opt_where_raw_succ, elab_opt_where_succ]

theorem elab_opt_where_return_tag (__k : Nat) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_opt_where env b ret s) = .ok __out) :
    ∃ __v : (Except String ((Option KBlock) × (VerifyEnv × Elab))), __out = .ret_elab_opt_where __v ∧ __kayo_fn_elab_opt_where_fuel __k env b ret s = .ok __v := by
  rw [elab_opt_where_dispatch] at __h
  cases __r : __kayo_fn_elab_opt_where_fuel __k env b ret s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_opt_where_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_opt_where (ε := ε) env b ret s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_opt_where_fuel __k env b ret s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_opt_where KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_opt_where_dispatch]
  cases __kayo_fn_elab_opt_where_fuel __k env b ret s <;> rfl

theorem elab_opt_where_request_run (__k : Nat) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_opt_where (ε := Empty) env b ret s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_opt_where_fuel __k env b ret s := by
  unfold KayoProg.run
  rw [elab_opt_where_request_eval]
  cases __kayo_fn_elab_opt_where_fuel __k env b ret s <;> rfl


theorem elab_pair_zero (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) :
    __kayo_fn_elab_pair_fuel 0 env a b kind s = .timeout := rfl

theorem elab_pair_raw_succ (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_pair env a b kind s) =
      tagOutcome kayo_elabOut.ret_elab_pair (KayoProg.run (__kayo_body_elab_pair env a b kind s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_pair env a b kind s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_pair

theorem elab_pair_succ (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) :
    __kayo_fn_elab_pair_fuel (__k + 1) env a b kind s = KayoProg.run (__kayo_body_elab_pair env a b kind s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_pair_fuel
  rw [elab_pair_raw_succ]
  cases KayoProg.run (__kayo_body_elab_pair env a b kind s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_pair_dispatch (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_pair env a b kind s) = tagOutcome kayo_elabOut.ret_elab_pair (__kayo_fn_elab_pair_fuel __k env a b kind s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_pair_raw_succ, elab_pair_succ]

theorem elab_pair_return_tag (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_pair env a b kind s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KExpr × (KType × Elab)))), __out = .ret_elab_pair __v ∧ __kayo_fn_elab_pair_fuel __k env a b kind s = .ok __v := by
  rw [elab_pair_dispatch] at __h
  cases __r : __kayo_fn_elab_pair_fuel __k env a b kind s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_pair_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_pair (ε := ε) env a b kind s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_pair_fuel __k env a b kind s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_pair KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_pair_dispatch]
  cases __kayo_fn_elab_pair_fuel __k env a b kind s <;> rfl

theorem elab_pair_request_run (__k : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_pair (ε := Empty) env a b kind s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_pair_fuel __k env a b kind s := by
  unfold KayoProg.run
  rw [elab_pair_request_eval]
  cases __kayo_fn_elab_pair_fuel __k env a b kind s <;> rfl


theorem elab_quantified_zero (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) :
    __kayo_fn_elab_quantified_fuel 0 env x xs p s = .timeout := rfl

theorem elab_quantified_raw_succ (__k : Nat) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_quantified env x xs p s) =
      tagOutcome kayo_elabOut.ret_elab_quantified (KayoProg.run (__kayo_body_elab_quantified env x xs p s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_quantified env x xs p s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_quantified

theorem elab_quantified_succ (__k : Nat) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) :
    __kayo_fn_elab_quantified_fuel (__k + 1) env x xs p s = KayoProg.run (__kayo_body_elab_quantified env x xs p s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_quantified_fuel
  rw [elab_quantified_raw_succ]
  cases KayoProg.run (__kayo_body_elab_quantified env x xs p s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_quantified_dispatch (__k : Nat) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_quantified env x xs p s) = tagOutcome kayo_elabOut.ret_elab_quantified (__kayo_fn_elab_quantified_fuel __k env x xs p s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_quantified_raw_succ, elab_quantified_succ]

theorem elab_quantified_return_tag (__k : Nat) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_quantified env x xs p s) = .ok __out) :
    ∃ __v : (Except String (KExpr × Elab)), __out = .ret_elab_quantified __v ∧ __kayo_fn_elab_quantified_fuel __k env x xs p s = .ok __v := by
  rw [elab_quantified_dispatch] at __h
  cases __r : __kayo_fn_elab_quantified_fuel __k env x xs p s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_quantified_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_quantified (ε := ε) env x xs p s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_quantified_fuel __k env x xs p s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_quantified KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_quantified_dispatch]
  cases __kayo_fn_elab_quantified_fuel __k env x xs p s <;> rfl

theorem elab_quantified_request_run (__k : Nat) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) :
    KayoProg.run (__kayo_req_elab_quantified (ε := Empty) env x xs p s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_quantified_fuel __k env x xs p s := by
  unfold KayoProg.run
  rw [elab_quantified_request_eval]
  cases __kayo_fn_elab_quantified_fuel __k env x xs p s <;> rfl


theorem elab_stmt_zero (env : VerifyEnv) (st : KStmt) (s : Elab) :
    __kayo_fn_elab_stmt_fuel 0 env st s = .timeout := rfl

theorem elab_stmt_raw_succ (__k : Nat) (env : VerifyEnv) (st : KStmt) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_stmt env st s) =
      tagOutcome kayo_elabOut.ret_elab_stmt (KayoProg.run (__kayo_body_elab_stmt env st s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_stmt env st s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_stmt

theorem elab_stmt_succ (__k : Nat) (env : VerifyEnv) (st : KStmt) (s : Elab) :
    __kayo_fn_elab_stmt_fuel (__k + 1) env st s = KayoProg.run (__kayo_body_elab_stmt env st s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_stmt_fuel
  rw [elab_stmt_raw_succ]
  cases KayoProg.run (__kayo_body_elab_stmt env st s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_stmt_dispatch (__k : Nat) (env : VerifyEnv) (st : KStmt) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_stmt env st s) = tagOutcome kayo_elabOut.ret_elab_stmt (__kayo_fn_elab_stmt_fuel __k env st s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_stmt_raw_succ, elab_stmt_succ]

theorem elab_stmt_return_tag (__k : Nat) (env : VerifyEnv) (st : KStmt) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_stmt env st s) = .ok __out) :
    ∃ __v : (Except String (KStmt × (VerifyEnv × Elab))), __out = .ret_elab_stmt __v ∧ __kayo_fn_elab_stmt_fuel __k env st s = .ok __v := by
  rw [elab_stmt_dispatch] at __h
  cases __r : __kayo_fn_elab_stmt_fuel __k env st s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_stmt_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (st : KStmt) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_stmt (ε := ε) env st s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_stmt_fuel __k env st s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_stmt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_stmt_dispatch]
  cases __kayo_fn_elab_stmt_fuel __k env st s <;> rfl

theorem elab_stmt_request_run (__k : Nat) (env : VerifyEnv) (st : KStmt) (s : Elab) :
    KayoProg.run (__kayo_req_elab_stmt (ε := Empty) env st s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_stmt_fuel __k env st s := by
  unfold KayoProg.run
  rw [elab_stmt_request_eval]
  cases __kayo_fn_elab_stmt_fuel __k env st s <;> rfl


theorem elab_where_zero (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) :
    __kayo_fn_elab_where_fuel 0 env b ret s = .timeout := rfl

theorem elab_where_raw_succ (__k : Nat) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_elab_where env b ret s) =
      tagOutcome kayo_elabOut.ret_elab_where (KayoProg.run (__kayo_body_elab_where env b ret s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elab_where env b ret s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_elab_where

theorem elab_where_succ (__k : Nat) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) :
    __kayo_fn_elab_where_fuel (__k + 1) env b ret s = KayoProg.run (__kayo_body_elab_where env b ret s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_elab_where_fuel
  rw [elab_where_raw_succ]
  cases KayoProg.run (__kayo_body_elab_where env b ret s) (runFuel kayo_elab_step __k) <;> rfl

theorem elab_where_dispatch (__k : Nat) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_elab_where env b ret s) = tagOutcome kayo_elabOut.ret_elab_where (__kayo_fn_elab_where_fuel __k env b ret s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elab_where_raw_succ, elab_where_succ]

theorem elab_where_return_tag (__k : Nat) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_elab_where env b ret s) = .ok __out) :
    ∃ __v : (Except String (KBlock × (VerifyEnv × Elab))), __out = .ret_elab_where __v ∧ __kayo_fn_elab_where_fuel __k env b ret s = .ok __v := by
  rw [elab_where_dispatch] at __h
  cases __r : __kayo_fn_elab_where_fuel __k env b ret s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elab_where_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_elab_where (ε := ε) env b ret s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_elab_where_fuel __k env b ret s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elab_where KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elab_where_dispatch]
  cases __kayo_fn_elab_where_fuel __k env b ret s <;> rfl

theorem elab_where_request_run (__k : Nat) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_elab_where (ε := Empty) env b ret s) (runFuel kayo_elab_step __k) = __kayo_fn_elab_where_fuel __k env b ret s := by
  unfold KayoProg.run
  rw [elab_where_request_eval]
  cases __kayo_fn_elab_where_fuel __k env b ret s <;> rfl


theorem fold_type_zero (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) :
    __kayo_fn_fold_type_fuel 0 env a acc f s = .timeout := rfl

theorem fold_type_raw_succ (__k : Nat) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_fold_type env a acc f s) =
      tagOutcome kayo_elabOut.ret_fold_type (KayoProg.run (__kayo_body_fold_type env a acc f s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fold_type env a acc f s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_fold_type

theorem fold_type_succ (__k : Nat) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) :
    __kayo_fn_fold_type_fuel (__k + 1) env a acc f s = KayoProg.run (__kayo_body_fold_type env a acc f s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_fold_type_fuel
  rw [fold_type_raw_succ]
  cases KayoProg.run (__kayo_body_fold_type env a acc f s) (runFuel kayo_elab_step __k) <;> rfl

theorem fold_type_dispatch (__k : Nat) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) :
    runFuel kayo_elab_step __k (.call_fold_type env a acc f s) = tagOutcome kayo_elabOut.ret_fold_type (__kayo_fn_fold_type_fuel __k env a acc f s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fold_type_raw_succ, fold_type_succ]

theorem fold_type_return_tag (__k : Nat) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_fold_type env a acc f s) = .ok __out) :
    ∃ __v : (Except String KType), __out = .ret_fold_type __v ∧ __kayo_fn_fold_type_fuel __k env a acc f s = .ok __v := by
  rw [fold_type_dispatch] at __h
  cases __r : __kayo_fn_fold_type_fuel __k env a acc f s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fold_type_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) :
    KayoProg.eval (__kayo_req_fold_type (ε := ε) env a acc f s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_fold_type_fuel __k env a acc f s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fold_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fold_type_dispatch]
  cases __kayo_fn_fold_type_fuel __k env a acc f s <;> rfl

theorem fold_type_request_run (__k : Nat) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) :
    KayoProg.run (__kayo_req_fold_type (ε := Empty) env a acc f s) (runFuel kayo_elab_step __k) = __kayo_fn_fold_type_fuel __k env a acc f s := by
  unfold KayoProg.run
  rw [fold_type_request_eval]
  cases __kayo_fn_fold_type_fuel __k env a acc f s <;> rfl


theorem synth_zero (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) :
    __kayo_fn_synth_fuel 0 env e «given» want s = .timeout := rfl

theorem synth_raw_succ (__k : Nat) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step (__k + 1) (.call_synth env e «given» want s) =
      tagOutcome kayo_elabOut.ret_synth (KayoProg.run (__kayo_body_synth env e «given» want s) (runFuel kayo_elab_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_synth env e «given» want s) (runFuel kayo_elab_step __k) kayo_elabOut.ret_synth

theorem synth_succ (__k : Nat) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) :
    __kayo_fn_synth_fuel (__k + 1) env e «given» want s = KayoProg.run (__kayo_body_synth env e «given» want s) (runFuel kayo_elab_step __k) := by
  unfold __kayo_fn_synth_fuel
  rw [synth_raw_succ]
  cases KayoProg.run (__kayo_body_synth env e «given» want s) (runFuel kayo_elab_step __k) <;> rfl

theorem synth_dispatch (__k : Nat) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) :
    runFuel kayo_elab_step __k (.call_synth env e «given» want s) = tagOutcome kayo_elabOut.ret_synth (__kayo_fn_synth_fuel __k env e «given» want s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [synth_raw_succ, synth_succ]

theorem synth_return_tag (__k : Nat) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) (__out : kayo_elabOut)
    (__h : runFuel kayo_elab_step __k (.call_synth env e «given» want s) = .ok __out) :
    ∃ __v : (Except String (KExpr × (KType × Elab))), __out = .ret_synth __v ∧ __kayo_fn_synth_fuel __k env e «given» want s = .ok __v := by
  rw [synth_dispatch] at __h
  cases __r : __kayo_fn_synth_fuel __k env e «given» want s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem synth_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) :
    KayoProg.eval (__kayo_req_synth (ε := ε) env e «given» want s) (runFuel kayo_elab_step __k) =
      match __kayo_fn_synth_fuel __k env e «given» want s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_synth KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, synth_dispatch]
  cases __kayo_fn_synth_fuel __k env e «given» want s <;> rfl

theorem synth_request_run (__k : Nat) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) :
    KayoProg.run (__kayo_req_synth (ε := Empty) env e «given» want s) (runFuel kayo_elab_step __k) = __kayo_fn_synth_fuel __k env e «given» want s := by
  unfold KayoProg.run
  rw [synth_request_eval]
  cases __kayo_fn_synth_fuel __k env e «given» want s <;> rfl


end KayoSpec
