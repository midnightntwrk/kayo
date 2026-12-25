module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem block_parts_zero (b : KBlock) :
    __kayo_fn_block_parts_fuel 0 b = .timeout := rfl

theorem block_parts_raw_succ (__k : Nat) (b : KBlock) :
    runFuel kayo_block_parts_step (__k + 1) (.call_block_parts b) =
      tagOutcome kayo_block_partsOut.ret_block_parts (KayoProg.run (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k) kayo_block_partsOut.ret_block_parts

theorem block_parts_succ (__k : Nat) (b : KBlock) :
    __kayo_fn_block_parts_fuel (__k + 1) b = KayoProg.run (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k) := by
  unfold __kayo_fn_block_parts_fuel
  rw [block_parts_raw_succ]
  cases KayoProg.run (__kayo_body_block_parts b) (runFuel kayo_block_parts_step __k) <;> rfl

theorem block_parts_dispatch (__k : Nat) (b : KBlock) :
    runFuel kayo_block_parts_step __k (.call_block_parts b) = tagOutcome kayo_block_partsOut.ret_block_parts (__kayo_fn_block_parts_fuel __k b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [block_parts_raw_succ, block_parts_succ]

theorem block_parts_return_tag (__k : Nat) (b : KBlock) (__out : kayo_block_partsOut)
    (__h : runFuel kayo_block_parts_step __k (.call_block_parts b) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_block_parts __v ∧ __kayo_fn_block_parts_fuel __k b = .ok __v := by
  rw [block_parts_dispatch] at __h
  cases __r : __kayo_fn_block_parts_fuel __k b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem block_parts_request_eval {ε : Type} (__k : Nat) (b : KBlock) :
    KayoProg.eval (__kayo_req_block_parts (ε := ε) b) (runFuel kayo_block_parts_step __k) =
      match __kayo_fn_block_parts_fuel __k b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_block_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, block_parts_dispatch]
  cases __kayo_fn_block_parts_fuel __k b <;> rfl

theorem block_parts_request_run (__k : Nat) (b : KBlock) :
    KayoProg.run (__kayo_req_block_parts (ε := Empty) b) (runFuel kayo_block_parts_step __k) = __kayo_fn_block_parts_fuel __k b := by
  unfold KayoProg.run
  rw [block_parts_request_eval]
  cases __kayo_fn_block_parts_fuel __k b <;> rfl


theorem settle_rhs_zero (r : KGrammarRhs) (s : Elab) :
    __kayo_fn_settle_rhs_fuel 0 r s = .timeout := rfl

theorem settle_rhs_raw_succ (__k : Nat) (r : KGrammarRhs) (s : Elab) :
    runFuel kayo_settle_rhs_step (__k + 1) (.call_settle_rhs r s) =
      tagOutcome kayo_settle_rhsOut.ret_settle_rhs (KayoProg.run (__kayo_body_settle_rhs r s) (runFuel kayo_settle_rhs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_rhs r s) (runFuel kayo_settle_rhs_step __k) kayo_settle_rhsOut.ret_settle_rhs

theorem settle_rhs_succ (__k : Nat) (r : KGrammarRhs) (s : Elab) :
    __kayo_fn_settle_rhs_fuel (__k + 1) r s = KayoProg.run (__kayo_body_settle_rhs r s) (runFuel kayo_settle_rhs_step __k) := by
  unfold __kayo_fn_settle_rhs_fuel
  rw [settle_rhs_raw_succ]
  cases KayoProg.run (__kayo_body_settle_rhs r s) (runFuel kayo_settle_rhs_step __k) <;> rfl

theorem settle_rhs_dispatch (__k : Nat) (r : KGrammarRhs) (s : Elab) :
    runFuel kayo_settle_rhs_step __k (.call_settle_rhs r s) = tagOutcome kayo_settle_rhsOut.ret_settle_rhs (__kayo_fn_settle_rhs_fuel __k r s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_rhs_raw_succ, settle_rhs_succ]

theorem settle_rhs_return_tag (__k : Nat) (r : KGrammarRhs) (s : Elab) (__out : kayo_settle_rhsOut)
    (__h : runFuel kayo_settle_rhs_step __k (.call_settle_rhs r s) = .ok __out) :
    ∃ __v : KGrammarRhs, __out = .ret_settle_rhs __v ∧ __kayo_fn_settle_rhs_fuel __k r s = .ok __v := by
  rw [settle_rhs_dispatch] at __h
  cases __r : __kayo_fn_settle_rhs_fuel __k r s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_rhs_request_eval {ε : Type} (__k : Nat) (r : KGrammarRhs) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_rhs (ε := ε) r s) (runFuel kayo_settle_rhs_step __k) =
      match __kayo_fn_settle_rhs_fuel __k r s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_rhs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_rhs_dispatch]
  cases __kayo_fn_settle_rhs_fuel __k r s <;> rfl

theorem settle_rhs_request_run (__k : Nat) (r : KGrammarRhs) (s : Elab) :
    KayoProg.run (__kayo_req_settle_rhs (ε := Empty) r s) (runFuel kayo_settle_rhs_step __k) = __kayo_fn_settle_rhs_fuel __k r s := by
  unfold KayoProg.run
  rw [settle_rhs_request_eval]
  cases __kayo_fn_settle_rhs_fuel __k r s <;> rfl


theorem resource_kind_zero (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) :
    __kayo_fn_resource_kind_fuel 0 env t seen = .timeout := rfl

theorem resource_kind_raw_succ (__k : Nat) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) :
    runFuel kayo_resource_kind_step (__k + 1) (.call_resource_kind env t seen) =
      tagOutcome kayo_resource_kindOut.ret_resource_kind (KayoProg.run (__kayo_body_resource_kind env t seen) (runFuel kayo_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resource_kind env t seen) (runFuel kayo_resource_kind_step __k) kayo_resource_kindOut.ret_resource_kind

theorem resource_kind_succ (__k : Nat) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) :
    __kayo_fn_resource_kind_fuel (__k + 1) env t seen = KayoProg.run (__kayo_body_resource_kind env t seen) (runFuel kayo_resource_kind_step __k) := by
  unfold __kayo_fn_resource_kind_fuel
  rw [resource_kind_raw_succ]
  cases KayoProg.run (__kayo_body_resource_kind env t seen) (runFuel kayo_resource_kind_step __k) <;> rfl

theorem resource_kind_dispatch (__k : Nat) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) :
    runFuel kayo_resource_kind_step __k (.call_resource_kind env t seen) = tagOutcome kayo_resource_kindOut.ret_resource_kind (__kayo_fn_resource_kind_fuel __k env t seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resource_kind_raw_succ, resource_kind_succ]

theorem resource_kind_return_tag (__k : Nat) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) (__out : kayo_resource_kindOut)
    (__h : runFuel kayo_resource_kind_step __k (.call_resource_kind env t seen) = .ok __out) :
    ∃ __v : String, __out = .ret_resource_kind __v ∧ __kayo_fn_resource_kind_fuel __k env t seen = .ok __v := by
  rw [resource_kind_dispatch] at __h
  cases __r : __kayo_fn_resource_kind_fuel __k env t seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resource_kind_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_resource_kind (ε := ε) env t seen) (runFuel kayo_resource_kind_step __k) =
      match __kayo_fn_resource_kind_fuel __k env t seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resource_kind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resource_kind_dispatch]
  cases __kayo_fn_resource_kind_fuel __k env t seen <;> rfl

theorem resource_kind_request_run (__k : Nat) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_resource_kind (ε := Empty) env t seen) (runFuel kayo_resource_kind_step __k) = __kayo_fn_resource_kind_fuel __k env t seen := by
  unfold KayoProg.run
  rw [resource_kind_request_eval]
  cases __kayo_fn_resource_kind_fuel __k env t seen <;> rfl


theorem resource_kinds_zero (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) :
    __kayo_fn_resource_kinds_fuel 0 env ts seen = .timeout := rfl

theorem resource_kinds_raw_succ (__k : Nat) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) :
    runFuel kayo_resource_kind_step (__k + 1) (.call_resource_kinds env ts seen) =
      tagOutcome kayo_resource_kindOut.ret_resource_kinds (KayoProg.run (__kayo_body_resource_kinds env ts seen) (runFuel kayo_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resource_kinds env ts seen) (runFuel kayo_resource_kind_step __k) kayo_resource_kindOut.ret_resource_kinds

theorem resource_kinds_succ (__k : Nat) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) :
    __kayo_fn_resource_kinds_fuel (__k + 1) env ts seen = KayoProg.run (__kayo_body_resource_kinds env ts seen) (runFuel kayo_resource_kind_step __k) := by
  unfold __kayo_fn_resource_kinds_fuel
  rw [resource_kinds_raw_succ]
  cases KayoProg.run (__kayo_body_resource_kinds env ts seen) (runFuel kayo_resource_kind_step __k) <;> rfl

theorem resource_kinds_dispatch (__k : Nat) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) :
    runFuel kayo_resource_kind_step __k (.call_resource_kinds env ts seen) = tagOutcome kayo_resource_kindOut.ret_resource_kinds (__kayo_fn_resource_kinds_fuel __k env ts seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resource_kinds_raw_succ, resource_kinds_succ]

theorem resource_kinds_return_tag (__k : Nat) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) (__out : kayo_resource_kindOut)
    (__h : runFuel kayo_resource_kind_step __k (.call_resource_kinds env ts seen) = .ok __out) :
    ∃ __v : String, __out = .ret_resource_kinds __v ∧ __kayo_fn_resource_kinds_fuel __k env ts seen = .ok __v := by
  rw [resource_kinds_dispatch] at __h
  cases __r : __kayo_fn_resource_kinds_fuel __k env ts seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resource_kinds_request_eval {ε : Type} (__k : Nat) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_resource_kinds (ε := ε) env ts seen) (runFuel kayo_resource_kind_step __k) =
      match __kayo_fn_resource_kinds_fuel __k env ts seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resource_kinds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resource_kinds_dispatch]
  cases __kayo_fn_resource_kinds_fuel __k env ts seen <;> rfl

theorem resource_kinds_request_run (__k : Nat) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_resource_kinds (ε := Empty) env ts seen) (runFuel kayo_resource_kind_step __k) = __kayo_fn_resource_kinds_fuel __k env ts seen := by
  unfold KayoProg.run
  rw [resource_kinds_request_eval]
  cases __kayo_fn_resource_kinds_fuel __k env ts seen <;> rfl


end KayoSpec
