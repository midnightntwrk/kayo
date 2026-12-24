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


theorem settle_entries_zero (xs : (List KTapeOrInit)) (s : Elab) :
    __kayo_fn_settle_entries_fuel 0 xs s = .timeout := rfl

theorem settle_entries_raw_succ (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    runFuel kayo_settle_entries_step (__k + 1) (.call_settle_entries xs s) =
      tagOutcome kayo_settle_entriesOut.ret_settle_entries (KayoProg.run (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k) kayo_settle_entriesOut.ret_settle_entries

theorem settle_entries_succ (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    __kayo_fn_settle_entries_fuel (__k + 1) xs s = KayoProg.run (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k) := by
  unfold __kayo_fn_settle_entries_fuel
  rw [settle_entries_raw_succ]
  cases KayoProg.run (__kayo_body_settle_entries xs s) (runFuel kayo_settle_entries_step __k) <;> rfl

theorem settle_entries_dispatch (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    runFuel kayo_settle_entries_step __k (.call_settle_entries xs s) = tagOutcome kayo_settle_entriesOut.ret_settle_entries (__kayo_fn_settle_entries_fuel __k xs s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_entries_raw_succ, settle_entries_succ]

theorem settle_entries_return_tag (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) (__out : kayo_settle_entriesOut)
    (__h : runFuel kayo_settle_entries_step __k (.call_settle_entries xs s) = .ok __out) :
    ∃ __v : (List KTapeOrInit), __out = .ret_settle_entries __v ∧ __kayo_fn_settle_entries_fuel __k xs s = .ok __v := by
  rw [settle_entries_dispatch] at __h
  cases __r : __kayo_fn_settle_entries_fuel __k xs s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_entries_request_eval {ε : Type} (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_entries (ε := ε) xs s) (runFuel kayo_settle_entries_step __k) =
      match __kayo_fn_settle_entries_fuel __k xs s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_entries KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_entries_dispatch]
  cases __kayo_fn_settle_entries_fuel __k xs s <;> rfl

theorem settle_entries_request_run (__k : Nat) (xs : (List KTapeOrInit)) (s : Elab) :
    KayoProg.run (__kayo_req_settle_entries (ε := Empty) xs s) (runFuel kayo_settle_entries_step __k) = __kayo_fn_settle_entries_fuel __k xs s := by
  unfold KayoProg.run
  rw [settle_entries_request_eval]
  cases __kayo_fn_settle_entries_fuel __k xs s <;> rfl


end KayoSpec
