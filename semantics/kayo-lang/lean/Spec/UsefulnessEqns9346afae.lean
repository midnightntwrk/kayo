module
public import Spec.Usefulness

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem state_parts_zero (st : KStateExpr) :
    __kayo_fn_state_parts_fuel 0 st = .timeout := rfl

theorem state_parts_raw_succ (__k : Nat) (st : KStateExpr) :
    runFuel kayo_state_parts_step (__k + 1) (.call_state_parts st) =
      tagOutcome kayo_state_partsOut.ret_state_parts (KayoProg.run (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k) kayo_state_partsOut.ret_state_parts

theorem state_parts_succ (__k : Nat) (st : KStateExpr) :
    __kayo_fn_state_parts_fuel (__k + 1) st = KayoProg.run (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k) := by
  unfold __kayo_fn_state_parts_fuel
  rw [state_parts_raw_succ]
  cases KayoProg.run (__kayo_body_state_parts st) (runFuel kayo_state_parts_step __k) <;> rfl

theorem state_parts_dispatch (__k : Nat) (st : KStateExpr) :
    runFuel kayo_state_parts_step __k (.call_state_parts st) = tagOutcome kayo_state_partsOut.ret_state_parts (__kayo_fn_state_parts_fuel __k st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [state_parts_raw_succ, state_parts_succ]

theorem state_parts_return_tag (__k : Nat) (st : KStateExpr) (__out : kayo_state_partsOut)
    (__h : runFuel kayo_state_parts_step __k (.call_state_parts st) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_state_parts __v ∧ __kayo_fn_state_parts_fuel __k st = .ok __v := by
  rw [state_parts_dispatch] at __h
  cases __r : __kayo_fn_state_parts_fuel __k st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem state_parts_request_eval {ε : Type} (__k : Nat) (st : KStateExpr) :
    KayoProg.eval (__kayo_req_state_parts (ε := ε) st) (runFuel kayo_state_parts_step __k) =
      match __kayo_fn_state_parts_fuel __k st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_state_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, state_parts_dispatch]
  cases __kayo_fn_state_parts_fuel __k st <;> rfl

theorem state_parts_request_run (__k : Nat) (st : KStateExpr) :
    KayoProg.run (__kayo_req_state_parts (ε := Empty) st) (runFuel kayo_state_parts_step __k) = __kayo_fn_state_parts_fuel __k st := by
  unfold KayoProg.run
  rw [state_parts_request_eval]
  cases __kayo_fn_state_parts_fuel __k st <;> rfl


theorem wilds_zero (n : UInt64) :
    __kayo_fn_wilds_fuel 0 n = .timeout := rfl

theorem wilds_raw_succ (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step (__k + 1) (.call_wilds n) =
      tagOutcome kayo_wildsOut.ret_wilds (KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) kayo_wildsOut.ret_wilds

theorem wilds_succ (__k : Nat) (n : UInt64) :
    __kayo_fn_wilds_fuel (__k + 1) n = KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) := by
  unfold __kayo_fn_wilds_fuel
  rw [wilds_raw_succ]
  cases KayoProg.run (__kayo_body_wilds n) (runFuel kayo_wilds_step __k) <;> rfl

theorem wilds_dispatch (__k : Nat) (n : UInt64) :
    runFuel kayo_wilds_step __k (.call_wilds n) = tagOutcome kayo_wildsOut.ret_wilds (__kayo_fn_wilds_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [wilds_raw_succ, wilds_succ]

theorem wilds_return_tag (__k : Nat) (n : UInt64) (__out : kayo_wildsOut)
    (__h : runFuel kayo_wilds_step __k (.call_wilds n) = .ok __out) :
    ∃ __v : (List MPat), __out = .ret_wilds __v ∧ __kayo_fn_wilds_fuel __k n = .ok __v := by
  rw [wilds_dispatch] at __h
  cases __r : __kayo_fn_wilds_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem wilds_request_eval {ε : Type} (__k : Nat) (n : UInt64) :
    KayoProg.eval (__kayo_req_wilds (ε := ε) n) (runFuel kayo_wilds_step __k) =
      match __kayo_fn_wilds_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_wilds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, wilds_dispatch]
  cases __kayo_fn_wilds_fuel __k n <;> rfl

theorem wilds_request_run (__k : Nat) (n : UInt64) :
    KayoProg.run (__kayo_req_wilds (ε := Empty) n) (runFuel kayo_wilds_step __k) = __kayo_fn_wilds_fuel __k n := by
  unfold KayoProg.run
  rw [wilds_request_eval]
  cases __kayo_fn_wilds_fuel __k n <;> rfl


theorem rhs_parts_zero (r : KGrammarRhs) :
    __kayo_fn_rhs_parts_fuel 0 r = .timeout := rfl

theorem rhs_parts_raw_succ (__k : Nat) (r : KGrammarRhs) :
    runFuel kayo_rhs_parts_step (__k + 1) (.call_rhs_parts r) =
      tagOutcome kayo_rhs_partsOut.ret_rhs_parts (KayoProg.run (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k) kayo_rhs_partsOut.ret_rhs_parts

theorem rhs_parts_succ (__k : Nat) (r : KGrammarRhs) :
    __kayo_fn_rhs_parts_fuel (__k + 1) r = KayoProg.run (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k) := by
  unfold __kayo_fn_rhs_parts_fuel
  rw [rhs_parts_raw_succ]
  cases KayoProg.run (__kayo_body_rhs_parts r) (runFuel kayo_rhs_parts_step __k) <;> rfl

theorem rhs_parts_dispatch (__k : Nat) (r : KGrammarRhs) :
    runFuel kayo_rhs_parts_step __k (.call_rhs_parts r) = tagOutcome kayo_rhs_partsOut.ret_rhs_parts (__kayo_fn_rhs_parts_fuel __k r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rhs_parts_raw_succ, rhs_parts_succ]

theorem rhs_parts_return_tag (__k : Nat) (r : KGrammarRhs) (__out : kayo_rhs_partsOut)
    (__h : runFuel kayo_rhs_parts_step __k (.call_rhs_parts r) = .ok __out) :
    ∃ __v : (List KExpr), __out = .ret_rhs_parts __v ∧ __kayo_fn_rhs_parts_fuel __k r = .ok __v := by
  rw [rhs_parts_dispatch] at __h
  cases __r : __kayo_fn_rhs_parts_fuel __k r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rhs_parts_request_eval {ε : Type} (__k : Nat) (r : KGrammarRhs) :
    KayoProg.eval (__kayo_req_rhs_parts (ε := ε) r) (runFuel kayo_rhs_parts_step __k) =
      match __kayo_fn_rhs_parts_fuel __k r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rhs_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rhs_parts_dispatch]
  cases __kayo_fn_rhs_parts_fuel __k r <;> rfl

theorem rhs_parts_request_run (__k : Nat) (r : KGrammarRhs) :
    KayoProg.run (__kayo_req_rhs_parts (ε := Empty) r) (runFuel kayo_rhs_parts_step __k) = __kayo_fn_rhs_parts_fuel __k r := by
  unfold KayoProg.run
  rw [rhs_parts_request_eval]
  cases __kayo_fn_rhs_parts_fuel __k r <;> rfl


end KayoSpec
