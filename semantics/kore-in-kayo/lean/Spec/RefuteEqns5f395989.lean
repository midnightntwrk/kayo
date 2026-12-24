module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_opened_zero (p : KorePattern) :
    __kayo_fn_rf_opened_fuel 0 p = .timeout := rfl

theorem rf_opened_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_opened_step (__k + 1) (.call_rf_opened p) =
      tagOutcome kayo_rf_openedOut.ret_rf_opened (KayoProg.run (__kayo_body_rf_opened p) (runFuel kayo_rf_opened_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_opened p) (runFuel kayo_rf_opened_step __k) kayo_rf_openedOut.ret_rf_opened

theorem rf_opened_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_opened_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_opened p) (runFuel kayo_rf_opened_step __k) := by
  unfold __kayo_fn_rf_opened_fuel
  rw [rf_opened_raw_succ]
  cases KayoProg.run (__kayo_body_rf_opened p) (runFuel kayo_rf_opened_step __k) <;> rfl

theorem rf_opened_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_opened_step __k (.call_rf_opened p) = tagOutcome kayo_rf_openedOut.ret_rf_opened (__kayo_fn_rf_opened_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_opened_raw_succ, rf_opened_succ]

theorem rf_opened_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_openedOut)
    (__h : runFuel kayo_rf_opened_step __k (.call_rf_opened p) = .ok __out) :
    ∃ __v : (KorePattern × Bool), __out = .ret_rf_opened __v ∧ __kayo_fn_rf_opened_fuel __k p = .ok __v := by
  rw [rf_opened_dispatch] at __h
  cases __r : __kayo_fn_rf_opened_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_opened_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_opened (ε := ε) p) (runFuel kayo_rf_opened_step __k) =
      match __kayo_fn_rf_opened_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_opened KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_opened_dispatch]
  cases __kayo_fn_rf_opened_fuel __k p <;> rfl

theorem rf_opened_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_opened (ε := Empty) p) (runFuel kayo_rf_opened_step __k) = __kayo_fn_rf_opened_fuel __k p := by
  unfold KayoProg.run
  rw [rf_opened_request_eval]
  cases __kayo_fn_rf_opened_fuel __k p <;> rfl


theorem rf_arg_off_zero (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_rf_arg_off_fuel 0 kb ps qs = .timeout := rfl

theorem rf_arg_off_raw_succ (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_rf_arg_off_step (__k + 1) (.call_rf_arg_off kb ps qs) =
      tagOutcome kayo_rf_arg_offOut.ret_rf_arg_off (KayoProg.run (__kayo_body_rf_arg_off kb ps qs) (runFuel kayo_rf_arg_off_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_arg_off kb ps qs) (runFuel kayo_rf_arg_off_step __k) kayo_rf_arg_offOut.ret_rf_arg_off

theorem rf_arg_off_succ (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_rf_arg_off_fuel (__k + 1) kb ps qs = KayoProg.run (__kayo_body_rf_arg_off kb ps qs) (runFuel kayo_rf_arg_off_step __k) := by
  unfold __kayo_fn_rf_arg_off_fuel
  rw [rf_arg_off_raw_succ]
  cases KayoProg.run (__kayo_body_rf_arg_off kb ps qs) (runFuel kayo_rf_arg_off_step __k) <;> rfl

theorem rf_arg_off_dispatch (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_rf_arg_off_step __k (.call_rf_arg_off kb ps qs) = tagOutcome kayo_rf_arg_offOut.ret_rf_arg_off (__kayo_fn_rf_arg_off_fuel __k kb ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_arg_off_raw_succ, rf_arg_off_succ]

theorem rf_arg_off_return_tag (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_rf_arg_offOut)
    (__h : runFuel kayo_rf_arg_off_step __k (.call_rf_arg_off kb ps qs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_arg_off __v ∧ __kayo_fn_rf_arg_off_fuel __k kb ps qs = .ok __v := by
  rw [rf_arg_off_dispatch] at __h
  cases __r : __kayo_fn_rf_arg_off_fuel __k kb ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_arg_off_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_rf_arg_off (ε := ε) kb ps qs) (runFuel kayo_rf_arg_off_step __k) =
      match __kayo_fn_rf_arg_off_fuel __k kb ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_arg_off KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_arg_off_dispatch]
  cases __kayo_fn_rf_arg_off_fuel __k kb ps qs <;> rfl

theorem rf_arg_off_request_run (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_rf_arg_off (ε := Empty) kb ps qs) (runFuel kayo_rf_arg_off_step __k) = __kayo_fn_rf_arg_off_fuel __k kb ps qs := by
  unfold KayoProg.run
  rw [rf_arg_off_request_eval]
  cases __kayo_fn_rf_arg_off_fuel __k kb ps qs <;> rfl


theorem tokens_of_zero (p : KorePattern) :
    __kayo_fn_tokens_of_fuel 0 p = .timeout := rfl

theorem tokens_of_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_tokens_of_step (__k + 1) (.call_tokens_of p) =
      tagOutcome kayo_tokens_ofOut.ret_tokens_of (KayoProg.run (__kayo_body_tokens_of p) (runFuel kayo_tokens_of_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tokens_of p) (runFuel kayo_tokens_of_step __k) kayo_tokens_ofOut.ret_tokens_of

theorem tokens_of_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_tokens_of_fuel (__k + 1) p = KayoProg.run (__kayo_body_tokens_of p) (runFuel kayo_tokens_of_step __k) := by
  unfold __kayo_fn_tokens_of_fuel
  rw [tokens_of_raw_succ]
  cases KayoProg.run (__kayo_body_tokens_of p) (runFuel kayo_tokens_of_step __k) <;> rfl

theorem tokens_of_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_tokens_of_step __k (.call_tokens_of p) = tagOutcome kayo_tokens_ofOut.ret_tokens_of (__kayo_fn_tokens_of_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tokens_of_raw_succ, tokens_of_succ]

theorem tokens_of_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_tokens_ofOut)
    (__h : runFuel kayo_tokens_of_step __k (.call_tokens_of p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_tokens_of __v ∧ __kayo_fn_tokens_of_fuel __k p = .ok __v := by
  rw [tokens_of_dispatch] at __h
  cases __r : __kayo_fn_tokens_of_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tokens_of_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_tokens_of (ε := ε) p) (runFuel kayo_tokens_of_step __k) =
      match __kayo_fn_tokens_of_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tokens_of KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tokens_of_dispatch]
  cases __kayo_fn_tokens_of_fuel __k p <;> rfl

theorem tokens_of_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_tokens_of (ε := Empty) p) (runFuel kayo_tokens_of_step __k) = __kayo_fn_tokens_of_fuel __k p := by
  unfold KayoProg.run
  rw [tokens_of_request_eval]
  cases __kayo_fn_tokens_of_fuel __k p <;> rfl


end KayoSpec
