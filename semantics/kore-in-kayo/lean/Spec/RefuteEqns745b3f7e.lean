module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_sep_args_zero (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_rf_sep_args_fuel 0 kb ps qs = .timeout := rfl

theorem rf_sep_args_raw_succ (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_rf_sep_args_step (__k + 1) (.call_rf_sep_args kb ps qs) =
      tagOutcome kayo_rf_sep_argsOut.ret_rf_sep_args (KayoProg.run (__kayo_body_rf_sep_args kb ps qs) (runFuel kayo_rf_sep_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_sep_args kb ps qs) (runFuel kayo_rf_sep_args_step __k) kayo_rf_sep_argsOut.ret_rf_sep_args

theorem rf_sep_args_succ (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_rf_sep_args_fuel (__k + 1) kb ps qs = KayoProg.run (__kayo_body_rf_sep_args kb ps qs) (runFuel kayo_rf_sep_args_step __k) := by
  unfold __kayo_fn_rf_sep_args_fuel
  rw [rf_sep_args_raw_succ]
  cases KayoProg.run (__kayo_body_rf_sep_args kb ps qs) (runFuel kayo_rf_sep_args_step __k) <;> rfl

theorem rf_sep_args_dispatch (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_rf_sep_args_step __k (.call_rf_sep_args kb ps qs) = tagOutcome kayo_rf_sep_argsOut.ret_rf_sep_args (__kayo_fn_rf_sep_args_fuel __k kb ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_sep_args_raw_succ, rf_sep_args_succ]

theorem rf_sep_args_return_tag (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_rf_sep_argsOut)
    (__h : runFuel kayo_rf_sep_args_step __k (.call_rf_sep_args kb ps qs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_sep_args __v ∧ __kayo_fn_rf_sep_args_fuel __k kb ps qs = .ok __v := by
  rw [rf_sep_args_dispatch] at __h
  cases __r : __kayo_fn_rf_sep_args_fuel __k kb ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_sep_args_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_rf_sep_args (ε := ε) kb ps qs) (runFuel kayo_rf_sep_args_step __k) =
      match __kayo_fn_rf_sep_args_fuel __k kb ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_sep_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_sep_args_dispatch]
  cases __kayo_fn_rf_sep_args_fuel __k kb ps qs <;> rfl

theorem rf_sep_args_request_run (__k : Nat) (kb : RfKb) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_rf_sep_args (ε := Empty) kb ps qs) (runFuel kayo_rf_sep_args_step __k) = __kayo_fn_rf_sep_args_fuel __k kb ps qs := by
  unfold KayoProg.run
  rw [rf_sep_args_request_eval]
  cases __kayo_fn_rf_sep_args_fuel __k kb ps qs <;> rfl


theorem rf_sep_app_zero (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_rf_sep_app_fuel 0 kb a b = .timeout := rfl

theorem rf_sep_app_raw_succ (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_rf_sep_args_step (__k + 1) (.call_rf_sep_app kb a b) =
      tagOutcome kayo_rf_sep_argsOut.ret_rf_sep_app (KayoProg.run (__kayo_body_rf_sep_app kb a b) (runFuel kayo_rf_sep_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_sep_app kb a b) (runFuel kayo_rf_sep_args_step __k) kayo_rf_sep_argsOut.ret_rf_sep_app

theorem rf_sep_app_succ (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_rf_sep_app_fuel (__k + 1) kb a b = KayoProg.run (__kayo_body_rf_sep_app kb a b) (runFuel kayo_rf_sep_args_step __k) := by
  unfold __kayo_fn_rf_sep_app_fuel
  rw [rf_sep_app_raw_succ]
  cases KayoProg.run (__kayo_body_rf_sep_app kb a b) (runFuel kayo_rf_sep_args_step __k) <;> rfl

theorem rf_sep_app_dispatch (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_rf_sep_args_step __k (.call_rf_sep_app kb a b) = tagOutcome kayo_rf_sep_argsOut.ret_rf_sep_app (__kayo_fn_rf_sep_app_fuel __k kb a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_sep_app_raw_succ, rf_sep_app_succ]

theorem rf_sep_app_return_tag (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) (__out : kayo_rf_sep_argsOut)
    (__h : runFuel kayo_rf_sep_args_step __k (.call_rf_sep_app kb a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_sep_app __v ∧ __kayo_fn_rf_sep_app_fuel __k kb a b = .ok __v := by
  rw [rf_sep_app_dispatch] at __h
  cases __r : __kayo_fn_rf_sep_app_fuel __k kb a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_sep_app_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_rf_sep_app (ε := ε) kb a b) (runFuel kayo_rf_sep_args_step __k) =
      match __kayo_fn_rf_sep_app_fuel __k kb a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_sep_app KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_sep_app_dispatch]
  cases __kayo_fn_rf_sep_app_fuel __k kb a b <;> rfl

theorem rf_sep_app_request_run (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_rf_sep_app (ε := Empty) kb a b) (runFuel kayo_rf_sep_args_step __k) = __kayo_fn_rf_sep_app_fuel __k kb a b := by
  unfold KayoProg.run
  rw [rf_sep_app_request_eval]
  cases __kayo_fn_rf_sep_app_fuel __k kb a b <;> rfl


theorem rf_sep_zero (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_rf_sep_fuel 0 kb a b = .timeout := rfl

theorem rf_sep_raw_succ (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_rf_sep_args_step (__k + 1) (.call_rf_sep kb a b) =
      tagOutcome kayo_rf_sep_argsOut.ret_rf_sep (KayoProg.run (__kayo_body_rf_sep kb a b) (runFuel kayo_rf_sep_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_sep kb a b) (runFuel kayo_rf_sep_args_step __k) kayo_rf_sep_argsOut.ret_rf_sep

theorem rf_sep_succ (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_rf_sep_fuel (__k + 1) kb a b = KayoProg.run (__kayo_body_rf_sep kb a b) (runFuel kayo_rf_sep_args_step __k) := by
  unfold __kayo_fn_rf_sep_fuel
  rw [rf_sep_raw_succ]
  cases KayoProg.run (__kayo_body_rf_sep kb a b) (runFuel kayo_rf_sep_args_step __k) <;> rfl

theorem rf_sep_dispatch (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_rf_sep_args_step __k (.call_rf_sep kb a b) = tagOutcome kayo_rf_sep_argsOut.ret_rf_sep (__kayo_fn_rf_sep_fuel __k kb a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_sep_raw_succ, rf_sep_succ]

theorem rf_sep_return_tag (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) (__out : kayo_rf_sep_argsOut)
    (__h : runFuel kayo_rf_sep_args_step __k (.call_rf_sep kb a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_sep __v ∧ __kayo_fn_rf_sep_fuel __k kb a b = .ok __v := by
  rw [rf_sep_dispatch] at __h
  cases __r : __kayo_fn_rf_sep_fuel __k kb a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_sep_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_rf_sep (ε := ε) kb a b) (runFuel kayo_rf_sep_args_step __k) =
      match __kayo_fn_rf_sep_fuel __k kb a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_sep KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_sep_dispatch]
  cases __kayo_fn_rf_sep_fuel __k kb a b <;> rfl

theorem rf_sep_request_run (__k : Nat) (kb : RfKb) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_rf_sep (ε := Empty) kb a b) (runFuel kayo_rf_sep_args_step __k) = __kayo_fn_rf_sep_fuel __k kb a b := by
  unfold KayoProg.run
  rw [rf_sep_request_eval]
  cases __kayo_fn_rf_sep_fuel __k kb a b <;> rfl


theorem rf_bounded_zero (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_bounded_fuel 0 kb p = .timeout := rfl

theorem rf_bounded_raw_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_bounded_step (__k + 1) (.call_rf_bounded kb p) =
      tagOutcome kayo_rf_boundedOut.ret_rf_bounded (KayoProg.run (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k) kayo_rf_boundedOut.ret_rf_bounded

theorem rf_bounded_succ (__k : Nat) (kb : RfKb) (p : KorePattern) :
    __kayo_fn_rf_bounded_fuel (__k + 1) kb p = KayoProg.run (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k) := by
  unfold __kayo_fn_rf_bounded_fuel
  rw [rf_bounded_raw_succ]
  cases KayoProg.run (__kayo_body_rf_bounded kb p) (runFuel kayo_rf_bounded_step __k) <;> rfl

theorem rf_bounded_dispatch (__k : Nat) (kb : RfKb) (p : KorePattern) :
    runFuel kayo_rf_bounded_step __k (.call_rf_bounded kb p) = tagOutcome kayo_rf_boundedOut.ret_rf_bounded (__kayo_fn_rf_bounded_fuel __k kb p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_bounded_raw_succ, rf_bounded_succ]

theorem rf_bounded_return_tag (__k : Nat) (kb : RfKb) (p : KorePattern) (__out : kayo_rf_boundedOut)
    (__h : runFuel kayo_rf_bounded_step __k (.call_rf_bounded kb p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_bounded __v ∧ __kayo_fn_rf_bounded_fuel __k kb p = .ok __v := by
  rw [rf_bounded_dispatch] at __h
  cases __r : __kayo_fn_rf_bounded_fuel __k kb p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_bounded_request_eval {ε : Type} (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_bounded (ε := ε) kb p) (runFuel kayo_rf_bounded_step __k) =
      match __kayo_fn_rf_bounded_fuel __k kb p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_bounded KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_bounded_dispatch]
  cases __kayo_fn_rf_bounded_fuel __k kb p <;> rfl

theorem rf_bounded_request_run (__k : Nat) (kb : RfKb) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_bounded (ε := Empty) kb p) (runFuel kayo_rf_bounded_step __k) = __kayo_fn_rf_bounded_fuel __k kb p := by
  unfold KayoProg.run
  rw [rf_bounded_request_eval]
  cases __kayo_fn_rf_bounded_fuel __k kb p <;> rfl


end KayoSpec
