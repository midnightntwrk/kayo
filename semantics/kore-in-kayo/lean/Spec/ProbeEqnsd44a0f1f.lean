module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem meet_all_zero (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_meet_all_fuel 0 apart bound ps qs = .timeout := rfl

theorem meet_all_raw_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_meet_all_step (__k + 1) (.call_meet_all apart bound ps qs) =
      tagOutcome kayo_meet_allOut.ret_meet_all (KayoProg.run (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_meet_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_meet_all_step __k) kayo_meet_allOut.ret_meet_all

theorem meet_all_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_meet_all_fuel (__k + 1) apart bound ps qs = KayoProg.run (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_meet_all_step __k) := by
  unfold __kayo_fn_meet_all_fuel
  rw [meet_all_raw_succ]
  cases KayoProg.run (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_meet_all_step __k) <;> rfl

theorem meet_all_dispatch (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_meet_all_step __k (.call_meet_all apart bound ps qs) = tagOutcome kayo_meet_allOut.ret_meet_all (__kayo_fn_meet_all_fuel __k apart bound ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [meet_all_raw_succ, meet_all_succ]

theorem meet_all_return_tag (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_meet_allOut)
    (__h : runFuel kayo_meet_all_step __k (.call_meet_all apart bound ps qs) = .ok __out) :
    ∃ __v : (Option (KayoMap String KorePattern)), __out = .ret_meet_all __v ∧ __kayo_fn_meet_all_fuel __k apart bound ps qs = .ok __v := by
  rw [meet_all_dispatch] at __h
  cases __r : __kayo_fn_meet_all_fuel __k apart bound ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem meet_all_request_eval {ε : Type} (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_meet_all (ε := ε) apart bound ps qs) (runFuel kayo_meet_all_step __k) =
      match __kayo_fn_meet_all_fuel __k apart bound ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_meet_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, meet_all_dispatch]
  cases __kayo_fn_meet_all_fuel __k apart bound ps qs <;> rfl

theorem meet_all_request_run (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_meet_all (ε := Empty) apart bound ps qs) (runFuel kayo_meet_all_step __k) = __kayo_fn_meet_all_fuel __k apart bound ps qs := by
  unfold KayoProg.run
  rw [meet_all_request_eval]
  cases __kayo_fn_meet_all_fuel __k apart bound ps qs <;> rfl


theorem may_meet_zero (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    __kayo_fn_may_meet_fuel 0 apart bound l r = .timeout := rfl

theorem may_meet_raw_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    runFuel kayo_meet_all_step (__k + 1) (.call_may_meet apart bound l r) =
      tagOutcome kayo_meet_allOut.ret_may_meet (KayoProg.run (__kayo_body_may_meet apart bound l r) (runFuel kayo_meet_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_may_meet apart bound l r) (runFuel kayo_meet_all_step __k) kayo_meet_allOut.ret_may_meet

theorem may_meet_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    __kayo_fn_may_meet_fuel (__k + 1) apart bound l r = KayoProg.run (__kayo_body_may_meet apart bound l r) (runFuel kayo_meet_all_step __k) := by
  unfold __kayo_fn_may_meet_fuel
  rw [may_meet_raw_succ]
  cases KayoProg.run (__kayo_body_may_meet apart bound l r) (runFuel kayo_meet_all_step __k) <;> rfl

theorem may_meet_dispatch (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    runFuel kayo_meet_all_step __k (.call_may_meet apart bound l r) = tagOutcome kayo_meet_allOut.ret_may_meet (__kayo_fn_may_meet_fuel __k apart bound l r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [may_meet_raw_succ, may_meet_succ]

theorem may_meet_return_tag (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) (__out : kayo_meet_allOut)
    (__h : runFuel kayo_meet_all_step __k (.call_may_meet apart bound l r) = .ok __out) :
    ∃ __v : (Option (KayoMap String KorePattern)), __out = .ret_may_meet __v ∧ __kayo_fn_may_meet_fuel __k apart bound l r = .ok __v := by
  rw [may_meet_dispatch] at __h
  cases __r : __kayo_fn_may_meet_fuel __k apart bound l r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem may_meet_request_eval {ε : Type} (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    KayoProg.eval (__kayo_req_may_meet (ε := ε) apart bound l r) (runFuel kayo_meet_all_step __k) =
      match __kayo_fn_may_meet_fuel __k apart bound l r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_may_meet KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, may_meet_dispatch]
  cases __kayo_fn_may_meet_fuel __k apart bound l r <;> rfl

theorem may_meet_request_run (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    KayoProg.run (__kayo_req_may_meet (ε := Empty) apart bound l r) (runFuel kayo_meet_all_step __k) = __kayo_fn_may_meet_fuel __k apart bound l r := by
  unfold KayoProg.run
  rw [may_meet_request_eval]
  cases __kayo_fn_may_meet_fuel __k apart bound l r <;> rfl


end KayoSpec
