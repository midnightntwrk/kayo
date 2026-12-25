module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem may_meet_zero (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    __kayo_fn_may_meet_fuel 0 apart bound l r = .timeout := rfl

theorem may_meet_raw_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    runFuel kayo_may_meet_step (__k + 1) (.call_may_meet apart bound l r) =
      tagOutcome kayo_may_meetOut.ret_may_meet (KayoProg.run (__kayo_body_may_meet apart bound l r) (runFuel kayo_may_meet_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_may_meet apart bound l r) (runFuel kayo_may_meet_step __k) kayo_may_meetOut.ret_may_meet

theorem may_meet_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    __kayo_fn_may_meet_fuel (__k + 1) apart bound l r = KayoProg.run (__kayo_body_may_meet apart bound l r) (runFuel kayo_may_meet_step __k) := by
  unfold __kayo_fn_may_meet_fuel
  rw [may_meet_raw_succ]
  cases KayoProg.run (__kayo_body_may_meet apart bound l r) (runFuel kayo_may_meet_step __k) <;> rfl

theorem may_meet_dispatch (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    runFuel kayo_may_meet_step __k (.call_may_meet apart bound l r) = tagOutcome kayo_may_meetOut.ret_may_meet (__kayo_fn_may_meet_fuel __k apart bound l r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [may_meet_raw_succ, may_meet_succ]

theorem may_meet_return_tag (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) (__out : kayo_may_meetOut)
    (__h : runFuel kayo_may_meet_step __k (.call_may_meet apart bound l r) = .ok __out) :
    ∃ __v : (Option (KayoMap String KorePattern)), __out = .ret_may_meet __v ∧ __kayo_fn_may_meet_fuel __k apart bound l r = .ok __v := by
  rw [may_meet_dispatch] at __h
  cases __r : __kayo_fn_may_meet_fuel __k apart bound l r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem may_meet_request_eval {ε : Type} (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    KayoProg.eval (__kayo_req_may_meet (ε := ε) apart bound l r) (runFuel kayo_may_meet_step __k) =
      match __kayo_fn_may_meet_fuel __k apart bound l r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_may_meet KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, may_meet_dispatch]
  cases __kayo_fn_may_meet_fuel __k apart bound l r <;> rfl

theorem may_meet_request_run (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (l : KorePattern) (r : KorePattern) :
    KayoProg.run (__kayo_req_may_meet (ε := Empty) apart bound l r) (runFuel kayo_may_meet_step __k) = __kayo_fn_may_meet_fuel __k apart bound l r := by
  unfold KayoProg.run
  rw [may_meet_request_eval]
  cases __kayo_fn_may_meet_fuel __k apart bound l r <;> rfl


theorem meet_all_zero (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_meet_all_fuel 0 apart bound ps qs = .timeout := rfl

theorem meet_all_raw_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_may_meet_step (__k + 1) (.call_meet_all apart bound ps qs) =
      tagOutcome kayo_may_meetOut.ret_meet_all (KayoProg.run (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_may_meet_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_may_meet_step __k) kayo_may_meetOut.ret_meet_all

theorem meet_all_succ (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_meet_all_fuel (__k + 1) apart bound ps qs = KayoProg.run (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_may_meet_step __k) := by
  unfold __kayo_fn_meet_all_fuel
  rw [meet_all_raw_succ]
  cases KayoProg.run (__kayo_body_meet_all apart bound ps qs) (runFuel kayo_may_meet_step __k) <;> rfl

theorem meet_all_dispatch (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_may_meet_step __k (.call_meet_all apart bound ps qs) = tagOutcome kayo_may_meetOut.ret_meet_all (__kayo_fn_meet_all_fuel __k apart bound ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [meet_all_raw_succ, meet_all_succ]

theorem meet_all_return_tag (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_may_meetOut)
    (__h : runFuel kayo_may_meet_step __k (.call_meet_all apart bound ps qs) = .ok __out) :
    ∃ __v : (Option (KayoMap String KorePattern)), __out = .ret_meet_all __v ∧ __kayo_fn_meet_all_fuel __k apart bound ps qs = .ok __v := by
  rw [meet_all_dispatch] at __h
  cases __r : __kayo_fn_meet_all_fuel __k apart bound ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem meet_all_request_eval {ε : Type} (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_meet_all (ε := ε) apart bound ps qs) (runFuel kayo_may_meet_step __k) =
      match __kayo_fn_meet_all_fuel __k apart bound ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_meet_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, meet_all_dispatch]
  cases __kayo_fn_meet_all_fuel __k apart bound ps qs <;> rfl

theorem meet_all_request_run (__k : Nat) (apart : (KayoSet String)) (bound : (KayoMap String KorePattern)) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_meet_all (ε := Empty) apart bound ps qs) (runFuel kayo_may_meet_step __k) = __kayo_fn_meet_all_fuel __k apart bound ps qs := by
  unfold KayoProg.run
  rw [meet_all_request_eval]
  cases __kayo_fn_meet_all_fuel __k apart bound ps qs <;> rfl


theorem can_hold_zero (apart : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_can_hold_fuel 0 apart p = .timeout := rfl

theorem can_hold_raw_succ (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_can_hold_step (__k + 1) (.call_can_hold apart p) =
      tagOutcome kayo_can_holdOut.ret_can_hold (KayoProg.run (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k) kayo_can_holdOut.ret_can_hold

theorem can_hold_succ (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_can_hold_fuel (__k + 1) apart p = KayoProg.run (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k) := by
  unfold __kayo_fn_can_hold_fuel
  rw [can_hold_raw_succ]
  cases KayoProg.run (__kayo_body_can_hold apart p) (runFuel kayo_can_hold_step __k) <;> rfl

theorem can_hold_dispatch (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_can_hold_step __k (.call_can_hold apart p) = tagOutcome kayo_can_holdOut.ret_can_hold (__kayo_fn_can_hold_fuel __k apart p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [can_hold_raw_succ, can_hold_succ]

theorem can_hold_return_tag (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) (__out : kayo_can_holdOut)
    (__h : runFuel kayo_can_hold_step __k (.call_can_hold apart p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_can_hold __v ∧ __kayo_fn_can_hold_fuel __k apart p = .ok __v := by
  rw [can_hold_dispatch] at __h
  cases __r : __kayo_fn_can_hold_fuel __k apart p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem can_hold_request_eval {ε : Type} (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_can_hold (ε := ε) apart p) (runFuel kayo_can_hold_step __k) =
      match __kayo_fn_can_hold_fuel __k apart p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_can_hold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, can_hold_dispatch]
  cases __kayo_fn_can_hold_fuel __k apart p <;> rfl

theorem can_hold_request_run (__k : Nat) (apart : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_can_hold (ε := Empty) apart p) (runFuel kayo_can_hold_step __k) = __kayo_fn_can_hold_fuel __k apart p := by
  unfold KayoProg.run
  rw [can_hold_request_eval]
  cases __kayo_fn_can_hold_fuel __k apart p <;> rfl


theorem held_each_zero (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    __kayo_fn_held_each_fuel 0 a heads ps vs = .timeout := rfl

theorem held_each_raw_succ (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    runFuel kayo_held_each_step (__k + 1) (.call_held_each a heads ps vs) =
      tagOutcome kayo_held_eachOut.ret_held_each (KayoProg.run (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k) kayo_held_eachOut.ret_held_each

theorem held_each_succ (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    __kayo_fn_held_each_fuel (__k + 1) a heads ps vs = KayoProg.run (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k) := by
  unfold __kayo_fn_held_each_fuel
  rw [held_each_raw_succ]
  cases KayoProg.run (__kayo_body_held_each a heads ps vs) (runFuel kayo_held_each_step __k) <;> rfl

theorem held_each_dispatch (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    runFuel kayo_held_each_step __k (.call_held_each a heads ps vs) = tagOutcome kayo_held_eachOut.ret_held_each (__kayo_fn_held_each_fuel __k a heads ps vs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_each_raw_succ, held_each_succ]

theorem held_each_return_tag (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) (__out : kayo_held_eachOut)
    (__h : runFuel kayo_held_each_step __k (.call_held_each a heads ps vs) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_held_each __v ∧ __kayo_fn_held_each_fuel __k a heads ps vs = .ok __v := by
  rw [held_each_dispatch] at __h
  cases __r : __kayo_fn_held_each_fuel __k a heads ps vs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_each_request_eval {ε : Type} (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_held_each (ε := ε) a heads ps vs) (runFuel kayo_held_each_step __k) =
      match __kayo_fn_held_each_fuel __k a heads ps vs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_each KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_each_dispatch]
  cases __kayo_fn_held_each_fuel __k a heads ps vs <;> rfl

theorem held_each_request_run (__k : Nat) (a : Ask) (heads : (List String)) (ps : (List KorePattern)) (vs : (List KorePattern)) :
    KayoProg.run (__kayo_req_held_each (ε := Empty) a heads ps vs) (runFuel kayo_held_each_step __k) = __kayo_fn_held_each_fuel __k a heads ps vs := by
  unfold KayoProg.run
  rw [held_each_request_eval]
  cases __kayo_fn_held_each_fuel __k a heads ps vs <;> rfl


theorem repeats_held_zero (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    __kayo_fn_repeats_held_fuel 0 a heads p v = .timeout := rfl

theorem repeats_held_raw_succ (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    runFuel kayo_held_each_step (__k + 1) (.call_repeats_held a heads p v) =
      tagOutcome kayo_held_eachOut.ret_repeats_held (KayoProg.run (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k) kayo_held_eachOut.ret_repeats_held

theorem repeats_held_succ (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    __kayo_fn_repeats_held_fuel (__k + 1) a heads p v = KayoProg.run (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k) := by
  unfold __kayo_fn_repeats_held_fuel
  rw [repeats_held_raw_succ]
  cases KayoProg.run (__kayo_body_repeats_held a heads p v) (runFuel kayo_held_each_step __k) <;> rfl

theorem repeats_held_dispatch (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    runFuel kayo_held_each_step __k (.call_repeats_held a heads p v) = tagOutcome kayo_held_eachOut.ret_repeats_held (__kayo_fn_repeats_held_fuel __k a heads p v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [repeats_held_raw_succ, repeats_held_succ]

theorem repeats_held_return_tag (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) (__out : kayo_held_eachOut)
    (__h : runFuel kayo_held_each_step __k (.call_repeats_held a heads p v) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_repeats_held __v ∧ __kayo_fn_repeats_held_fuel __k a heads p v = .ok __v := by
  rw [repeats_held_dispatch] at __h
  cases __r : __kayo_fn_repeats_held_fuel __k a heads p v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem repeats_held_request_eval {ε : Type} (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    KayoProg.eval (__kayo_req_repeats_held (ε := ε) a heads p v) (runFuel kayo_held_each_step __k) =
      match __kayo_fn_repeats_held_fuel __k a heads p v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_repeats_held KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, repeats_held_dispatch]
  cases __kayo_fn_repeats_held_fuel __k a heads p v <;> rfl

theorem repeats_held_request_run (__k : Nat) (a : Ask) (heads : (List String)) (p : KorePattern) (v : KorePattern) :
    KayoProg.run (__kayo_req_repeats_held (ε := Empty) a heads p v) (runFuel kayo_held_each_step __k) = __kayo_fn_repeats_held_fuel __k a heads p v := by
  unfold KayoProg.run
  rw [repeats_held_request_eval]
  cases __kayo_fn_repeats_held_fuel __k a heads p v <;> rfl


end KayoSpec
