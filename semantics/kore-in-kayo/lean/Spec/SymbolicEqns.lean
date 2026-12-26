module
public import Spec.Symbolic
public import Spec.BuiltinsIntEqns
public import Spec.DomainEqns
public import Spec.FaultsEqns
public import Spec.HelpersEqns
public import Spec.HookViewsEqns
public import Spec.MintWidthEqns
public import Spec.NormalizeEqns
public import Spec.OverloadEqns
public import Spec.PrettyEqns
public import Spec.SignatureEqns
public import Spec.TheoryEqns
public import Spec.ValidateEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bound_over_zero (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) :
    __kayo_fn_bound_over_fuel 0 s vs p = .timeout := rfl

theorem bound_over_raw_succ (__k : Nat) (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) :
    runFuel kayo_bound_over_step (__k + 1) (.call_bound_over s vs p) =
      tagOutcome kayo_bound_overOut.ret_bound_over (KayoProg.run (__kayo_body_bound_over s vs p) (runFuel kayo_bound_over_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bound_over s vs p) (runFuel kayo_bound_over_step __k) kayo_bound_overOut.ret_bound_over

theorem bound_over_succ (__k : Nat) (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) :
    __kayo_fn_bound_over_fuel (__k + 1) s vs p = KayoProg.run (__kayo_body_bound_over s vs p) (runFuel kayo_bound_over_step __k) := by
  unfold __kayo_fn_bound_over_fuel
  rw [bound_over_raw_succ]
  cases KayoProg.run (__kayo_body_bound_over s vs p) (runFuel kayo_bound_over_step __k) <;> rfl

theorem bound_over_dispatch (__k : Nat) (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) :
    runFuel kayo_bound_over_step __k (.call_bound_over s vs p) = tagOutcome kayo_bound_overOut.ret_bound_over (__kayo_fn_bound_over_fuel __k s vs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bound_over_raw_succ, bound_over_succ]

theorem bound_over_return_tag (__k : Nat) (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) (__out : kayo_bound_overOut)
    (__h : runFuel kayo_bound_over_step __k (.call_bound_over s vs p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_bound_over __v ∧ __kayo_fn_bound_over_fuel __k s vs p = .ok __v := by
  rw [bound_over_dispatch] at __h
  cases __r : __kayo_fn_bound_over_fuel __k s vs p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bound_over_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_bound_over (ε := ε) s vs p) (runFuel kayo_bound_over_step __k) =
      match __kayo_fn_bound_over_fuel __k s vs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bound_over KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bound_over_dispatch]
  cases __kayo_fn_bound_over_fuel __k s vs p <;> rfl

theorem bound_over_request_run (__k : Nat) (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) :
    KayoProg.run (__kayo_req_bound_over (ε := Empty) s vs p) (runFuel kayo_bound_over_step __k) = __kayo_fn_bound_over_fuel __k s vs p := by
  unfold KayoProg.run
  rw [bound_over_request_eval]
  cases __kayo_fn_bound_over_fuel __k s vs p <;> rfl


theorem has_marked_zero (p : KorePattern) :
    __kayo_fn_has_marked_fuel 0 p = .timeout := rfl

theorem has_marked_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_marked_step (__k + 1) (.call_has_marked p) =
      tagOutcome kayo_has_markedOut.ret_has_marked (KayoProg.run (__kayo_body_has_marked p) (runFuel kayo_has_marked_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_marked p) (runFuel kayo_has_marked_step __k) kayo_has_markedOut.ret_has_marked

theorem has_marked_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_has_marked_fuel (__k + 1) p = KayoProg.run (__kayo_body_has_marked p) (runFuel kayo_has_marked_step __k) := by
  unfold __kayo_fn_has_marked_fuel
  rw [has_marked_raw_succ]
  cases KayoProg.run (__kayo_body_has_marked p) (runFuel kayo_has_marked_step __k) <;> rfl

theorem has_marked_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_has_marked_step __k (.call_has_marked p) = tagOutcome kayo_has_markedOut.ret_has_marked (__kayo_fn_has_marked_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_marked_raw_succ, has_marked_succ]

theorem has_marked_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_has_markedOut)
    (__h : runFuel kayo_has_marked_step __k (.call_has_marked p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_marked __v ∧ __kayo_fn_has_marked_fuel __k p = .ok __v := by
  rw [has_marked_dispatch] at __h
  cases __r : __kayo_fn_has_marked_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_marked_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_has_marked (ε := ε) p) (runFuel kayo_has_marked_step __k) =
      match __kayo_fn_has_marked_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_marked KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_marked_dispatch]
  cases __kayo_fn_has_marked_fuel __k p <;> rfl

theorem has_marked_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_has_marked (ε := Empty) p) (runFuel kayo_has_marked_step __k) = __kayo_fn_has_marked_fuel __k p := by
  unfold KayoProg.run
  rw [has_marked_request_eval]
  cases __kayo_fn_has_marked_fuel __k p <;> rfl


theorem open_vars_m8symbolic_zero (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    __kayo_fn_open_vars_m8symbolic_fuel 0 p bound acc = .timeout := rfl

theorem open_vars_m8symbolic_raw_succ (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    runFuel kayo_open_vars_m8symbolic_step (__k + 1) (.call_open_vars_m8symbolic p bound acc) =
      tagOutcome kayo_open_vars_m8symbolicOut.ret_open_vars_m8symbolic (KayoProg.run (__kayo_body_open_vars_m8symbolic p bound acc) (runFuel kayo_open_vars_m8symbolic_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_vars_m8symbolic p bound acc) (runFuel kayo_open_vars_m8symbolic_step __k) kayo_open_vars_m8symbolicOut.ret_open_vars_m8symbolic

theorem open_vars_m8symbolic_succ (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    __kayo_fn_open_vars_m8symbolic_fuel (__k + 1) p bound acc = KayoProg.run (__kayo_body_open_vars_m8symbolic p bound acc) (runFuel kayo_open_vars_m8symbolic_step __k) := by
  unfold __kayo_fn_open_vars_m8symbolic_fuel
  rw [open_vars_m8symbolic_raw_succ]
  cases KayoProg.run (__kayo_body_open_vars_m8symbolic p bound acc) (runFuel kayo_open_vars_m8symbolic_step __k) <;> rfl

theorem open_vars_m8symbolic_dispatch (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    runFuel kayo_open_vars_m8symbolic_step __k (.call_open_vars_m8symbolic p bound acc) = tagOutcome kayo_open_vars_m8symbolicOut.ret_open_vars_m8symbolic (__kayo_fn_open_vars_m8symbolic_fuel __k p bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_vars_m8symbolic_raw_succ, open_vars_m8symbolic_succ]

theorem open_vars_m8symbolic_return_tag (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) (__out : kayo_open_vars_m8symbolicOut)
    (__h : runFuel kayo_open_vars_m8symbolic_step __k (.call_open_vars_m8symbolic p bound acc) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_open_vars_m8symbolic __v ∧ __kayo_fn_open_vars_m8symbolic_fuel __k p bound acc = .ok __v := by
  rw [open_vars_m8symbolic_dispatch] at __h
  cases __r : __kayo_fn_open_vars_m8symbolic_fuel __k p bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_vars_m8symbolic_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    KayoProg.eval (__kayo_req_open_vars_m8symbolic (ε := ε) p bound acc) (runFuel kayo_open_vars_m8symbolic_step __k) =
      match __kayo_fn_open_vars_m8symbolic_fuel __k p bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_vars_m8symbolic KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_vars_m8symbolic_dispatch]
  cases __kayo_fn_open_vars_m8symbolic_fuel __k p bound acc <;> rfl

theorem open_vars_m8symbolic_request_run (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    KayoProg.run (__kayo_req_open_vars_m8symbolic (ε := Empty) p bound acc) (runFuel kayo_open_vars_m8symbolic_step __k) = __kayo_fn_open_vars_m8symbolic_fuel __k p bound acc := by
  unfold KayoProg.run
  rw [open_vars_m8symbolic_request_eval]
  cases __kayo_fn_open_vars_m8symbolic_fuel __k p bound acc <;> rfl


theorem unused_mark_zero (p : KorePattern) (k : Int) :
    __kayo_fn_unused_mark_fuel 0 p k = .timeout := rfl

theorem unused_mark_raw_succ (__k : Nat) (p : KorePattern) (k : Int) :
    runFuel kayo_unused_mark_step (__k + 1) (.call_unused_mark p k) =
      tagOutcome kayo_unused_markOut.ret_unused_mark (KayoProg.run (__kayo_body_unused_mark p k) (runFuel kayo_unused_mark_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unused_mark p k) (runFuel kayo_unused_mark_step __k) kayo_unused_markOut.ret_unused_mark

theorem unused_mark_succ (__k : Nat) (p : KorePattern) (k : Int) :
    __kayo_fn_unused_mark_fuel (__k + 1) p k = KayoProg.run (__kayo_body_unused_mark p k) (runFuel kayo_unused_mark_step __k) := by
  unfold __kayo_fn_unused_mark_fuel
  rw [unused_mark_raw_succ]
  cases KayoProg.run (__kayo_body_unused_mark p k) (runFuel kayo_unused_mark_step __k) <;> rfl

theorem unused_mark_dispatch (__k : Nat) (p : KorePattern) (k : Int) :
    runFuel kayo_unused_mark_step __k (.call_unused_mark p k) = tagOutcome kayo_unused_markOut.ret_unused_mark (__kayo_fn_unused_mark_fuel __k p k) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unused_mark_raw_succ, unused_mark_succ]

theorem unused_mark_return_tag (__k : Nat) (p : KorePattern) (k : Int) (__out : kayo_unused_markOut)
    (__h : runFuel kayo_unused_mark_step __k (.call_unused_mark p k) = .ok __out) :
    ∃ __v : Int, __out = .ret_unused_mark __v ∧ __kayo_fn_unused_mark_fuel __k p k = .ok __v := by
  rw [unused_mark_dispatch] at __h
  cases __r : __kayo_fn_unused_mark_fuel __k p k <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unused_mark_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (k : Int) :
    KayoProg.eval (__kayo_req_unused_mark (ε := ε) p k) (runFuel kayo_unused_mark_step __k) =
      match __kayo_fn_unused_mark_fuel __k p k with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unused_mark KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unused_mark_dispatch]
  cases __kayo_fn_unused_mark_fuel __k p k <;> rfl

theorem unused_mark_request_run (__k : Nat) (p : KorePattern) (k : Int) :
    KayoProg.run (__kayo_req_unused_mark (ε := Empty) p k) (runFuel kayo_unused_mark_step __k) = __kayo_fn_unused_mark_fuel __k p k := by
  unfold KayoProg.run
  rw [unused_mark_request_eval]
  cases __kayo_fn_unused_mark_fuel __k p k <;> rfl


theorem only_marked_zero (p : KorePattern) :
    __kayo_fn_only_marked_fuel 0 p = .timeout := rfl

theorem only_marked_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_only_marked_step (__k + 1) (.call_only_marked p) =
      tagOutcome kayo_only_markedOut.ret_only_marked (KayoProg.run (__kayo_body_only_marked p) (runFuel kayo_only_marked_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_only_marked p) (runFuel kayo_only_marked_step __k) kayo_only_markedOut.ret_only_marked

theorem only_marked_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_only_marked_fuel (__k + 1) p = KayoProg.run (__kayo_body_only_marked p) (runFuel kayo_only_marked_step __k) := by
  unfold __kayo_fn_only_marked_fuel
  rw [only_marked_raw_succ]
  cases KayoProg.run (__kayo_body_only_marked p) (runFuel kayo_only_marked_step __k) <;> rfl

theorem only_marked_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_only_marked_step __k (.call_only_marked p) = tagOutcome kayo_only_markedOut.ret_only_marked (__kayo_fn_only_marked_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [only_marked_raw_succ, only_marked_succ]

theorem only_marked_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_only_markedOut)
    (__h : runFuel kayo_only_marked_step __k (.call_only_marked p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_only_marked __v ∧ __kayo_fn_only_marked_fuel __k p = .ok __v := by
  rw [only_marked_dispatch] at __h
  cases __r : __kayo_fn_only_marked_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem only_marked_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_only_marked (ε := ε) p) (runFuel kayo_only_marked_step __k) =
      match __kayo_fn_only_marked_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_only_marked KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, only_marked_dispatch]
  cases __kayo_fn_only_marked_fuel __k p <;> rfl

theorem only_marked_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_only_marked (ε := Empty) p) (runFuel kayo_only_marked_step __k) = __kayo_fn_only_marked_fuel __k p := by
  unfold KayoProg.run
  rw [only_marked_request_eval]
  cases __kayo_fn_only_marked_fuel __k p <;> rfl


end KayoSpec
