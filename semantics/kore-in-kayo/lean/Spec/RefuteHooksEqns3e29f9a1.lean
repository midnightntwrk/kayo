module
public import Spec.RefuteHooks

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem hk_cond_truth_zero (th : Theory) (c : KorePattern) :
    __kayo_fn_hk_cond_truth_fuel 0 th c = .timeout := rfl

theorem hk_cond_truth_raw_succ (__k : Nat) (th : Theory) (c : KorePattern) :
    runFuel kayo_hk_cond_truth_step (__k + 1) (.call_hk_cond_truth th c) =
      tagOutcome kayo_hk_cond_truthOut.ret_hk_cond_truth (KayoProg.run (__kayo_body_hk_cond_truth th c) (runFuel kayo_hk_cond_truth_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hk_cond_truth th c) (runFuel kayo_hk_cond_truth_step __k) kayo_hk_cond_truthOut.ret_hk_cond_truth

theorem hk_cond_truth_succ (__k : Nat) (th : Theory) (c : KorePattern) :
    __kayo_fn_hk_cond_truth_fuel (__k + 1) th c = KayoProg.run (__kayo_body_hk_cond_truth th c) (runFuel kayo_hk_cond_truth_step __k) := by
  unfold __kayo_fn_hk_cond_truth_fuel
  rw [hk_cond_truth_raw_succ]
  cases KayoProg.run (__kayo_body_hk_cond_truth th c) (runFuel kayo_hk_cond_truth_step __k) <;> rfl

theorem hk_cond_truth_dispatch (__k : Nat) (th : Theory) (c : KorePattern) :
    runFuel kayo_hk_cond_truth_step __k (.call_hk_cond_truth th c) = tagOutcome kayo_hk_cond_truthOut.ret_hk_cond_truth (__kayo_fn_hk_cond_truth_fuel __k th c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hk_cond_truth_raw_succ, hk_cond_truth_succ]

theorem hk_cond_truth_return_tag (__k : Nat) (th : Theory) (c : KorePattern) (__out : kayo_hk_cond_truthOut)
    (__h : runFuel kayo_hk_cond_truth_step __k (.call_hk_cond_truth th c) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_hk_cond_truth __v ∧ __kayo_fn_hk_cond_truth_fuel __k th c = .ok __v := by
  rw [hk_cond_truth_dispatch] at __h
  cases __r : __kayo_fn_hk_cond_truth_fuel __k th c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hk_cond_truth_request_eval {ε : Type} (__k : Nat) (th : Theory) (c : KorePattern) :
    KayoProg.eval (__kayo_req_hk_cond_truth (ε := ε) th c) (runFuel kayo_hk_cond_truth_step __k) =
      match __kayo_fn_hk_cond_truth_fuel __k th c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hk_cond_truth KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hk_cond_truth_dispatch]
  cases __kayo_fn_hk_cond_truth_fuel __k th c <;> rfl

theorem hk_cond_truth_request_run (__k : Nat) (th : Theory) (c : KorePattern) :
    KayoProg.run (__kayo_req_hk_cond_truth (ε := Empty) th c) (runFuel kayo_hk_cond_truth_step __k) = __kayo_fn_hk_cond_truth_fuel __k th c := by
  unfold KayoProg.run
  rw [hk_cond_truth_request_eval]
  cases __kayo_fn_hk_cond_truth_fuel __k th c <;> rfl


theorem hk_spine_zero (p : KorePattern) :
    __kayo_fn_hk_spine_fuel 0 p = .timeout := rfl

theorem hk_spine_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_hk_spine_step (__k + 1) (.call_hk_spine p) =
      tagOutcome kayo_hk_spineOut.ret_hk_spine (KayoProg.run (__kayo_body_hk_spine p) (runFuel kayo_hk_spine_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hk_spine p) (runFuel kayo_hk_spine_step __k) kayo_hk_spineOut.ret_hk_spine

theorem hk_spine_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_hk_spine_fuel (__k + 1) p = KayoProg.run (__kayo_body_hk_spine p) (runFuel kayo_hk_spine_step __k) := by
  unfold __kayo_fn_hk_spine_fuel
  rw [hk_spine_raw_succ]
  cases KayoProg.run (__kayo_body_hk_spine p) (runFuel kayo_hk_spine_step __k) <;> rfl

theorem hk_spine_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_hk_spine_step __k (.call_hk_spine p) = tagOutcome kayo_hk_spineOut.ret_hk_spine (__kayo_fn_hk_spine_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hk_spine_raw_succ, hk_spine_succ]

theorem hk_spine_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_hk_spineOut)
    (__h : runFuel kayo_hk_spine_step __k (.call_hk_spine p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_hk_spine __v ∧ __kayo_fn_hk_spine_fuel __k p = .ok __v := by
  rw [hk_spine_dispatch] at __h
  cases __r : __kayo_fn_hk_spine_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hk_spine_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_hk_spine (ε := ε) p) (runFuel kayo_hk_spine_step __k) =
      match __kayo_fn_hk_spine_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hk_spine KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hk_spine_dispatch]
  cases __kayo_fn_hk_spine_fuel __k p <;> rfl

theorem hk_spine_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_hk_spine (ε := Empty) p) (runFuel kayo_hk_spine_step __k) = __kayo_fn_hk_spine_fuel __k p := by
  unfold KayoProg.run
  rw [hk_spine_request_eval]
  cases __kayo_fn_hk_spine_fuel __k p <;> rfl


theorem hk_paint_rounds_zero (cs : (KayoMap String Int)) (edges : (List (String × String))) (rounds : Int) :
    __kayo_fn_hk_paint_rounds_fuel 0 cs edges rounds = .timeout := rfl

theorem hk_paint_rounds_raw_succ (__k : Nat) (cs : (KayoMap String Int)) (edges : (List (String × String))) (rounds : Int) :
    runFuel kayo_hk_paint_rounds_step (__k + 1) (.call_hk_paint_rounds cs edges rounds) =
      tagOutcome kayo_hk_paint_roundsOut.ret_hk_paint_rounds (KayoProg.run (__kayo_body_hk_paint_rounds cs edges rounds) (runFuel kayo_hk_paint_rounds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hk_paint_rounds cs edges rounds) (runFuel kayo_hk_paint_rounds_step __k) kayo_hk_paint_roundsOut.ret_hk_paint_rounds

theorem hk_paint_rounds_succ (__k : Nat) (cs : (KayoMap String Int)) (edges : (List (String × String))) (rounds : Int) :
    __kayo_fn_hk_paint_rounds_fuel (__k + 1) cs edges rounds = KayoProg.run (__kayo_body_hk_paint_rounds cs edges rounds) (runFuel kayo_hk_paint_rounds_step __k) := by
  unfold __kayo_fn_hk_paint_rounds_fuel
  rw [hk_paint_rounds_raw_succ]
  cases KayoProg.run (__kayo_body_hk_paint_rounds cs edges rounds) (runFuel kayo_hk_paint_rounds_step __k) <;> rfl

theorem hk_paint_rounds_dispatch (__k : Nat) (cs : (KayoMap String Int)) (edges : (List (String × String))) (rounds : Int) :
    runFuel kayo_hk_paint_rounds_step __k (.call_hk_paint_rounds cs edges rounds) = tagOutcome kayo_hk_paint_roundsOut.ret_hk_paint_rounds (__kayo_fn_hk_paint_rounds_fuel __k cs edges rounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hk_paint_rounds_raw_succ, hk_paint_rounds_succ]

theorem hk_paint_rounds_return_tag (__k : Nat) (cs : (KayoMap String Int)) (edges : (List (String × String))) (rounds : Int) (__out : kayo_hk_paint_roundsOut)
    (__h : runFuel kayo_hk_paint_rounds_step __k (.call_hk_paint_rounds cs edges rounds) = .ok __out) :
    ∃ __v : Bool, __out = .ret_hk_paint_rounds __v ∧ __kayo_fn_hk_paint_rounds_fuel __k cs edges rounds = .ok __v := by
  rw [hk_paint_rounds_dispatch] at __h
  cases __r : __kayo_fn_hk_paint_rounds_fuel __k cs edges rounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hk_paint_rounds_request_eval {ε : Type} (__k : Nat) (cs : (KayoMap String Int)) (edges : (List (String × String))) (rounds : Int) :
    KayoProg.eval (__kayo_req_hk_paint_rounds (ε := ε) cs edges rounds) (runFuel kayo_hk_paint_rounds_step __k) =
      match __kayo_fn_hk_paint_rounds_fuel __k cs edges rounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hk_paint_rounds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hk_paint_rounds_dispatch]
  cases __kayo_fn_hk_paint_rounds_fuel __k cs edges rounds <;> rfl

theorem hk_paint_rounds_request_run (__k : Nat) (cs : (KayoMap String Int)) (edges : (List (String × String))) (rounds : Int) :
    KayoProg.run (__kayo_req_hk_paint_rounds (ε := Empty) cs edges rounds) (runFuel kayo_hk_paint_rounds_step __k) = __kayo_fn_hk_paint_rounds_fuel __k cs edges rounds := by
  unfold KayoProg.run
  rw [hk_paint_rounds_request_eval]
  cases __kayo_fn_hk_paint_rounds_fuel __k cs edges rounds <;> rfl


theorem hk_hval_args_zero (th : Theory) (xs : (List KorePattern)) :
    __kayo_fn_hk_hval_args_fuel 0 th xs = .timeout := rfl

theorem hk_hval_args_raw_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    runFuel kayo_hk_hval_args_step (__k + 1) (.call_hk_hval_args th xs) =
      tagOutcome kayo_hk_hval_argsOut.ret_hk_hval_args (KayoProg.run (__kayo_body_hk_hval_args th xs) (runFuel kayo_hk_hval_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hk_hval_args th xs) (runFuel kayo_hk_hval_args_step __k) kayo_hk_hval_argsOut.ret_hk_hval_args

theorem hk_hval_args_succ (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    __kayo_fn_hk_hval_args_fuel (__k + 1) th xs = KayoProg.run (__kayo_body_hk_hval_args th xs) (runFuel kayo_hk_hval_args_step __k) := by
  unfold __kayo_fn_hk_hval_args_fuel
  rw [hk_hval_args_raw_succ]
  cases KayoProg.run (__kayo_body_hk_hval_args th xs) (runFuel kayo_hk_hval_args_step __k) <;> rfl

theorem hk_hval_args_dispatch (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    runFuel kayo_hk_hval_args_step __k (.call_hk_hval_args th xs) = tagOutcome kayo_hk_hval_argsOut.ret_hk_hval_args (__kayo_fn_hk_hval_args_fuel __k th xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hk_hval_args_raw_succ, hk_hval_args_succ]

theorem hk_hval_args_return_tag (__k : Nat) (th : Theory) (xs : (List KorePattern)) (__out : kayo_hk_hval_argsOut)
    (__h : runFuel kayo_hk_hval_args_step __k (.call_hk_hval_args th xs) = .ok __out) :
    ∃ __v : ((List KorePattern) × Int), __out = .ret_hk_hval_args __v ∧ __kayo_fn_hk_hval_args_fuel __k th xs = .ok __v := by
  rw [hk_hval_args_dispatch] at __h
  cases __r : __kayo_fn_hk_hval_args_fuel __k th xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hk_hval_args_request_eval {ε : Type} (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_hk_hval_args (ε := ε) th xs) (runFuel kayo_hk_hval_args_step __k) =
      match __kayo_fn_hk_hval_args_fuel __k th xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hk_hval_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hk_hval_args_dispatch]
  cases __kayo_fn_hk_hval_args_fuel __k th xs <;> rfl

theorem hk_hval_args_request_run (__k : Nat) (th : Theory) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_hk_hval_args (ε := Empty) th xs) (runFuel kayo_hk_hval_args_step __k) = __kayo_fn_hk_hval_args_fuel __k th xs := by
  unfold KayoProg.run
  rw [hk_hval_args_request_eval]
  cases __kayo_fn_hk_hval_args_fuel __k th xs <;> rfl


theorem hk_hval_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_hk_hval_fuel 0 th p = .timeout := rfl

theorem hk_hval_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_hk_hval_args_step (__k + 1) (.call_hk_hval th p) =
      tagOutcome kayo_hk_hval_argsOut.ret_hk_hval (KayoProg.run (__kayo_body_hk_hval th p) (runFuel kayo_hk_hval_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hk_hval th p) (runFuel kayo_hk_hval_args_step __k) kayo_hk_hval_argsOut.ret_hk_hval

theorem hk_hval_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_hk_hval_fuel (__k + 1) th p = KayoProg.run (__kayo_body_hk_hval th p) (runFuel kayo_hk_hval_args_step __k) := by
  unfold __kayo_fn_hk_hval_fuel
  rw [hk_hval_raw_succ]
  cases KayoProg.run (__kayo_body_hk_hval th p) (runFuel kayo_hk_hval_args_step __k) <;> rfl

theorem hk_hval_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_hk_hval_args_step __k (.call_hk_hval th p) = tagOutcome kayo_hk_hval_argsOut.ret_hk_hval (__kayo_fn_hk_hval_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hk_hval_raw_succ, hk_hval_succ]

theorem hk_hval_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_hk_hval_argsOut)
    (__h : runFuel kayo_hk_hval_args_step __k (.call_hk_hval th p) = .ok __out) :
    ∃ __v : HkHv, __out = .ret_hk_hval __v ∧ __kayo_fn_hk_hval_fuel __k th p = .ok __v := by
  rw [hk_hval_dispatch] at __h
  cases __r : __kayo_fn_hk_hval_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hk_hval_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_hk_hval (ε := ε) th p) (runFuel kayo_hk_hval_args_step __k) =
      match __kayo_fn_hk_hval_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hk_hval KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hk_hval_dispatch]
  cases __kayo_fn_hk_hval_fuel __k th p <;> rfl

theorem hk_hval_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_hk_hval (ε := Empty) th p) (runFuel kayo_hk_hval_args_step __k) = __kayo_fn_hk_hval_fuel __k th p := by
  unfold KayoProg.run
  rw [hk_hval_request_eval]
  cases __kayo_fn_hk_hval_fuel __k th p <;> rfl


end KayoSpec
