module
public import Spec.Facts

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fc_close_zero (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) :
    __kayo_fn_fc_close_fuel 0 th nodes reps rounds = .timeout := rfl

theorem fc_close_raw_succ (__k : Nat) (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) :
    runFuel kayo_fc_close_step (__k + 1) (.call_fc_close th nodes reps rounds) =
      tagOutcome kayo_fc_closeOut.ret_fc_close (KayoProg.run (__kayo_body_fc_close th nodes reps rounds) (runFuel kayo_fc_close_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_close th nodes reps rounds) (runFuel kayo_fc_close_step __k) kayo_fc_closeOut.ret_fc_close

theorem fc_close_succ (__k : Nat) (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) :
    __kayo_fn_fc_close_fuel (__k + 1) th nodes reps rounds = KayoProg.run (__kayo_body_fc_close th nodes reps rounds) (runFuel kayo_fc_close_step __k) := by
  unfold __kayo_fn_fc_close_fuel
  rw [fc_close_raw_succ]
  cases KayoProg.run (__kayo_body_fc_close th nodes reps rounds) (runFuel kayo_fc_close_step __k) <;> rfl

theorem fc_close_dispatch (__k : Nat) (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) :
    runFuel kayo_fc_close_step __k (.call_fc_close th nodes reps rounds) = tagOutcome kayo_fc_closeOut.ret_fc_close (__kayo_fn_fc_close_fuel __k th nodes reps rounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_close_raw_succ, fc_close_succ]

theorem fc_close_return_tag (__k : Nat) (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) (__out : kayo_fc_closeOut)
    (__h : runFuel kayo_fc_close_step __k (.call_fc_close th nodes reps rounds) = .ok __out) :
    ∃ __v : Classes, __out = .ret_fc_close __v ∧ __kayo_fn_fc_close_fuel __k th nodes reps rounds = .ok __v := by
  rw [fc_close_dispatch] at __h
  cases __r : __kayo_fn_fc_close_fuel __k th nodes reps rounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_close_request_eval {ε : Type} (__k : Nat) (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) :
    KayoProg.eval (__kayo_req_fc_close (ε := ε) th nodes reps rounds) (runFuel kayo_fc_close_step __k) =
      match __kayo_fn_fc_close_fuel __k th nodes reps rounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_close KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_close_dispatch]
  cases __kayo_fn_fc_close_fuel __k th nodes reps rounds <;> rfl

theorem fc_close_request_run (__k : Nat) (th : Theory) (nodes : (List Node)) (reps : (KayoMap String String)) (rounds : Int) :
    KayoProg.run (__kayo_req_fc_close (ε := Empty) th nodes reps rounds) (runFuel kayo_fc_close_step __k) = __kayo_fn_fc_close_fuel __k th nodes reps rounds := by
  unfold KayoProg.run
  rw [fc_close_request_eval]
  cases __kayo_fn_fc_close_fuel __k th nodes reps rounds <;> rfl


theorem fc_union_all_zero (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) :
    __kayo_fn_fc_union_all_fuel 0 reps xs ys = .timeout := rfl

theorem fc_union_all_raw_succ (__k : Nat) (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) :
    runFuel kayo_fc_union_all_step (__k + 1) (.call_fc_union_all reps xs ys) =
      tagOutcome kayo_fc_union_allOut.ret_fc_union_all (KayoProg.run (__kayo_body_fc_union_all reps xs ys) (runFuel kayo_fc_union_all_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_union_all reps xs ys) (runFuel kayo_fc_union_all_step __k) kayo_fc_union_allOut.ret_fc_union_all

theorem fc_union_all_succ (__k : Nat) (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) :
    __kayo_fn_fc_union_all_fuel (__k + 1) reps xs ys = KayoProg.run (__kayo_body_fc_union_all reps xs ys) (runFuel kayo_fc_union_all_step __k) := by
  unfold __kayo_fn_fc_union_all_fuel
  rw [fc_union_all_raw_succ]
  cases KayoProg.run (__kayo_body_fc_union_all reps xs ys) (runFuel kayo_fc_union_all_step __k) <;> rfl

theorem fc_union_all_dispatch (__k : Nat) (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) :
    runFuel kayo_fc_union_all_step __k (.call_fc_union_all reps xs ys) = tagOutcome kayo_fc_union_allOut.ret_fc_union_all (__kayo_fn_fc_union_all_fuel __k reps xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_union_all_raw_succ, fc_union_all_succ]

theorem fc_union_all_return_tag (__k : Nat) (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) (__out : kayo_fc_union_allOut)
    (__h : runFuel kayo_fc_union_all_step __k (.call_fc_union_all reps xs ys) = .ok __out) :
    ∃ __v : (KayoMap String String), __out = .ret_fc_union_all __v ∧ __kayo_fn_fc_union_all_fuel __k reps xs ys = .ok __v := by
  rw [fc_union_all_dispatch] at __h
  cases __r : __kayo_fn_fc_union_all_fuel __k reps xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_union_all_request_eval {ε : Type} (__k : Nat) (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) :
    KayoProg.eval (__kayo_req_fc_union_all (ε := ε) reps xs ys) (runFuel kayo_fc_union_all_step __k) =
      match __kayo_fn_fc_union_all_fuel __k reps xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_union_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_union_all_dispatch]
  cases __kayo_fn_fc_union_all_fuel __k reps xs ys <;> rfl

theorem fc_union_all_request_run (__k : Nat) (reps : (KayoMap String String)) (xs : (List String)) (ys : (List String)) :
    KayoProg.run (__kayo_req_fc_union_all (ε := Empty) reps xs ys) (runFuel kayo_fc_union_all_step __k) = __kayo_fn_fc_union_all_fuel __k reps xs ys := by
  unfold KayoProg.run
  rw [fc_union_all_request_eval]
  cases __kayo_fn_fc_union_all_fuel __k reps xs ys <;> rfl


theorem fc_reduce_zero (k : Known) (reps : (KayoMap String String)) (f : Fm) :
    __kayo_fn_fc_reduce_fuel 0 k reps f = .timeout := rfl

theorem fc_reduce_raw_succ (__k : Nat) (k : Known) (reps : (KayoMap String String)) (f : Fm) :
    runFuel kayo_fc_reduce_step (__k + 1) (.call_fc_reduce k reps f) =
      tagOutcome kayo_fc_reduceOut.ret_fc_reduce (KayoProg.run (__kayo_body_fc_reduce k reps f) (runFuel kayo_fc_reduce_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_reduce k reps f) (runFuel kayo_fc_reduce_step __k) kayo_fc_reduceOut.ret_fc_reduce

theorem fc_reduce_succ (__k : Nat) (k : Known) (reps : (KayoMap String String)) (f : Fm) :
    __kayo_fn_fc_reduce_fuel (__k + 1) k reps f = KayoProg.run (__kayo_body_fc_reduce k reps f) (runFuel kayo_fc_reduce_step __k) := by
  unfold __kayo_fn_fc_reduce_fuel
  rw [fc_reduce_raw_succ]
  cases KayoProg.run (__kayo_body_fc_reduce k reps f) (runFuel kayo_fc_reduce_step __k) <;> rfl

theorem fc_reduce_dispatch (__k : Nat) (k : Known) (reps : (KayoMap String String)) (f : Fm) :
    runFuel kayo_fc_reduce_step __k (.call_fc_reduce k reps f) = tagOutcome kayo_fc_reduceOut.ret_fc_reduce (__kayo_fn_fc_reduce_fuel __k k reps f) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_reduce_raw_succ, fc_reduce_succ]

theorem fc_reduce_return_tag (__k : Nat) (k : Known) (reps : (KayoMap String String)) (f : Fm) (__out : kayo_fc_reduceOut)
    (__h : runFuel kayo_fc_reduce_step __k (.call_fc_reduce k reps f) = .ok __out) :
    ∃ __v : Fm, __out = .ret_fc_reduce __v ∧ __kayo_fn_fc_reduce_fuel __k k reps f = .ok __v := by
  rw [fc_reduce_dispatch] at __h
  cases __r : __kayo_fn_fc_reduce_fuel __k k reps f <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_reduce_request_eval {ε : Type} (__k : Nat) (k : Known) (reps : (KayoMap String String)) (f : Fm) :
    KayoProg.eval (__kayo_req_fc_reduce (ε := ε) k reps f) (runFuel kayo_fc_reduce_step __k) =
      match __kayo_fn_fc_reduce_fuel __k k reps f with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_reduce KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_reduce_dispatch]
  cases __kayo_fn_fc_reduce_fuel __k k reps f <;> rfl

theorem fc_reduce_request_run (__k : Nat) (k : Known) (reps : (KayoMap String String)) (f : Fm) :
    KayoProg.run (__kayo_req_fc_reduce (ε := Empty) k reps f) (runFuel kayo_fc_reduce_step __k) = __kayo_fn_fc_reduce_fuel __k k reps f := by
  unfold KayoProg.run
  rw [fc_reduce_request_eval]
  cases __kayo_fn_fc_reduce_fuel __k k reps f <;> rfl


end KayoSpec
