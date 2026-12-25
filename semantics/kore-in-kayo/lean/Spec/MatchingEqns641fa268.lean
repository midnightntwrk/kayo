module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem assign_frames_zero (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    __kayo_fn_assign_frames_fuel 0 th env c frames vis = .timeout := rfl

theorem assign_frames_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    runFuel kayo_assign_frames_step (__k + 1) (.call_assign_frames th env c frames vis) =
      tagOutcome kayo_assign_framesOut.ret_assign_frames (KayoProg.run (__kayo_body_assign_frames th env c frames vis) (runFuel kayo_assign_frames_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_assign_frames th env c frames vis) (runFuel kayo_assign_frames_step __k) kayo_assign_framesOut.ret_assign_frames

theorem assign_frames_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    __kayo_fn_assign_frames_fuel (__k + 1) th env c frames vis = KayoProg.run (__kayo_body_assign_frames th env c frames vis) (runFuel kayo_assign_frames_step __k) := by
  unfold __kayo_fn_assign_frames_fuel
  rw [assign_frames_raw_succ]
  cases KayoProg.run (__kayo_body_assign_frames th env c frames vis) (runFuel kayo_assign_frames_step __k) <;> rfl

theorem assign_frames_dispatch (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    runFuel kayo_assign_frames_step __k (.call_assign_frames th env c frames vis) = tagOutcome kayo_assign_framesOut.ret_assign_frames (__kayo_fn_assign_frames_fuel __k th env c frames vis) := by
  cases __k with
  | zero => rfl
  | succ k => rw [assign_frames_raw_succ, assign_frames_succ]

theorem assign_frames_return_tag (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) (__out : kayo_assign_framesOut)
    (__h : runFuel kayo_assign_frames_step __k (.call_assign_frames th env c frames vis) = .ok __out) :
    ∃ __v : Matches, __out = .ret_assign_frames __v ∧ __kayo_fn_assign_frames_fuel __k th env c frames vis = .ok __v := by
  rw [assign_frames_dispatch] at __h
  cases __r : __kayo_fn_assign_frames_fuel __k th env c frames vis <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem assign_frames_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    KayoProg.eval (__kayo_req_assign_frames (ε := ε) th env c frames vis) (runFuel kayo_assign_frames_step __k) =
      match __kayo_fn_assign_frames_fuel __k th env c frames vis with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_assign_frames KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, assign_frames_dispatch]
  cases __kayo_fn_assign_frames_fuel __k th env c frames vis <;> rfl

theorem assign_frames_request_run (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    KayoProg.run (__kayo_req_assign_frames (ε := Empty) th env c frames vis) (runFuel kayo_assign_frames_step __k) = __kayo_fn_assign_frames_fuel __k th env c frames vis := by
  unfold KayoProg.run
  rw [assign_frames_request_eval]
  cases __kayo_fn_assign_frames_fuel __k th env c frames vis <;> rfl


theorem args_uncovered_zero (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_args_uncovered_fuel 0 th ps qs ts = .timeout := rfl

theorem args_uncovered_raw_succ (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_args_uncovered_step (__k + 1) (.call_args_uncovered th ps qs ts) =
      tagOutcome kayo_args_uncoveredOut.ret_args_uncovered (KayoProg.run (__kayo_body_args_uncovered th ps qs ts) (runFuel kayo_args_uncovered_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_args_uncovered th ps qs ts) (runFuel kayo_args_uncovered_step __k) kayo_args_uncoveredOut.ret_args_uncovered

theorem args_uncovered_succ (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    __kayo_fn_args_uncovered_fuel (__k + 1) th ps qs ts = KayoProg.run (__kayo_body_args_uncovered th ps qs ts) (runFuel kayo_args_uncovered_step __k) := by
  unfold __kayo_fn_args_uncovered_fuel
  rw [args_uncovered_raw_succ]
  cases KayoProg.run (__kayo_body_args_uncovered th ps qs ts) (runFuel kayo_args_uncovered_step __k) <;> rfl

theorem args_uncovered_dispatch (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    runFuel kayo_args_uncovered_step __k (.call_args_uncovered th ps qs ts) = tagOutcome kayo_args_uncoveredOut.ret_args_uncovered (__kayo_fn_args_uncovered_fuel __k th ps qs ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [args_uncovered_raw_succ, args_uncovered_succ]

theorem args_uncovered_return_tag (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) (__out : kayo_args_uncoveredOut)
    (__h : runFuel kayo_args_uncovered_step __k (.call_args_uncovered th ps qs ts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_args_uncovered __v ∧ __kayo_fn_args_uncovered_fuel __k th ps qs ts = .ok __v := by
  rw [args_uncovered_dispatch] at __h
  cases __r : __kayo_fn_args_uncovered_fuel __k th ps qs ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem args_uncovered_request_eval {ε : Type} (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_args_uncovered (ε := ε) th ps qs ts) (runFuel kayo_args_uncovered_step __k) =
      match __kayo_fn_args_uncovered_fuel __k th ps qs ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_args_uncovered KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, args_uncovered_dispatch]
  cases __kayo_fn_args_uncovered_fuel __k th ps qs ts <;> rfl

theorem args_uncovered_request_run (__k : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) :
    KayoProg.run (__kayo_req_args_uncovered (ε := Empty) th ps qs ts) (runFuel kayo_args_uncovered_step __k) = __kayo_fn_args_uncovered_fuel __k th ps qs ts := by
  unfold KayoProg.run
  rw [args_uncovered_request_eval]
  cases __kayo_fn_args_uncovered_fuel __k th ps qs ts <;> rfl


theorem match_call_zero (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_call_fuel 0 th env p t = .timeout := rfl

theorem match_call_raw_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_match_call_step (__k + 1) (.call_match_call th env p t) =
      tagOutcome kayo_match_callOut.ret_match_call (KayoProg.run (__kayo_body_match_call th env p t) (runFuel kayo_match_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_call th env p t) (runFuel kayo_match_call_step __k) kayo_match_callOut.ret_match_call

theorem match_call_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_call_fuel (__k + 1) th env p t = KayoProg.run (__kayo_body_match_call th env p t) (runFuel kayo_match_call_step __k) := by
  unfold __kayo_fn_match_call_fuel
  rw [match_call_raw_succ]
  cases KayoProg.run (__kayo_body_match_call th env p t) (runFuel kayo_match_call_step __k) <;> rfl

theorem match_call_dispatch (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_match_call_step __k (.call_match_call th env p t) = tagOutcome kayo_match_callOut.ret_match_call (__kayo_fn_match_call_fuel __k th env p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_call_raw_succ, match_call_succ]

theorem match_call_return_tag (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (__out : kayo_match_callOut)
    (__h : runFuel kayo_match_call_step __k (.call_match_call th env p t) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_call __v ∧ __kayo_fn_match_call_fuel __k th env p t = .ok __v := by
  rw [match_call_dispatch] at __h
  cases __r : __kayo_fn_match_call_fuel __k th env p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_call_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_match_call (ε := ε) th env p t) (runFuel kayo_match_call_step __k) =
      match __kayo_fn_match_call_fuel __k th env p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_call_dispatch]
  cases __kayo_fn_match_call_fuel __k th env p t <;> rfl

theorem match_call_request_run (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_match_call (ε := Empty) th env p t) (runFuel kayo_match_call_step __k) = __kayo_fn_match_call_fuel __k th env p t := by
  unfold KayoProg.run
  rw [match_call_request_eval]
  cases __kayo_fn_match_call_fuel __k th env p t <;> rfl


theorem match_sorts_zero (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    __kayo_fn_match_sorts_fuel 0 env ps ts = .timeout := rfl

theorem match_sorts_raw_succ (__k : Nat) (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    runFuel kayo_match_sorts_step (__k + 1) (.call_match_sorts env ps ts) =
      tagOutcome kayo_match_sortsOut.ret_match_sorts (KayoProg.run (__kayo_body_match_sorts env ps ts) (runFuel kayo_match_sorts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_sorts env ps ts) (runFuel kayo_match_sorts_step __k) kayo_match_sortsOut.ret_match_sorts

theorem match_sorts_succ (__k : Nat) (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    __kayo_fn_match_sorts_fuel (__k + 1) env ps ts = KayoProg.run (__kayo_body_match_sorts env ps ts) (runFuel kayo_match_sorts_step __k) := by
  unfold __kayo_fn_match_sorts_fuel
  rw [match_sorts_raw_succ]
  cases KayoProg.run (__kayo_body_match_sorts env ps ts) (runFuel kayo_match_sorts_step __k) <;> rfl

theorem match_sorts_dispatch (__k : Nat) (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    runFuel kayo_match_sorts_step __k (.call_match_sorts env ps ts) = tagOutcome kayo_match_sortsOut.ret_match_sorts (__kayo_fn_match_sorts_fuel __k env ps ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_sorts_raw_succ, match_sorts_succ]

theorem match_sorts_return_tag (__k : Nat) (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) (__out : kayo_match_sortsOut)
    (__h : runFuel kayo_match_sorts_step __k (.call_match_sorts env ps ts) = .ok __out) :
    ∃ __v : (Option Env), __out = .ret_match_sorts __v ∧ __kayo_fn_match_sorts_fuel __k env ps ts = .ok __v := by
  rw [match_sorts_dispatch] at __h
  cases __r : __kayo_fn_match_sorts_fuel __k env ps ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_sorts_request_eval {ε : Type} (__k : Nat) (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    KayoProg.eval (__kayo_req_match_sorts (ε := ε) env ps ts) (runFuel kayo_match_sorts_step __k) =
      match __kayo_fn_match_sorts_fuel __k env ps ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_sorts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_sorts_dispatch]
  cases __kayo_fn_match_sorts_fuel __k env ps ts <;> rfl

theorem match_sorts_request_run (__k : Nat) (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    KayoProg.run (__kayo_req_match_sorts (ε := Empty) env ps ts) (runFuel kayo_match_sorts_step __k) = __kayo_fn_match_sorts_fuel __k env ps ts := by
  unfold KayoProg.run
  rw [match_sorts_request_eval]
  cases __kayo_fn_match_sorts_fuel __k env ps ts <;> rfl


end KayoSpec
