module
public import Spec.BuiltinsWorld

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem standing_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_standing_fuel 0 th p = .timeout := rfl

theorem standing_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_standing_step (__k + 1) (.call_standing th p) =
      tagOutcome kayo_standingOut.ret_standing (KayoProg.run (__kayo_body_standing th p) (runFuel kayo_standing_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_standing th p) (runFuel kayo_standing_step __k) kayo_standingOut.ret_standing

theorem standing_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_standing_fuel (__k + 1) th p = KayoProg.run (__kayo_body_standing th p) (runFuel kayo_standing_step __k) := by
  unfold __kayo_fn_standing_fuel
  rw [standing_raw_succ]
  cases KayoProg.run (__kayo_body_standing th p) (runFuel kayo_standing_step __k) <;> rfl

theorem standing_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_standing_step __k (.call_standing th p) = tagOutcome kayo_standingOut.ret_standing (__kayo_fn_standing_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [standing_raw_succ, standing_succ]

theorem standing_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_standingOut)
    (__h : runFuel kayo_standing_step __k (.call_standing th p) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_standing __v ∧ __kayo_fn_standing_fuel __k th p = .ok __v := by
  rw [standing_dispatch] at __h
  cases __r : __kayo_fn_standing_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem standing_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_standing (ε := ε) th p) (runFuel kayo_standing_step __k) =
      match __kayo_fn_standing_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_standing KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, standing_dispatch]
  cases __kayo_fn_standing_fuel __k th p <;> rfl

theorem standing_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_standing (ε := Empty) th p) (runFuel kayo_standing_step __k) = __kayo_fn_standing_fuel __k th p := by
  unfold KayoProg.run
  rw [standing_request_eval]
  cases __kayo_fn_standing_fuel __k th p <;> rfl


theorem one_valued_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_one_valued_fuel 0 th p = .timeout := rfl

theorem one_valued_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_standing_step (__k + 1) (.call_one_valued th p) =
      tagOutcome kayo_standingOut.ret_one_valued (KayoProg.run (__kayo_body_one_valued th p) (runFuel kayo_standing_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_one_valued th p) (runFuel kayo_standing_step __k) kayo_standingOut.ret_one_valued

theorem one_valued_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_one_valued_fuel (__k + 1) th p = KayoProg.run (__kayo_body_one_valued th p) (runFuel kayo_standing_step __k) := by
  unfold __kayo_fn_one_valued_fuel
  rw [one_valued_raw_succ]
  cases KayoProg.run (__kayo_body_one_valued th p) (runFuel kayo_standing_step __k) <;> rfl

theorem one_valued_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_standing_step __k (.call_one_valued th p) = tagOutcome kayo_standingOut.ret_one_valued (__kayo_fn_one_valued_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [one_valued_raw_succ, one_valued_succ]

theorem one_valued_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_standingOut)
    (__h : runFuel kayo_standing_step __k (.call_one_valued th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_one_valued __v ∧ __kayo_fn_one_valued_fuel __k th p = .ok __v := by
  rw [one_valued_dispatch] at __h
  cases __r : __kayo_fn_one_valued_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem one_valued_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_one_valued (ε := ε) th p) (runFuel kayo_standing_step __k) =
      match __kayo_fn_one_valued_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_one_valued KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, one_valued_dispatch]
  cases __kayo_fn_one_valued_fuel __k th p <;> rfl

theorem one_valued_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_one_valued (ε := Empty) th p) (runFuel kayo_standing_step __k) = __kayo_fn_one_valued_fuel __k th p := by
  unfold KayoProg.run
  rw [one_valued_request_eval]
  cases __kayo_fn_one_valued_fuel __k th p <;> rfl


theorem world_hook_zero (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_world_hook_fuel 0 th key f args = .timeout := rfl

theorem world_hook_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_standing_step (__k + 1) (.call_world_hook th key f args) =
      tagOutcome kayo_standingOut.ret_world_hook (KayoProg.run (__kayo_body_world_hook th key f args) (runFuel kayo_standing_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_world_hook th key f args) (runFuel kayo_standing_step __k) kayo_standingOut.ret_world_hook

theorem world_hook_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_world_hook_fuel (__k + 1) th key f args = KayoProg.run (__kayo_body_world_hook th key f args) (runFuel kayo_standing_step __k) := by
  unfold __kayo_fn_world_hook_fuel
  rw [world_hook_raw_succ]
  cases KayoProg.run (__kayo_body_world_hook th key f args) (runFuel kayo_standing_step __k) <;> rfl

theorem world_hook_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_standing_step __k (.call_world_hook th key f args) = tagOutcome kayo_standingOut.ret_world_hook (__kayo_fn_world_hook_fuel __k th key f args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [world_hook_raw_succ, world_hook_succ]

theorem world_hook_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) (__out : kayo_standingOut)
    (__h : runFuel kayo_standing_step __k (.call_world_hook th key f args) = .ok __out) :
    ∃ __v : JwOut, __out = .ret_world_hook __v ∧ __kayo_fn_world_hook_fuel __k th key f args = .ok __v := by
  rw [world_hook_dispatch] at __h
  cases __r : __kayo_fn_world_hook_fuel __k th key f args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem world_hook_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_world_hook (ε := ε) th key f args) (runFuel kayo_standing_step __k) =
      match __kayo_fn_world_hook_fuel __k th key f args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_world_hook KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, world_hook_dispatch]
  cases __kayo_fn_world_hook_fuel __k th key f args <;> rfl

theorem world_hook_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_world_hook (ε := Empty) th key f args) (runFuel kayo_standing_step __k) = __kayo_fn_world_hook_fuel __k th key f args := by
  unfold KayoProg.run
  rw [world_hook_request_eval]
  cases __kayo_fn_world_hook_fuel __k th key f args <;> rfl


theorem jw_hook_zero (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) :
    __kayo_fn_jw_hook_fuel 0 th key f hs args = .timeout := rfl

theorem jw_hook_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) :
    runFuel kayo_standing_step (__k + 1) (.call_jw_hook th key f hs args) =
      tagOutcome kayo_standingOut.ret_jw_hook (KayoProg.run (__kayo_body_jw_hook th key f hs args) (runFuel kayo_standing_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_jw_hook th key f hs args) (runFuel kayo_standing_step __k) kayo_standingOut.ret_jw_hook

theorem jw_hook_succ (__k : Nat) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) :
    __kayo_fn_jw_hook_fuel (__k + 1) th key f hs args = KayoProg.run (__kayo_body_jw_hook th key f hs args) (runFuel kayo_standing_step __k) := by
  unfold __kayo_fn_jw_hook_fuel
  rw [jw_hook_raw_succ]
  cases KayoProg.run (__kayo_body_jw_hook th key f hs args) (runFuel kayo_standing_step __k) <;> rfl

theorem jw_hook_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) :
    runFuel kayo_standing_step __k (.call_jw_hook th key f hs args) = tagOutcome kayo_standingOut.ret_jw_hook (__kayo_fn_jw_hook_fuel __k th key f hs args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [jw_hook_raw_succ, jw_hook_succ]

theorem jw_hook_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) (__out : kayo_standingOut)
    (__h : runFuel kayo_standing_step __k (.call_jw_hook th key f hs args) = .ok __out) :
    ∃ __v : JwOut, __out = .ret_jw_hook __v ∧ __kayo_fn_jw_hook_fuel __k th key f hs args = .ok __v := by
  rw [jw_hook_dispatch] at __h
  cases __r : __kayo_fn_jw_hook_fuel __k th key f hs args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem jw_hook_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_jw_hook (ε := ε) th key f hs args) (runFuel kayo_standing_step __k) =
      match __kayo_fn_jw_hook_fuel __k th key f hs args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_jw_hook KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, jw_hook_dispatch]
  cases __kayo_fn_jw_hook_fuel __k th key f hs args <;> rfl

theorem jw_hook_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_jw_hook (ε := Empty) th key f hs args) (runFuel kayo_standing_step __k) = __kayo_fn_jw_hook_fuel __k th key f hs args := by
  unfold KayoProg.run
  rw [jw_hook_request_eval]
  cases __kayo_fn_jw_hook_fuel __k th key f hs args <;> rfl


theorem walk_ok_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_walk_ok_fuel 0 th p = .timeout := rfl

theorem walk_ok_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_walk_ok_step (__k + 1) (.call_walk_ok th p) =
      tagOutcome kayo_walk_okOut.ret_walk_ok (KayoProg.run (__kayo_body_walk_ok th p) (runFuel kayo_walk_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_walk_ok th p) (runFuel kayo_walk_ok_step __k) kayo_walk_okOut.ret_walk_ok

theorem walk_ok_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_walk_ok_fuel (__k + 1) th p = KayoProg.run (__kayo_body_walk_ok th p) (runFuel kayo_walk_ok_step __k) := by
  unfold __kayo_fn_walk_ok_fuel
  rw [walk_ok_raw_succ]
  cases KayoProg.run (__kayo_body_walk_ok th p) (runFuel kayo_walk_ok_step __k) <;> rfl

theorem walk_ok_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_walk_ok_step __k (.call_walk_ok th p) = tagOutcome kayo_walk_okOut.ret_walk_ok (__kayo_fn_walk_ok_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [walk_ok_raw_succ, walk_ok_succ]

theorem walk_ok_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_walk_okOut)
    (__h : runFuel kayo_walk_ok_step __k (.call_walk_ok th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_walk_ok __v ∧ __kayo_fn_walk_ok_fuel __k th p = .ok __v := by
  rw [walk_ok_dispatch] at __h
  cases __r : __kayo_fn_walk_ok_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem walk_ok_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_walk_ok (ε := ε) th p) (runFuel kayo_walk_ok_step __k) =
      match __kayo_fn_walk_ok_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_walk_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, walk_ok_dispatch]
  cases __kayo_fn_walk_ok_fuel __k th p <;> rfl

theorem walk_ok_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_walk_ok (ε := Empty) th p) (runFuel kayo_walk_ok_step __k) = __kayo_fn_walk_ok_fuel __k th p := by
  unfold KayoProg.run
  rw [walk_ok_request_eval]
  cases __kayo_fn_walk_ok_fuel __k th p <;> rfl


end KayoSpec
