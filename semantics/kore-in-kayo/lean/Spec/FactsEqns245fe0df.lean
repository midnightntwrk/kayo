module
public import Spec.Facts

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fc_built_zero (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_fc_built_fuel 0 p acc = .timeout := rfl

theorem fc_built_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_fc_built_step (__k + 1) (.call_fc_built p acc) =
      tagOutcome kayo_fc_builtOut.ret_fc_built (KayoProg.run (__kayo_body_fc_built p acc) (runFuel kayo_fc_built_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_built p acc) (runFuel kayo_fc_built_step __k) kayo_fc_builtOut.ret_fc_built

theorem fc_built_succ (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_fc_built_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_fc_built p acc) (runFuel kayo_fc_built_step __k) := by
  unfold __kayo_fn_fc_built_fuel
  rw [fc_built_raw_succ]
  cases KayoProg.run (__kayo_body_fc_built p acc) (runFuel kayo_fc_built_step __k) <;> rfl

theorem fc_built_dispatch (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_fc_built_step __k (.call_fc_built p acc) = tagOutcome kayo_fc_builtOut.ret_fc_built (__kayo_fn_fc_built_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_built_raw_succ, fc_built_succ]

theorem fc_built_return_tag (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_fc_builtOut)
    (__h : runFuel kayo_fc_built_step __k (.call_fc_built p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_fc_built __v ∧ __kayo_fn_fc_built_fuel __k p acc = .ok __v := by
  rw [fc_built_dispatch] at __h
  cases __r : __kayo_fn_fc_built_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_built_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_fc_built (ε := ε) p acc) (runFuel kayo_fc_built_step __k) =
      match __kayo_fn_fc_built_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_built KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_built_dispatch]
  cases __kayo_fn_fc_built_fuel __k p acc <;> rfl

theorem fc_built_request_run (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_fc_built (ε := Empty) p acc) (runFuel kayo_fc_built_step __k) = __kayo_fn_fc_built_fuel __k p acc := by
  unfold KayoProg.run
  rw [fc_built_request_eval]
  cases __kayo_fn_fc_built_fuel __k p acc <;> rfl


theorem fc_somewhere_zero (q : KorePattern) :
    __kayo_fn_fc_somewhere_fuel 0 q = .timeout := rfl

theorem fc_somewhere_raw_succ (__k : Nat) (q : KorePattern) :
    runFuel kayo_fc_somewhere_step (__k + 1) (.call_fc_somewhere q) =
      tagOutcome kayo_fc_somewhereOut.ret_fc_somewhere (KayoProg.run (__kayo_body_fc_somewhere q) (runFuel kayo_fc_somewhere_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_somewhere q) (runFuel kayo_fc_somewhere_step __k) kayo_fc_somewhereOut.ret_fc_somewhere

theorem fc_somewhere_succ (__k : Nat) (q : KorePattern) :
    __kayo_fn_fc_somewhere_fuel (__k + 1) q = KayoProg.run (__kayo_body_fc_somewhere q) (runFuel kayo_fc_somewhere_step __k) := by
  unfold __kayo_fn_fc_somewhere_fuel
  rw [fc_somewhere_raw_succ]
  cases KayoProg.run (__kayo_body_fc_somewhere q) (runFuel kayo_fc_somewhere_step __k) <;> rfl

theorem fc_somewhere_dispatch (__k : Nat) (q : KorePattern) :
    runFuel kayo_fc_somewhere_step __k (.call_fc_somewhere q) = tagOutcome kayo_fc_somewhereOut.ret_fc_somewhere (__kayo_fn_fc_somewhere_fuel __k q) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_somewhere_raw_succ, fc_somewhere_succ]

theorem fc_somewhere_return_tag (__k : Nat) (q : KorePattern) (__out : kayo_fc_somewhereOut)
    (__h : runFuel kayo_fc_somewhere_step __k (.call_fc_somewhere q) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_fc_somewhere __v ∧ __kayo_fn_fc_somewhere_fuel __k q = .ok __v := by
  rw [fc_somewhere_dispatch] at __h
  cases __r : __kayo_fn_fc_somewhere_fuel __k q <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_somewhere_request_eval {ε : Type} (__k : Nat) (q : KorePattern) :
    KayoProg.eval (__kayo_req_fc_somewhere (ε := ε) q) (runFuel kayo_fc_somewhere_step __k) =
      match __kayo_fn_fc_somewhere_fuel __k q with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_somewhere KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_somewhere_dispatch]
  cases __kayo_fn_fc_somewhere_fuel __k q <;> rfl

theorem fc_somewhere_request_run (__k : Nat) (q : KorePattern) :
    KayoProg.run (__kayo_req_fc_somewhere (ε := Empty) q) (runFuel kayo_fc_somewhere_step __k) = __kayo_fn_fc_somewhere_fuel __k q := by
  unfold KayoProg.run
  rw [fc_somewhere_request_eval]
  cases __kayo_fn_fc_somewhere_fuel __k q <;> rfl


theorem fc_ground_zero (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_fc_ground_fuel 0 p acc = .timeout := rfl

theorem fc_ground_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_fc_ground_step (__k + 1) (.call_fc_ground p acc) =
      tagOutcome kayo_fc_groundOut.ret_fc_ground (KayoProg.run (__kayo_body_fc_ground p acc) (runFuel kayo_fc_ground_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_ground p acc) (runFuel kayo_fc_ground_step __k) kayo_fc_groundOut.ret_fc_ground

theorem fc_ground_succ (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_fc_ground_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_fc_ground p acc) (runFuel kayo_fc_ground_step __k) := by
  unfold __kayo_fn_fc_ground_fuel
  rw [fc_ground_raw_succ]
  cases KayoProg.run (__kayo_body_fc_ground p acc) (runFuel kayo_fc_ground_step __k) <;> rfl

theorem fc_ground_dispatch (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_fc_ground_step __k (.call_fc_ground p acc) = tagOutcome kayo_fc_groundOut.ret_fc_ground (__kayo_fn_fc_ground_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_ground_raw_succ, fc_ground_succ]

theorem fc_ground_return_tag (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_fc_groundOut)
    (__h : runFuel kayo_fc_ground_step __k (.call_fc_ground p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_fc_ground __v ∧ __kayo_fn_fc_ground_fuel __k p acc = .ok __v := by
  rw [fc_ground_dispatch] at __h
  cases __r : __kayo_fn_fc_ground_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_ground_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_fc_ground (ε := ε) p acc) (runFuel kayo_fc_ground_step __k) =
      match __kayo_fn_fc_ground_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_ground KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_ground_dispatch]
  cases __kayo_fn_fc_ground_fuel __k p acc <;> rfl

theorem fc_ground_request_run (__k : Nat) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_fc_ground (ε := Empty) p acc) (runFuel kayo_fc_ground_step __k) = __kayo_fn_fc_ground_fuel __k p acc := by
  unfold KayoProg.run
  rw [fc_ground_request_eval]
  cases __kayo_fn_fc_ground_fuel __k p acc <;> rfl


theorem fc_vars_zero (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    __kayo_fn_fc_vars_fuel 0 p bound acc = .timeout := rfl

theorem fc_vars_raw_succ (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    runFuel kayo_fc_vars_step (__k + 1) (.call_fc_vars p bound acc) =
      tagOutcome kayo_fc_varsOut.ret_fc_vars (KayoProg.run (__kayo_body_fc_vars p bound acc) (runFuel kayo_fc_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_vars p bound acc) (runFuel kayo_fc_vars_step __k) kayo_fc_varsOut.ret_fc_vars

theorem fc_vars_succ (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    __kayo_fn_fc_vars_fuel (__k + 1) p bound acc = KayoProg.run (__kayo_body_fc_vars p bound acc) (runFuel kayo_fc_vars_step __k) := by
  unfold __kayo_fn_fc_vars_fuel
  rw [fc_vars_raw_succ]
  cases KayoProg.run (__kayo_body_fc_vars p bound acc) (runFuel kayo_fc_vars_step __k) <;> rfl

theorem fc_vars_dispatch (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    runFuel kayo_fc_vars_step __k (.call_fc_vars p bound acc) = tagOutcome kayo_fc_varsOut.ret_fc_vars (__kayo_fn_fc_vars_fuel __k p bound acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_vars_raw_succ, fc_vars_succ]

theorem fc_vars_return_tag (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) (__out : kayo_fc_varsOut)
    (__h : runFuel kayo_fc_vars_step __k (.call_fc_vars p bound acc) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_fc_vars __v ∧ __kayo_fn_fc_vars_fuel __k p bound acc = .ok __v := by
  rw [fc_vars_dispatch] at __h
  cases __r : __kayo_fn_fc_vars_fuel __k p bound acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    KayoProg.eval (__kayo_req_fc_vars (ε := ε) p bound acc) (runFuel kayo_fc_vars_step __k) =
      match __kayo_fn_fc_vars_fuel __k p bound acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_vars_dispatch]
  cases __kayo_fn_fc_vars_fuel __k p bound acc <;> rfl

theorem fc_vars_request_run (__k : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) :
    KayoProg.run (__kayo_req_fc_vars (ε := Empty) p bound acc) (runFuel kayo_fc_vars_step __k) = __kayo_fn_fc_vars_fuel __k p bound acc := by
  unfold KayoProg.run
  rw [fc_vars_request_eval]
  cases __kayo_fn_fc_vars_fuel __k p bound acc <;> rfl


theorem fc_push_zero (f : Fm) (neg : Bool) :
    __kayo_fn_fc_push_fuel 0 f neg = .timeout := rfl

theorem fc_push_raw_succ (__k : Nat) (f : Fm) (neg : Bool) :
    runFuel kayo_fc_push_step (__k + 1) (.call_fc_push f neg) =
      tagOutcome kayo_fc_pushOut.ret_fc_push (KayoProg.run (__kayo_body_fc_push f neg) (runFuel kayo_fc_push_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_push f neg) (runFuel kayo_fc_push_step __k) kayo_fc_pushOut.ret_fc_push

theorem fc_push_succ (__k : Nat) (f : Fm) (neg : Bool) :
    __kayo_fn_fc_push_fuel (__k + 1) f neg = KayoProg.run (__kayo_body_fc_push f neg) (runFuel kayo_fc_push_step __k) := by
  unfold __kayo_fn_fc_push_fuel
  rw [fc_push_raw_succ]
  cases KayoProg.run (__kayo_body_fc_push f neg) (runFuel kayo_fc_push_step __k) <;> rfl

theorem fc_push_dispatch (__k : Nat) (f : Fm) (neg : Bool) :
    runFuel kayo_fc_push_step __k (.call_fc_push f neg) = tagOutcome kayo_fc_pushOut.ret_fc_push (__kayo_fn_fc_push_fuel __k f neg) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_push_raw_succ, fc_push_succ]

theorem fc_push_return_tag (__k : Nat) (f : Fm) (neg : Bool) (__out : kayo_fc_pushOut)
    (__h : runFuel kayo_fc_push_step __k (.call_fc_push f neg) = .ok __out) :
    ∃ __v : Fm, __out = .ret_fc_push __v ∧ __kayo_fn_fc_push_fuel __k f neg = .ok __v := by
  rw [fc_push_dispatch] at __h
  cases __r : __kayo_fn_fc_push_fuel __k f neg <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_push_request_eval {ε : Type} (__k : Nat) (f : Fm) (neg : Bool) :
    KayoProg.eval (__kayo_req_fc_push (ε := ε) f neg) (runFuel kayo_fc_push_step __k) =
      match __kayo_fn_fc_push_fuel __k f neg with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_push KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_push_dispatch]
  cases __kayo_fn_fc_push_fuel __k f neg <;> rfl

theorem fc_push_request_run (__k : Nat) (f : Fm) (neg : Bool) :
    KayoProg.run (__kayo_req_fc_push (ε := Empty) f neg) (runFuel kayo_fc_push_step __k) = __kayo_fn_fc_push_fuel __k f neg := by
  unfold KayoProg.run
  rw [fc_push_request_eval]
  cases __kayo_fn_fc_push_fuel __k f neg <;> rfl


end KayoSpec
