module
public import Spec.Validate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem chains_zero (p : KorePattern) :
    __kayo_fn_chains_fuel 0 p = .timeout := rfl

theorem chains_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_chains_step (__k + 1) (.call_chains p) =
      tagOutcome kayo_chainsOut.ret_chains (KayoProg.run (__kayo_body_chains p) (runFuel kayo_chains_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_chains p) (runFuel kayo_chains_step __k) kayo_chainsOut.ret_chains

theorem chains_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_chains_fuel (__k + 1) p = KayoProg.run (__kayo_body_chains p) (runFuel kayo_chains_step __k) := by
  unfold __kayo_fn_chains_fuel
  rw [chains_raw_succ]
  cases KayoProg.run (__kayo_body_chains p) (runFuel kayo_chains_step __k) <;> rfl

theorem chains_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_chains_step __k (.call_chains p) = tagOutcome kayo_chainsOut.ret_chains (__kayo_fn_chains_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [chains_raw_succ, chains_succ]

theorem chains_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_chainsOut)
    (__h : runFuel kayo_chains_step __k (.call_chains p) = .ok __out) :
    ∃ __v : (List KoreApp), __out = .ret_chains __v ∧ __kayo_fn_chains_fuel __k p = .ok __v := by
  rw [chains_dispatch] at __h
  cases __r : __kayo_fn_chains_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem chains_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_chains (ε := ε) p) (runFuel kayo_chains_step __k) =
      match __kayo_fn_chains_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_chains KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, chains_dispatch]
  cases __kayo_fn_chains_fuel __k p <;> rfl

theorem chains_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_chains (ε := Empty) p) (runFuel kayo_chains_step __k) = __kayo_fn_chains_fuel __k p := by
  unfold KayoProg.run
  rw [chains_request_eval]
  cases __kayo_fn_chains_fuel __k p <;> rfl


theorem fold_right_pair_zero (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) :
    __kayo_fn_fold_right_pair_fuel 0 a b s xs = .timeout := rfl

theorem fold_right_pair_raw_succ (__k : Nat) (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) :
    runFuel kayo_fold_right_pair_step (__k + 1) (.call_fold_right_pair a b s xs) =
      tagOutcome kayo_fold_right_pairOut.ret_fold_right_pair (KayoProg.run (__kayo_body_fold_right_pair a b s xs) (runFuel kayo_fold_right_pair_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fold_right_pair a b s xs) (runFuel kayo_fold_right_pair_step __k) kayo_fold_right_pairOut.ret_fold_right_pair

theorem fold_right_pair_succ (__k : Nat) (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) :
    __kayo_fn_fold_right_pair_fuel (__k + 1) a b s xs = KayoProg.run (__kayo_body_fold_right_pair a b s xs) (runFuel kayo_fold_right_pair_step __k) := by
  unfold __kayo_fn_fold_right_pair_fuel
  rw [fold_right_pair_raw_succ]
  cases KayoProg.run (__kayo_body_fold_right_pair a b s xs) (runFuel kayo_fold_right_pair_step __k) <;> rfl

theorem fold_right_pair_dispatch (__k : Nat) (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) :
    runFuel kayo_fold_right_pair_step __k (.call_fold_right_pair a b s xs) = tagOutcome kayo_fold_right_pairOut.ret_fold_right_pair (__kayo_fn_fold_right_pair_fuel __k a b s xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fold_right_pair_raw_succ, fold_right_pair_succ]

theorem fold_right_pair_return_tag (__k : Nat) (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) (__out : kayo_fold_right_pairOut)
    (__h : runFuel kayo_fold_right_pair_step __k (.call_fold_right_pair a b s xs) = .ok __out) :
    ∃ __v : PSort, __out = .ret_fold_right_pair __v ∧ __kayo_fn_fold_right_pair_fuel __k a b s xs = .ok __v := by
  rw [fold_right_pair_dispatch] at __h
  cases __r : __kayo_fn_fold_right_pair_fuel __k a b s xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fold_right_pair_request_eval {ε : Type} (__k : Nat) (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) :
    KayoProg.eval (__kayo_req_fold_right_pair (ε := ε) a b s xs) (runFuel kayo_fold_right_pair_step __k) =
      match __kayo_fn_fold_right_pair_fuel __k a b s xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fold_right_pair KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fold_right_pair_dispatch]
  cases __kayo_fn_fold_right_pair_fuel __k a b s xs <;> rfl

theorem fold_right_pair_request_run (__k : Nat) (a : KoreSort) (b : KoreSort) (s : KoreSort) (xs : (List PSort)) :
    KayoProg.run (__kayo_req_fold_right_pair (ε := Empty) a b s xs) (runFuel kayo_fold_right_pair_step __k) = __kayo_fn_fold_right_pair_fuel __k a b s xs := by
  unfold KayoProg.run
  rw [fold_right_pair_request_eval]
  cases __kayo_fn_fold_right_pair_fuel __k a b s xs <;> rfl


theorem binding_ok_zero (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) :
    __kayo_fn_binding_ok_fuel 0 params env p = .timeout := rfl

theorem binding_ok_raw_succ (__k : Nat) (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) :
    runFuel kayo_binding_ok_step (__k + 1) (.call_binding_ok params env p) =
      tagOutcome kayo_binding_okOut.ret_binding_ok (KayoProg.run (__kayo_body_binding_ok params env p) (runFuel kayo_binding_ok_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_binding_ok params env p) (runFuel kayo_binding_ok_step __k) kayo_binding_okOut.ret_binding_ok

theorem binding_ok_succ (__k : Nat) (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) :
    __kayo_fn_binding_ok_fuel (__k + 1) params env p = KayoProg.run (__kayo_body_binding_ok params env p) (runFuel kayo_binding_ok_step __k) := by
  unfold __kayo_fn_binding_ok_fuel
  rw [binding_ok_raw_succ]
  cases KayoProg.run (__kayo_body_binding_ok params env p) (runFuel kayo_binding_ok_step __k) <;> rfl

theorem binding_ok_dispatch (__k : Nat) (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) :
    runFuel kayo_binding_ok_step __k (.call_binding_ok params env p) = tagOutcome kayo_binding_okOut.ret_binding_ok (__kayo_fn_binding_ok_fuel __k params env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [binding_ok_raw_succ, binding_ok_succ]

theorem binding_ok_return_tag (__k : Nat) (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) (__out : kayo_binding_okOut)
    (__h : runFuel kayo_binding_ok_step __k (.call_binding_ok params env p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_binding_ok __v ∧ __kayo_fn_binding_ok_fuel __k params env p = .ok __v := by
  rw [binding_ok_dispatch] at __h
  cases __r : __kayo_fn_binding_ok_fuel __k params env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem binding_ok_request_eval {ε : Type} (__k : Nat) (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) :
    KayoProg.eval (__kayo_req_binding_ok (ε := ε) params env p) (runFuel kayo_binding_ok_step __k) =
      match __kayo_fn_binding_ok_fuel __k params env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_binding_ok KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, binding_ok_dispatch]
  cases __kayo_fn_binding_ok_fuel __k params env p <;> rfl

theorem binding_ok_request_run (__k : Nat) (params : (List String)) (env : (List (String × KoreSort))) (p : KorePattern) :
    KayoProg.run (__kayo_req_binding_ok (ε := Empty) params env p) (runFuel kayo_binding_ok_step __k) = __kayo_fn_binding_ok_fuel __k params env p := by
  unfold KayoProg.run
  rw [binding_ok_request_eval]
  cases __kayo_fn_binding_ok_fuel __k params env p <;> rfl


end KayoSpec
