module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_prune_zero (ds : (List RfGd)) (n : Int) (xs : (List KoreSort)) :
    __kayo_fn_rf_prune_fuel 0 ds n xs = .timeout := rfl

theorem rf_prune_raw_succ (__k : Nat) (ds : (List RfGd)) (n : Int) (xs : (List KoreSort)) :
    runFuel kayo_rf_prune_step (__k + 1) (.call_rf_prune ds n xs) =
      tagOutcome kayo_rf_pruneOut.ret_rf_prune (KayoProg.run (__kayo_body_rf_prune ds n xs) (runFuel kayo_rf_prune_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_prune ds n xs) (runFuel kayo_rf_prune_step __k) kayo_rf_pruneOut.ret_rf_prune

theorem rf_prune_succ (__k : Nat) (ds : (List RfGd)) (n : Int) (xs : (List KoreSort)) :
    __kayo_fn_rf_prune_fuel (__k + 1) ds n xs = KayoProg.run (__kayo_body_rf_prune ds n xs) (runFuel kayo_rf_prune_step __k) := by
  unfold __kayo_fn_rf_prune_fuel
  rw [rf_prune_raw_succ]
  cases KayoProg.run (__kayo_body_rf_prune ds n xs) (runFuel kayo_rf_prune_step __k) <;> rfl

theorem rf_prune_dispatch (__k : Nat) (ds : (List RfGd)) (n : Int) (xs : (List KoreSort)) :
    runFuel kayo_rf_prune_step __k (.call_rf_prune ds n xs) = tagOutcome kayo_rf_pruneOut.ret_rf_prune (__kayo_fn_rf_prune_fuel __k ds n xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_prune_raw_succ, rf_prune_succ]

theorem rf_prune_return_tag (__k : Nat) (ds : (List RfGd)) (n : Int) (xs : (List KoreSort)) (__out : kayo_rf_pruneOut)
    (__h : runFuel kayo_rf_prune_step __k (.call_rf_prune ds n xs) = .ok __out) :
    ∃ __v : (List KoreSort), __out = .ret_rf_prune __v ∧ __kayo_fn_rf_prune_fuel __k ds n xs = .ok __v := by
  rw [rf_prune_dispatch] at __h
  cases __r : __kayo_fn_rf_prune_fuel __k ds n xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_prune_request_eval {ε : Type} (__k : Nat) (ds : (List RfGd)) (n : Int) (xs : (List KoreSort)) :
    KayoProg.eval (__kayo_req_rf_prune (ε := ε) ds n xs) (runFuel kayo_rf_prune_step __k) =
      match __kayo_fn_rf_prune_fuel __k ds n xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_prune KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_prune_dispatch]
  cases __kayo_fn_rf_prune_fuel __k ds n xs <;> rfl

theorem rf_prune_request_run (__k : Nat) (ds : (List RfGd)) (n : Int) (xs : (List KoreSort)) :
    KayoProg.run (__kayo_req_rf_prune (ε := Empty) ds n xs) (runFuel kayo_rf_prune_step __k) = __kayo_fn_rf_prune_fuel __k ds n xs := by
  unfold KayoProg.run
  rw [rf_prune_request_eval]
  cases __kayo_fn_rf_prune_fuel __k ds n xs <;> rfl


theorem rf_mentions_head_zero (name : String) (p : KorePattern) :
    __kayo_fn_rf_mentions_head_fuel 0 name p = .timeout := rfl

theorem rf_mentions_head_raw_succ (__k : Nat) (name : String) (p : KorePattern) :
    runFuel kayo_rf_mentions_head_step (__k + 1) (.call_rf_mentions_head name p) =
      tagOutcome kayo_rf_mentions_headOut.ret_rf_mentions_head (KayoProg.run (__kayo_body_rf_mentions_head name p) (runFuel kayo_rf_mentions_head_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_mentions_head name p) (runFuel kayo_rf_mentions_head_step __k) kayo_rf_mentions_headOut.ret_rf_mentions_head

theorem rf_mentions_head_succ (__k : Nat) (name : String) (p : KorePattern) :
    __kayo_fn_rf_mentions_head_fuel (__k + 1) name p = KayoProg.run (__kayo_body_rf_mentions_head name p) (runFuel kayo_rf_mentions_head_step __k) := by
  unfold __kayo_fn_rf_mentions_head_fuel
  rw [rf_mentions_head_raw_succ]
  cases KayoProg.run (__kayo_body_rf_mentions_head name p) (runFuel kayo_rf_mentions_head_step __k) <;> rfl

theorem rf_mentions_head_dispatch (__k : Nat) (name : String) (p : KorePattern) :
    runFuel kayo_rf_mentions_head_step __k (.call_rf_mentions_head name p) = tagOutcome kayo_rf_mentions_headOut.ret_rf_mentions_head (__kayo_fn_rf_mentions_head_fuel __k name p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_mentions_head_raw_succ, rf_mentions_head_succ]

theorem rf_mentions_head_return_tag (__k : Nat) (name : String) (p : KorePattern) (__out : kayo_rf_mentions_headOut)
    (__h : runFuel kayo_rf_mentions_head_step __k (.call_rf_mentions_head name p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_mentions_head __v ∧ __kayo_fn_rf_mentions_head_fuel __k name p = .ok __v := by
  rw [rf_mentions_head_dispatch] at __h
  cases __r : __kayo_fn_rf_mentions_head_fuel __k name p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_mentions_head_request_eval {ε : Type} (__k : Nat) (name : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_mentions_head (ε := ε) name p) (runFuel kayo_rf_mentions_head_step __k) =
      match __kayo_fn_rf_mentions_head_fuel __k name p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_mentions_head KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_mentions_head_dispatch]
  cases __kayo_fn_rf_mentions_head_fuel __k name p <;> rfl

theorem rf_mentions_head_request_run (__k : Nat) (name : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_mentions_head (ε := Empty) name p) (runFuel kayo_rf_mentions_head_step __k) = __kayo_fn_rf_mentions_head_fuel __k name p := by
  unfold KayoProg.run
  rw [rf_mentions_head_request_eval]
  cases __kayo_fn_rf_mentions_head_fuel __k name p <;> rfl


end KayoSpec
