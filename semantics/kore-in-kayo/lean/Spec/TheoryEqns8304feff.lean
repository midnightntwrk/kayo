module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem sort_mentions_zero (params : (List String)) (s : KoreSort) :
    __kayo_fn_sort_mentions_fuel 0 params s = .timeout := rfl

theorem sort_mentions_raw_succ (__k : Nat) (params : (List String)) (s : KoreSort) :
    runFuel kayo_sort_mentions_step (__k + 1) (.call_sort_mentions params s) =
      tagOutcome kayo_sort_mentionsOut.ret_sort_mentions (KayoProg.run (__kayo_body_sort_mentions params s) (runFuel kayo_sort_mentions_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sort_mentions params s) (runFuel kayo_sort_mentions_step __k) kayo_sort_mentionsOut.ret_sort_mentions

theorem sort_mentions_succ (__k : Nat) (params : (List String)) (s : KoreSort) :
    __kayo_fn_sort_mentions_fuel (__k + 1) params s = KayoProg.run (__kayo_body_sort_mentions params s) (runFuel kayo_sort_mentions_step __k) := by
  unfold __kayo_fn_sort_mentions_fuel
  rw [sort_mentions_raw_succ]
  cases KayoProg.run (__kayo_body_sort_mentions params s) (runFuel kayo_sort_mentions_step __k) <;> rfl

theorem sort_mentions_dispatch (__k : Nat) (params : (List String)) (s : KoreSort) :
    runFuel kayo_sort_mentions_step __k (.call_sort_mentions params s) = tagOutcome kayo_sort_mentionsOut.ret_sort_mentions (__kayo_fn_sort_mentions_fuel __k params s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sort_mentions_raw_succ, sort_mentions_succ]

theorem sort_mentions_return_tag (__k : Nat) (params : (List String)) (s : KoreSort) (__out : kayo_sort_mentionsOut)
    (__h : runFuel kayo_sort_mentions_step __k (.call_sort_mentions params s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_sort_mentions __v ∧ __kayo_fn_sort_mentions_fuel __k params s = .ok __v := by
  rw [sort_mentions_dispatch] at __h
  cases __r : __kayo_fn_sort_mentions_fuel __k params s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sort_mentions_request_eval {ε : Type} (__k : Nat) (params : (List String)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_sort_mentions (ε := ε) params s) (runFuel kayo_sort_mentions_step __k) =
      match __kayo_fn_sort_mentions_fuel __k params s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sort_mentions KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sort_mentions_dispatch]
  cases __kayo_fn_sort_mentions_fuel __k params s <;> rfl

theorem sort_mentions_request_run (__k : Nat) (params : (List String)) (s : KoreSort) :
    KayoProg.run (__kayo_req_sort_mentions (ε := Empty) params s) (runFuel kayo_sort_mentions_step __k) = __kayo_fn_sort_mentions_fuel __k params s := by
  unfold KayoProg.run
  rw [sort_mentions_request_eval]
  cases __kayo_fn_sort_mentions_fuel __k params s <;> rfl


theorem void_pattern_zero (p : KorePattern) :
    __kayo_fn_void_pattern_fuel 0 p = .timeout := rfl

theorem void_pattern_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_void_pattern_step (__k + 1) (.call_void_pattern p) =
      tagOutcome kayo_void_patternOut.ret_void_pattern (KayoProg.run (__kayo_body_void_pattern p) (runFuel kayo_void_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_void_pattern p) (runFuel kayo_void_pattern_step __k) kayo_void_patternOut.ret_void_pattern

theorem void_pattern_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_void_pattern_fuel (__k + 1) p = KayoProg.run (__kayo_body_void_pattern p) (runFuel kayo_void_pattern_step __k) := by
  unfold __kayo_fn_void_pattern_fuel
  rw [void_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_void_pattern p) (runFuel kayo_void_pattern_step __k) <;> rfl

theorem void_pattern_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_void_pattern_step __k (.call_void_pattern p) = tagOutcome kayo_void_patternOut.ret_void_pattern (__kayo_fn_void_pattern_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [void_pattern_raw_succ, void_pattern_succ]

theorem void_pattern_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_void_patternOut)
    (__h : runFuel kayo_void_pattern_step __k (.call_void_pattern p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_void_pattern __v ∧ __kayo_fn_void_pattern_fuel __k p = .ok __v := by
  rw [void_pattern_dispatch] at __h
  cases __r : __kayo_fn_void_pattern_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem void_pattern_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_void_pattern (ε := ε) p) (runFuel kayo_void_pattern_step __k) =
      match __kayo_fn_void_pattern_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_void_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, void_pattern_dispatch]
  cases __kayo_fn_void_pattern_fuel __k p <;> rfl

theorem void_pattern_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_void_pattern (ε := Empty) p) (runFuel kayo_void_pattern_step __k) = __kayo_fn_void_pattern_fuel __k p := by
  unfold KayoProg.run
  rw [void_pattern_request_eval]
  cases __kayo_fn_void_pattern_fuel __k p <;> rfl


theorem heads_side_zero (f : String) (p : KorePattern) :
    __kayo_fn_heads_side_fuel 0 f p = .timeout := rfl

theorem heads_side_raw_succ (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_heads_side_step (__k + 1) (.call_heads_side f p) =
      tagOutcome kayo_heads_sideOut.ret_heads_side (KayoProg.run (__kayo_body_heads_side f p) (runFuel kayo_heads_side_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_heads_side f p) (runFuel kayo_heads_side_step __k) kayo_heads_sideOut.ret_heads_side

theorem heads_side_succ (__k : Nat) (f : String) (p : KorePattern) :
    __kayo_fn_heads_side_fuel (__k + 1) f p = KayoProg.run (__kayo_body_heads_side f p) (runFuel kayo_heads_side_step __k) := by
  unfold __kayo_fn_heads_side_fuel
  rw [heads_side_raw_succ]
  cases KayoProg.run (__kayo_body_heads_side f p) (runFuel kayo_heads_side_step __k) <;> rfl

theorem heads_side_dispatch (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_heads_side_step __k (.call_heads_side f p) = tagOutcome kayo_heads_sideOut.ret_heads_side (__kayo_fn_heads_side_fuel __k f p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [heads_side_raw_succ, heads_side_succ]

theorem heads_side_return_tag (__k : Nat) (f : String) (p : KorePattern) (__out : kayo_heads_sideOut)
    (__h : runFuel kayo_heads_side_step __k (.call_heads_side f p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_heads_side __v ∧ __kayo_fn_heads_side_fuel __k f p = .ok __v := by
  rw [heads_side_dispatch] at __h
  cases __r : __kayo_fn_heads_side_fuel __k f p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem heads_side_request_eval {ε : Type} (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_heads_side (ε := ε) f p) (runFuel kayo_heads_side_step __k) =
      match __kayo_fn_heads_side_fuel __k f p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_heads_side KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, heads_side_dispatch]
  cases __kayo_fn_heads_side_fuel __k f p <;> rfl

theorem heads_side_request_run (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_heads_side (ε := Empty) f p) (runFuel kayo_heads_side_step __k) = __kayo_fn_heads_side_fuel __k f p := by
  unfold KayoProg.run
  rw [heads_side_request_eval]
  cases __kayo_fn_heads_side_fuel __k f p <;> rfl


theorem is_predicate_zero (p : KorePattern) :
    __kayo_fn_is_predicate_fuel 0 p = .timeout := rfl

theorem is_predicate_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_is_predicate_step (__k + 1) (.call_is_predicate p) =
      tagOutcome kayo_is_predicateOut.ret_is_predicate (KayoProg.run (__kayo_body_is_predicate p) (runFuel kayo_is_predicate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_is_predicate p) (runFuel kayo_is_predicate_step __k) kayo_is_predicateOut.ret_is_predicate

theorem is_predicate_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_is_predicate_fuel (__k + 1) p = KayoProg.run (__kayo_body_is_predicate p) (runFuel kayo_is_predicate_step __k) := by
  unfold __kayo_fn_is_predicate_fuel
  rw [is_predicate_raw_succ]
  cases KayoProg.run (__kayo_body_is_predicate p) (runFuel kayo_is_predicate_step __k) <;> rfl

theorem is_predicate_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_is_predicate_step __k (.call_is_predicate p) = tagOutcome kayo_is_predicateOut.ret_is_predicate (__kayo_fn_is_predicate_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [is_predicate_raw_succ, is_predicate_succ]

theorem is_predicate_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_is_predicateOut)
    (__h : runFuel kayo_is_predicate_step __k (.call_is_predicate p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_is_predicate __v ∧ __kayo_fn_is_predicate_fuel __k p = .ok __v := by
  rw [is_predicate_dispatch] at __h
  cases __r : __kayo_fn_is_predicate_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem is_predicate_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_is_predicate (ε := ε) p) (runFuel kayo_is_predicate_step __k) =
      match __kayo_fn_is_predicate_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_is_predicate KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, is_predicate_dispatch]
  cases __kayo_fn_is_predicate_fuel __k p <;> rfl

theorem is_predicate_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_is_predicate (ε := Empty) p) (runFuel kayo_is_predicate_step __k) = __kayo_fn_is_predicate_fuel __k p := by
  unfold KayoProg.run
  rw [is_predicate_request_eval]
  cases __kayo_fn_is_predicate_fuel __k p <;> rfl


end KayoSpec
