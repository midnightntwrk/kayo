module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem sort_key_zero (s : KoreSort) :
    __kayo_fn_sort_key_fuel 0 s = .timeout := rfl

theorem sort_key_raw_succ (__k : Nat) (s : KoreSort) :
    runFuel kayo_sort_key_step (__k + 1) (.call_sort_key s) =
      tagOutcome kayo_sort_keyOut.ret_sort_key (KayoProg.run (__kayo_body_sort_key s) (runFuel kayo_sort_key_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sort_key s) (runFuel kayo_sort_key_step __k) kayo_sort_keyOut.ret_sort_key

theorem sort_key_succ (__k : Nat) (s : KoreSort) :
    __kayo_fn_sort_key_fuel (__k + 1) s = KayoProg.run (__kayo_body_sort_key s) (runFuel kayo_sort_key_step __k) := by
  unfold __kayo_fn_sort_key_fuel
  rw [sort_key_raw_succ]
  cases KayoProg.run (__kayo_body_sort_key s) (runFuel kayo_sort_key_step __k) <;> rfl

theorem sort_key_dispatch (__k : Nat) (s : KoreSort) :
    runFuel kayo_sort_key_step __k (.call_sort_key s) = tagOutcome kayo_sort_keyOut.ret_sort_key (__kayo_fn_sort_key_fuel __k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sort_key_raw_succ, sort_key_succ]

theorem sort_key_return_tag (__k : Nat) (s : KoreSort) (__out : kayo_sort_keyOut)
    (__h : runFuel kayo_sort_key_step __k (.call_sort_key s) = .ok __out) :
    ∃ __v : String, __out = .ret_sort_key __v ∧ __kayo_fn_sort_key_fuel __k s = .ok __v := by
  rw [sort_key_dispatch] at __h
  cases __r : __kayo_fn_sort_key_fuel __k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sort_key_request_eval {ε : Type} (__k : Nat) (s : KoreSort) :
    KayoProg.eval (__kayo_req_sort_key (ε := ε) s) (runFuel kayo_sort_key_step __k) =
      match __kayo_fn_sort_key_fuel __k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sort_key KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sort_key_dispatch]
  cases __kayo_fn_sort_key_fuel __k s <;> rfl

theorem sort_key_request_run (__k : Nat) (s : KoreSort) :
    KayoProg.run (__kayo_req_sort_key (ε := Empty) s) (runFuel kayo_sort_key_step __k) = __kayo_fn_sort_key_fuel __k s := by
  unfold KayoProg.run
  rw [sort_key_request_eval]
  cases __kayo_fn_sort_key_fuel __k s <;> rfl


theorem set_only_under_zero (v : KoreSetVar) (negated : Bool) (p : KorePattern) :
    __kayo_fn_set_only_under_fuel 0 v negated p = .timeout := rfl

theorem set_only_under_raw_succ (__k : Nat) (v : KoreSetVar) (negated : Bool) (p : KorePattern) :
    runFuel kayo_set_only_under_step (__k + 1) (.call_set_only_under v negated p) =
      tagOutcome kayo_set_only_underOut.ret_set_only_under (KayoProg.run (__kayo_body_set_only_under v negated p) (runFuel kayo_set_only_under_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_set_only_under v negated p) (runFuel kayo_set_only_under_step __k) kayo_set_only_underOut.ret_set_only_under

theorem set_only_under_succ (__k : Nat) (v : KoreSetVar) (negated : Bool) (p : KorePattern) :
    __kayo_fn_set_only_under_fuel (__k + 1) v negated p = KayoProg.run (__kayo_body_set_only_under v negated p) (runFuel kayo_set_only_under_step __k) := by
  unfold __kayo_fn_set_only_under_fuel
  rw [set_only_under_raw_succ]
  cases KayoProg.run (__kayo_body_set_only_under v negated p) (runFuel kayo_set_only_under_step __k) <;> rfl

theorem set_only_under_dispatch (__k : Nat) (v : KoreSetVar) (negated : Bool) (p : KorePattern) :
    runFuel kayo_set_only_under_step __k (.call_set_only_under v negated p) = tagOutcome kayo_set_only_underOut.ret_set_only_under (__kayo_fn_set_only_under_fuel __k v negated p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [set_only_under_raw_succ, set_only_under_succ]

theorem set_only_under_return_tag (__k : Nat) (v : KoreSetVar) (negated : Bool) (p : KorePattern) (__out : kayo_set_only_underOut)
    (__h : runFuel kayo_set_only_under_step __k (.call_set_only_under v negated p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_set_only_under __v ∧ __kayo_fn_set_only_under_fuel __k v negated p = .ok __v := by
  rw [set_only_under_dispatch] at __h
  cases __r : __kayo_fn_set_only_under_fuel __k v negated p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem set_only_under_request_eval {ε : Type} (__k : Nat) (v : KoreSetVar) (negated : Bool) (p : KorePattern) :
    KayoProg.eval (__kayo_req_set_only_under (ε := ε) v negated p) (runFuel kayo_set_only_under_step __k) =
      match __kayo_fn_set_only_under_fuel __k v negated p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_set_only_under KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, set_only_under_dispatch]
  cases __kayo_fn_set_only_under_fuel __k v negated p <;> rfl

theorem set_only_under_request_run (__k : Nat) (v : KoreSetVar) (negated : Bool) (p : KorePattern) :
    KayoProg.run (__kayo_req_set_only_under (ε := Empty) v negated p) (runFuel kayo_set_only_under_step __k) = __kayo_fn_set_only_under_fuel __k v negated p := by
  unfold KayoProg.run
  rw [set_only_under_request_eval]
  cases __kayo_fn_set_only_under_fuel __k v negated p <;> rfl


theorem named_in_zero (c : String) (d : KorePattern) (p : KorePattern) :
    __kayo_fn_named_in_fuel 0 c d p = .timeout := rfl

theorem named_in_raw_succ (__k : Nat) (c : String) (d : KorePattern) (p : KorePattern) :
    runFuel kayo_named_in_step (__k + 1) (.call_named_in c d p) =
      tagOutcome kayo_named_inOut.ret_named_in (KayoProg.run (__kayo_body_named_in c d p) (runFuel kayo_named_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_named_in c d p) (runFuel kayo_named_in_step __k) kayo_named_inOut.ret_named_in

theorem named_in_succ (__k : Nat) (c : String) (d : KorePattern) (p : KorePattern) :
    __kayo_fn_named_in_fuel (__k + 1) c d p = KayoProg.run (__kayo_body_named_in c d p) (runFuel kayo_named_in_step __k) := by
  unfold __kayo_fn_named_in_fuel
  rw [named_in_raw_succ]
  cases KayoProg.run (__kayo_body_named_in c d p) (runFuel kayo_named_in_step __k) <;> rfl

theorem named_in_dispatch (__k : Nat) (c : String) (d : KorePattern) (p : KorePattern) :
    runFuel kayo_named_in_step __k (.call_named_in c d p) = tagOutcome kayo_named_inOut.ret_named_in (__kayo_fn_named_in_fuel __k c d p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [named_in_raw_succ, named_in_succ]

theorem named_in_return_tag (__k : Nat) (c : String) (d : KorePattern) (p : KorePattern) (__out : kayo_named_inOut)
    (__h : runFuel kayo_named_in_step __k (.call_named_in c d p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_named_in __v ∧ __kayo_fn_named_in_fuel __k c d p = .ok __v := by
  rw [named_in_dispatch] at __h
  cases __r : __kayo_fn_named_in_fuel __k c d p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem named_in_request_eval {ε : Type} (__k : Nat) (c : String) (d : KorePattern) (p : KorePattern) :
    KayoProg.eval (__kayo_req_named_in (ε := ε) c d p) (runFuel kayo_named_in_step __k) =
      match __kayo_fn_named_in_fuel __k c d p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_named_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, named_in_dispatch]
  cases __kayo_fn_named_in_fuel __k c d p <;> rfl

theorem named_in_request_run (__k : Nat) (c : String) (d : KorePattern) (p : KorePattern) :
    KayoProg.run (__kayo_req_named_in (ε := Empty) c d p) (runFuel kayo_named_in_step __k) = __kayo_fn_named_in_fuel __k c d p := by
  unfold KayoProg.run
  rw [named_in_request_eval]
  cases __kayo_fn_named_in_fuel __k c d p <;> rfl


theorem pat_nodes_zero (p : KorePattern) :
    __kayo_fn_pat_nodes_fuel 0 p = .timeout := rfl

theorem pat_nodes_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_pat_nodes_step (__k + 1) (.call_pat_nodes p) =
      tagOutcome kayo_pat_nodesOut.ret_pat_nodes (KayoProg.run (__kayo_body_pat_nodes p) (runFuel kayo_pat_nodes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_nodes p) (runFuel kayo_pat_nodes_step __k) kayo_pat_nodesOut.ret_pat_nodes

theorem pat_nodes_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_pat_nodes_fuel (__k + 1) p = KayoProg.run (__kayo_body_pat_nodes p) (runFuel kayo_pat_nodes_step __k) := by
  unfold __kayo_fn_pat_nodes_fuel
  rw [pat_nodes_raw_succ]
  cases KayoProg.run (__kayo_body_pat_nodes p) (runFuel kayo_pat_nodes_step __k) <;> rfl

theorem pat_nodes_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_pat_nodes_step __k (.call_pat_nodes p) = tagOutcome kayo_pat_nodesOut.ret_pat_nodes (__kayo_fn_pat_nodes_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_nodes_raw_succ, pat_nodes_succ]

theorem pat_nodes_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_pat_nodesOut)
    (__h : runFuel kayo_pat_nodes_step __k (.call_pat_nodes p) = .ok __out) :
    ∃ __v : Int, __out = .ret_pat_nodes __v ∧ __kayo_fn_pat_nodes_fuel __k p = .ok __v := by
  rw [pat_nodes_dispatch] at __h
  cases __r : __kayo_fn_pat_nodes_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_nodes_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_pat_nodes (ε := ε) p) (runFuel kayo_pat_nodes_step __k) =
      match __kayo_fn_pat_nodes_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_nodes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_nodes_dispatch]
  cases __kayo_fn_pat_nodes_fuel __k p <;> rfl

theorem pat_nodes_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_pat_nodes (ε := Empty) p) (runFuel kayo_pat_nodes_step __k) = __kayo_fn_pat_nodes_fuel __k p := by
  unfold KayoProg.run
  rw [pat_nodes_request_eval]
  cases __kayo_fn_pat_nodes_fuel __k p <;> rfl


theorem applies_zero (f : String) (ss : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_applies_fuel 0 f ss p = .timeout := rfl

theorem applies_raw_succ (__k : Nat) (f : String) (ss : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_applies_step (__k + 1) (.call_applies f ss p) =
      tagOutcome kayo_appliesOut.ret_applies (KayoProg.run (__kayo_body_applies f ss p) (runFuel kayo_applies_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_applies f ss p) (runFuel kayo_applies_step __k) kayo_appliesOut.ret_applies

theorem applies_succ (__k : Nat) (f : String) (ss : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_applies_fuel (__k + 1) f ss p = KayoProg.run (__kayo_body_applies f ss p) (runFuel kayo_applies_step __k) := by
  unfold __kayo_fn_applies_fuel
  rw [applies_raw_succ]
  cases KayoProg.run (__kayo_body_applies f ss p) (runFuel kayo_applies_step __k) <;> rfl

theorem applies_dispatch (__k : Nat) (f : String) (ss : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_applies_step __k (.call_applies f ss p) = tagOutcome kayo_appliesOut.ret_applies (__kayo_fn_applies_fuel __k f ss p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [applies_raw_succ, applies_succ]

theorem applies_return_tag (__k : Nat) (f : String) (ss : (List KoreSort)) (p : KorePattern) (__out : kayo_appliesOut)
    (__h : runFuel kayo_applies_step __k (.call_applies f ss p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_applies __v ∧ __kayo_fn_applies_fuel __k f ss p = .ok __v := by
  rw [applies_dispatch] at __h
  cases __r : __kayo_fn_applies_fuel __k f ss p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem applies_request_eval {ε : Type} (__k : Nat) (f : String) (ss : (List KoreSort)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_applies (ε := ε) f ss p) (runFuel kayo_applies_step __k) =
      match __kayo_fn_applies_fuel __k f ss p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_applies KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, applies_dispatch]
  cases __kayo_fn_applies_fuel __k f ss p <;> rfl

theorem applies_request_run (__k : Nat) (f : String) (ss : (List KoreSort)) (p : KorePattern) :
    KayoProg.run (__kayo_req_applies (ε := Empty) f ss p) (runFuel kayo_applies_step __k) = __kayo_fn_applies_fuel __k f ss p := by
  unfold KayoProg.run
  rw [applies_request_eval]
  cases __kayo_fn_applies_fuel __k f ss p <;> rfl


end KayoSpec
