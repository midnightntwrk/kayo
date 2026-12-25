module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem single_valued_zero (valued : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_single_valued_fuel 0 valued p = .timeout := rfl

theorem single_valued_raw_succ (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_single_valued_step (__k + 1) (.call_single_valued valued p) =
      tagOutcome kayo_single_valuedOut.ret_single_valued (KayoProg.run (__kayo_body_single_valued valued p) (runFuel kayo_single_valued_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_single_valued valued p) (runFuel kayo_single_valued_step __k) kayo_single_valuedOut.ret_single_valued

theorem single_valued_succ (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_single_valued_fuel (__k + 1) valued p = KayoProg.run (__kayo_body_single_valued valued p) (runFuel kayo_single_valued_step __k) := by
  unfold __kayo_fn_single_valued_fuel
  rw [single_valued_raw_succ]
  cases KayoProg.run (__kayo_body_single_valued valued p) (runFuel kayo_single_valued_step __k) <;> rfl

theorem single_valued_dispatch (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_single_valued_step __k (.call_single_valued valued p) = tagOutcome kayo_single_valuedOut.ret_single_valued (__kayo_fn_single_valued_fuel __k valued p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [single_valued_raw_succ, single_valued_succ]

theorem single_valued_return_tag (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) (__out : kayo_single_valuedOut)
    (__h : runFuel kayo_single_valued_step __k (.call_single_valued valued p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_single_valued __v ∧ __kayo_fn_single_valued_fuel __k valued p = .ok __v := by
  rw [single_valued_dispatch] at __h
  cases __r : __kayo_fn_single_valued_fuel __k valued p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem single_valued_request_eval {ε : Type} (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_single_valued (ε := ε) valued p) (runFuel kayo_single_valued_step __k) =
      match __kayo_fn_single_valued_fuel __k valued p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_single_valued KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, single_valued_dispatch]
  cases __kayo_fn_single_valued_fuel __k valued p <;> rfl

theorem single_valued_request_run (__k : Nat) (valued : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_single_valued (ε := Empty) valued p) (runFuel kayo_single_valued_step __k) = __kayo_fn_single_valued_fuel __k valued p := by
  unfold KayoProg.run
  rw [single_valued_request_eval]
  cases __kayo_fn_single_valued_fuel __k valued p <;> rfl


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


end KayoSpec
