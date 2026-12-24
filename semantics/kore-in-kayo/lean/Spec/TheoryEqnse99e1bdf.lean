module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem law_leaves_zero (u : String) (k : String) (p : KorePattern) :
    __kayo_fn_law_leaves_fuel 0 u k p = .timeout := rfl

theorem law_leaves_raw_succ (__k : Nat) (u : String) (k : String) (p : KorePattern) :
    runFuel kayo_law_leaves_step (__k + 1) (.call_law_leaves u k p) =
      tagOutcome kayo_law_leavesOut.ret_law_leaves (KayoProg.run (__kayo_body_law_leaves u k p) (runFuel kayo_law_leaves_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_law_leaves u k p) (runFuel kayo_law_leaves_step __k) kayo_law_leavesOut.ret_law_leaves

theorem law_leaves_succ (__k : Nat) (u : String) (k : String) (p : KorePattern) :
    __kayo_fn_law_leaves_fuel (__k + 1) u k p = KayoProg.run (__kayo_body_law_leaves u k p) (runFuel kayo_law_leaves_step __k) := by
  unfold __kayo_fn_law_leaves_fuel
  rw [law_leaves_raw_succ]
  cases KayoProg.run (__kayo_body_law_leaves u k p) (runFuel kayo_law_leaves_step __k) <;> rfl

theorem law_leaves_dispatch (__k : Nat) (u : String) (k : String) (p : KorePattern) :
    runFuel kayo_law_leaves_step __k (.call_law_leaves u k p) = tagOutcome kayo_law_leavesOut.ret_law_leaves (__kayo_fn_law_leaves_fuel __k u k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [law_leaves_raw_succ, law_leaves_succ]

theorem law_leaves_return_tag (__k : Nat) (u : String) (k : String) (p : KorePattern) (__out : kayo_law_leavesOut)
    (__h : runFuel kayo_law_leaves_step __k (.call_law_leaves u k p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_law_leaves __v ∧ __kayo_fn_law_leaves_fuel __k u k p = .ok __v := by
  rw [law_leaves_dispatch] at __h
  cases __r : __kayo_fn_law_leaves_fuel __k u k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem law_leaves_request_eval {ε : Type} (__k : Nat) (u : String) (k : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_law_leaves (ε := ε) u k p) (runFuel kayo_law_leaves_step __k) =
      match __kayo_fn_law_leaves_fuel __k u k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_law_leaves KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, law_leaves_dispatch]
  cases __kayo_fn_law_leaves_fuel __k u k p <;> rfl

theorem law_leaves_request_run (__k : Nat) (u : String) (k : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_law_leaves (ε := Empty) u k p) (runFuel kayo_law_leaves_step __k) = __kayo_fn_law_leaves_fuel __k u k p := by
  unfold KayoProg.run
  rw [law_leaves_request_eval]
  cases __kayo_fn_law_leaves_fuel __k u k p <;> rfl


theorem free_in_zero (key : String) (p : KorePattern) :
    __kayo_fn_free_in_fuel 0 key p = .timeout := rfl

theorem free_in_raw_succ (__k : Nat) (key : String) (p : KorePattern) :
    runFuel kayo_free_in_step (__k + 1) (.call_free_in key p) =
      tagOutcome kayo_free_inOut.ret_free_in (KayoProg.run (__kayo_body_free_in key p) (runFuel kayo_free_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_free_in key p) (runFuel kayo_free_in_step __k) kayo_free_inOut.ret_free_in

theorem free_in_succ (__k : Nat) (key : String) (p : KorePattern) :
    __kayo_fn_free_in_fuel (__k + 1) key p = KayoProg.run (__kayo_body_free_in key p) (runFuel kayo_free_in_step __k) := by
  unfold __kayo_fn_free_in_fuel
  rw [free_in_raw_succ]
  cases KayoProg.run (__kayo_body_free_in key p) (runFuel kayo_free_in_step __k) <;> rfl

theorem free_in_dispatch (__k : Nat) (key : String) (p : KorePattern) :
    runFuel kayo_free_in_step __k (.call_free_in key p) = tagOutcome kayo_free_inOut.ret_free_in (__kayo_fn_free_in_fuel __k key p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [free_in_raw_succ, free_in_succ]

theorem free_in_return_tag (__k : Nat) (key : String) (p : KorePattern) (__out : kayo_free_inOut)
    (__h : runFuel kayo_free_in_step __k (.call_free_in key p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_free_in __v ∧ __kayo_fn_free_in_fuel __k key p = .ok __v := by
  rw [free_in_dispatch] at __h
  cases __r : __kayo_fn_free_in_fuel __k key p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem free_in_request_eval {ε : Type} (__k : Nat) (key : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_free_in (ε := ε) key p) (runFuel kayo_free_in_step __k) =
      match __kayo_fn_free_in_fuel __k key p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_free_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, free_in_dispatch]
  cases __kayo_fn_free_in_fuel __k key p <;> rfl

theorem free_in_request_run (__k : Nat) (key : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_free_in (ε := Empty) key p) (runFuel kayo_free_in_step __k) = __kayo_fn_free_in_fuel __k key p := by
  unfold KayoProg.run
  rw [free_in_request_eval]
  cases __kayo_fn_free_in_fuel __k key p <;> rfl


theorem ctor_term_zero (funcs : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_ctor_term_fuel 0 funcs p = .timeout := rfl

theorem ctor_term_raw_succ (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_ctor_term_step (__k + 1) (.call_ctor_term funcs p) =
      tagOutcome kayo_ctor_termOut.ret_ctor_term (KayoProg.run (__kayo_body_ctor_term funcs p) (runFuel kayo_ctor_term_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ctor_term funcs p) (runFuel kayo_ctor_term_step __k) kayo_ctor_termOut.ret_ctor_term

theorem ctor_term_succ (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_ctor_term_fuel (__k + 1) funcs p = KayoProg.run (__kayo_body_ctor_term funcs p) (runFuel kayo_ctor_term_step __k) := by
  unfold __kayo_fn_ctor_term_fuel
  rw [ctor_term_raw_succ]
  cases KayoProg.run (__kayo_body_ctor_term funcs p) (runFuel kayo_ctor_term_step __k) <;> rfl

theorem ctor_term_dispatch (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_ctor_term_step __k (.call_ctor_term funcs p) = tagOutcome kayo_ctor_termOut.ret_ctor_term (__kayo_fn_ctor_term_fuel __k funcs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ctor_term_raw_succ, ctor_term_succ]

theorem ctor_term_return_tag (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) (__out : kayo_ctor_termOut)
    (__h : runFuel kayo_ctor_term_step __k (.call_ctor_term funcs p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_ctor_term __v ∧ __kayo_fn_ctor_term_fuel __k funcs p = .ok __v := by
  rw [ctor_term_dispatch] at __h
  cases __r : __kayo_fn_ctor_term_fuel __k funcs p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ctor_term_request_eval {ε : Type} (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_ctor_term (ε := ε) funcs p) (runFuel kayo_ctor_term_step __k) =
      match __kayo_fn_ctor_term_fuel __k funcs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ctor_term KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ctor_term_dispatch]
  cases __kayo_fn_ctor_term_fuel __k funcs p <;> rfl

theorem ctor_term_request_run (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_ctor_term (ε := Empty) funcs p) (runFuel kayo_ctor_term_step __k) = __kayo_fn_ctor_term_fuel __k funcs p := by
  unfold KayoProg.run
  rw [ctor_term_request_eval]
  cases __kayo_fn_ctor_term_fuel __k funcs p <;> rfl


theorem prop_fold_zero (p : KorePattern) :
    __kayo_fn_prop_fold_fuel 0 p = .timeout := rfl

theorem prop_fold_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_prop_fold_step (__k + 1) (.call_prop_fold p) =
      tagOutcome kayo_prop_foldOut.ret_prop_fold (KayoProg.run (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k) kayo_prop_foldOut.ret_prop_fold

theorem prop_fold_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_prop_fold_fuel (__k + 1) p = KayoProg.run (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k) := by
  unfold __kayo_fn_prop_fold_fuel
  rw [prop_fold_raw_succ]
  cases KayoProg.run (__kayo_body_prop_fold p) (runFuel kayo_prop_fold_step __k) <;> rfl

theorem prop_fold_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_prop_fold_step __k (.call_prop_fold p) = tagOutcome kayo_prop_foldOut.ret_prop_fold (__kayo_fn_prop_fold_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [prop_fold_raw_succ, prop_fold_succ]

theorem prop_fold_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_prop_foldOut)
    (__h : runFuel kayo_prop_fold_step __k (.call_prop_fold p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_prop_fold __v ∧ __kayo_fn_prop_fold_fuel __k p = .ok __v := by
  rw [prop_fold_dispatch] at __h
  cases __r : __kayo_fn_prop_fold_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem prop_fold_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_prop_fold (ε := ε) p) (runFuel kayo_prop_fold_step __k) =
      match __kayo_fn_prop_fold_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_prop_fold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, prop_fold_dispatch]
  cases __kayo_fn_prop_fold_fuel __k p <;> rfl

theorem prop_fold_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_prop_fold (ε := Empty) p) (runFuel kayo_prop_fold_step __k) = __kayo_fn_prop_fold_fuel __k p := by
  unfold KayoProg.run
  rw [prop_fold_request_eval]
  cases __kayo_fn_prop_fold_fuel __k p <;> rfl


theorem alnum_from_zero (s : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_alnum_from 0 s i __prev = .timeout := rfl

theorem alnum_from_raw_succ (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_alnum_from_step (__k + 1) (.call_alnum_from s i __prev) =
      tagOutcome kayo_alnum_fromOut.ret_alnum_from (KayoProg.run (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k) kayo_alnum_fromOut.ret_alnum_from

theorem alnum_from_succ (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    __kayo_worker_alnum_from (__k + 1) s i __prev = KayoProg.run (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k) := by
  unfold __kayo_worker_alnum_from
  rw [alnum_from_raw_succ]
  cases KayoProg.run (__kayo_body_alnum_from s i __prev) (runFuel kayo_alnum_from_step __k) <;> rfl

theorem alnum_from_dispatch (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    runFuel kayo_alnum_from_step __k (.call_alnum_from s i __prev) = tagOutcome kayo_alnum_fromOut.ret_alnum_from (__kayo_worker_alnum_from __k s i __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [alnum_from_raw_succ, alnum_from_succ]

theorem alnum_from_return_tag (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) (__out : kayo_alnum_fromOut)
    (__h : runFuel kayo_alnum_from_step __k (.call_alnum_from s i __prev) = .ok __out) :
    ∃ __v : Bool, __out = .ret_alnum_from __v ∧ __kayo_worker_alnum_from __k s i __prev = .ok __v := by
  rw [alnum_from_dispatch] at __h
  cases __r : __kayo_worker_alnum_from __k s i __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem alnum_from_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_alnum_from (ε := ε) s i __prev) (runFuel kayo_alnum_from_step __k) =
      match __kayo_worker_alnum_from __k s i __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_alnum_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, alnum_from_dispatch]
  cases __kayo_worker_alnum_from __k s i __prev <;> rfl

theorem alnum_from_request_run (__k : Nat) (s : String) (i : UInt64) (__prev : Option Int) :
    KayoProg.run (__kayo_req_alnum_from (ε := Empty) s i __prev) (runFuel kayo_alnum_from_step __k) = __kayo_worker_alnum_from __k s i __prev := by
  unfold KayoProg.run
  rw [alnum_from_request_eval]
  cases __kayo_worker_alnum_from __k s i __prev <;> rfl


end KayoSpec
