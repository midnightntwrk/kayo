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


theorem open_literals_in_zero (p : KorePattern) (acc : (KayoSet String)) :
    __kayo_fn_open_literals_in_fuel 0 p acc = .timeout := rfl

theorem open_literals_in_raw_succ (__k : Nat) (p : KorePattern) (acc : (KayoSet String)) :
    runFuel kayo_open_literals_in_step (__k + 1) (.call_open_literals_in p acc) =
      tagOutcome kayo_open_literals_inOut.ret_open_literals_in (KayoProg.run (__kayo_body_open_literals_in p acc) (runFuel kayo_open_literals_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_literals_in p acc) (runFuel kayo_open_literals_in_step __k) kayo_open_literals_inOut.ret_open_literals_in

theorem open_literals_in_succ (__k : Nat) (p : KorePattern) (acc : (KayoSet String)) :
    __kayo_fn_open_literals_in_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_open_literals_in p acc) (runFuel kayo_open_literals_in_step __k) := by
  unfold __kayo_fn_open_literals_in_fuel
  rw [open_literals_in_raw_succ]
  cases KayoProg.run (__kayo_body_open_literals_in p acc) (runFuel kayo_open_literals_in_step __k) <;> rfl

theorem open_literals_in_dispatch (__k : Nat) (p : KorePattern) (acc : (KayoSet String)) :
    runFuel kayo_open_literals_in_step __k (.call_open_literals_in p acc) = tagOutcome kayo_open_literals_inOut.ret_open_literals_in (__kayo_fn_open_literals_in_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_literals_in_raw_succ, open_literals_in_succ]

theorem open_literals_in_return_tag (__k : Nat) (p : KorePattern) (acc : (KayoSet String)) (__out : kayo_open_literals_inOut)
    (__h : runFuel kayo_open_literals_in_step __k (.call_open_literals_in p acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_open_literals_in __v ∧ __kayo_fn_open_literals_in_fuel __k p acc = .ok __v := by
  rw [open_literals_in_dispatch] at __h
  cases __r : __kayo_fn_open_literals_in_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_literals_in_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_open_literals_in (ε := ε) p acc) (runFuel kayo_open_literals_in_step __k) =
      match __kayo_fn_open_literals_in_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_literals_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_literals_in_dispatch]
  cases __kayo_fn_open_literals_in_fuel __k p acc <;> rfl

theorem open_literals_in_request_run (__k : Nat) (p : KorePattern) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_open_literals_in (ε := Empty) p acc) (runFuel kayo_open_literals_in_step __k) = __kayo_fn_open_literals_in_fuel __k p acc := by
  unfold KayoProg.run
  rw [open_literals_in_request_eval]
  cases __kayo_fn_open_literals_in_fuel __k p acc <;> rfl


end KayoSpec
