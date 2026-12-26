module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem cn_two_valued_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_two_valued_fuel 0 th p = .timeout := rfl

theorem cn_two_valued_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_two_valued_step (__k + 1) (.call_cn_two_valued th p) =
      tagOutcome kayo_cn_two_valuedOut.ret_cn_two_valued (KayoProg.run (__kayo_body_cn_two_valued th p) (runFuel kayo_cn_two_valued_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_two_valued th p) (runFuel kayo_cn_two_valued_step __k) kayo_cn_two_valuedOut.ret_cn_two_valued

theorem cn_two_valued_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_two_valued_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cn_two_valued th p) (runFuel kayo_cn_two_valued_step __k) := by
  unfold __kayo_fn_cn_two_valued_fuel
  rw [cn_two_valued_raw_succ]
  cases KayoProg.run (__kayo_body_cn_two_valued th p) (runFuel kayo_cn_two_valued_step __k) <;> rfl

theorem cn_two_valued_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_two_valued_step __k (.call_cn_two_valued th p) = tagOutcome kayo_cn_two_valuedOut.ret_cn_two_valued (__kayo_fn_cn_two_valued_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_two_valued_raw_succ, cn_two_valued_succ]

theorem cn_two_valued_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cn_two_valuedOut)
    (__h : runFuel kayo_cn_two_valued_step __k (.call_cn_two_valued th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cn_two_valued __v ∧ __kayo_fn_cn_two_valued_fuel __k th p = .ok __v := by
  rw [cn_two_valued_dispatch] at __h
  cases __r : __kayo_fn_cn_two_valued_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_two_valued_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cn_two_valued (ε := ε) th p) (runFuel kayo_cn_two_valued_step __k) =
      match __kayo_fn_cn_two_valued_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_two_valued KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_two_valued_dispatch]
  cases __kayo_fn_cn_two_valued_fuel __k th p <;> rfl

theorem cn_two_valued_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cn_two_valued (ε := Empty) th p) (runFuel kayo_cn_two_valued_step __k) = __kayo_fn_cn_two_valued_fuel __k th p := by
  unfold KayoProg.run
  rw [cn_two_valued_request_eval]
  cases __kayo_fn_cn_two_valued_fuel __k th p <;> rfl


theorem cn_bindings_zero (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) :
    __kayo_fn_cn_bindings_fuel 0 th l t acc = .timeout := rfl

theorem cn_bindings_raw_succ (__k : Nat) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) :
    runFuel kayo_cn_bindings_step (__k + 1) (.call_cn_bindings th l t acc) =
      tagOutcome kayo_cn_bindingsOut.ret_cn_bindings (KayoProg.run (__kayo_body_cn_bindings th l t acc) (runFuel kayo_cn_bindings_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_bindings th l t acc) (runFuel kayo_cn_bindings_step __k) kayo_cn_bindingsOut.ret_cn_bindings

theorem cn_bindings_succ (__k : Nat) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) :
    __kayo_fn_cn_bindings_fuel (__k + 1) th l t acc = KayoProg.run (__kayo_body_cn_bindings th l t acc) (runFuel kayo_cn_bindings_step __k) := by
  unfold __kayo_fn_cn_bindings_fuel
  rw [cn_bindings_raw_succ]
  cases KayoProg.run (__kayo_body_cn_bindings th l t acc) (runFuel kayo_cn_bindings_step __k) <;> rfl

theorem cn_bindings_dispatch (__k : Nat) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) :
    runFuel kayo_cn_bindings_step __k (.call_cn_bindings th l t acc) = tagOutcome kayo_cn_bindingsOut.ret_cn_bindings (__kayo_fn_cn_bindings_fuel __k th l t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_bindings_raw_succ, cn_bindings_succ]

theorem cn_bindings_return_tag (__k : Nat) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) (__out : kayo_cn_bindingsOut)
    (__h : runFuel kayo_cn_bindings_step __k (.call_cn_bindings th l t acc) = .ok __out) :
    ∃ __v : (List (KoreElemVar × KorePattern)), __out = .ret_cn_bindings __v ∧ __kayo_fn_cn_bindings_fuel __k th l t acc = .ok __v := by
  rw [cn_bindings_dispatch] at __h
  cases __r : __kayo_fn_cn_bindings_fuel __k th l t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_bindings_request_eval {ε : Type} (__k : Nat) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) :
    KayoProg.eval (__kayo_req_cn_bindings (ε := ε) th l t acc) (runFuel kayo_cn_bindings_step __k) =
      match __kayo_fn_cn_bindings_fuel __k th l t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_bindings KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_bindings_dispatch]
  cases __kayo_fn_cn_bindings_fuel __k th l t acc <;> rfl

theorem cn_bindings_request_run (__k : Nat) (th : Theory) (l : KorePattern) (t : KorePattern) (acc : (List (KoreElemVar × KorePattern))) :
    KayoProg.run (__kayo_req_cn_bindings (ε := Empty) th l t acc) (runFuel kayo_cn_bindings_step __k) = __kayo_fn_cn_bindings_fuel __k th l t acc := by
  unfold KayoProg.run
  rw [cn_bindings_request_eval]
  cases __kayo_fn_cn_bindings_fuel __k th l t acc <;> rfl


theorem cn_bindings_all_zero (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) :
    __kayo_fn_cn_bindings_all_fuel 0 th ls ts acc = .timeout := rfl

theorem cn_bindings_all_raw_succ (__k : Nat) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) :
    runFuel kayo_cn_bindings_step (__k + 1) (.call_cn_bindings_all th ls ts acc) =
      tagOutcome kayo_cn_bindingsOut.ret_cn_bindings_all (KayoProg.run (__kayo_body_cn_bindings_all th ls ts acc) (runFuel kayo_cn_bindings_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_bindings_all th ls ts acc) (runFuel kayo_cn_bindings_step __k) kayo_cn_bindingsOut.ret_cn_bindings_all

theorem cn_bindings_all_succ (__k : Nat) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) :
    __kayo_fn_cn_bindings_all_fuel (__k + 1) th ls ts acc = KayoProg.run (__kayo_body_cn_bindings_all th ls ts acc) (runFuel kayo_cn_bindings_step __k) := by
  unfold __kayo_fn_cn_bindings_all_fuel
  rw [cn_bindings_all_raw_succ]
  cases KayoProg.run (__kayo_body_cn_bindings_all th ls ts acc) (runFuel kayo_cn_bindings_step __k) <;> rfl

theorem cn_bindings_all_dispatch (__k : Nat) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) :
    runFuel kayo_cn_bindings_step __k (.call_cn_bindings_all th ls ts acc) = tagOutcome kayo_cn_bindingsOut.ret_cn_bindings_all (__kayo_fn_cn_bindings_all_fuel __k th ls ts acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_bindings_all_raw_succ, cn_bindings_all_succ]

theorem cn_bindings_all_return_tag (__k : Nat) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) (__out : kayo_cn_bindingsOut)
    (__h : runFuel kayo_cn_bindings_step __k (.call_cn_bindings_all th ls ts acc) = .ok __out) :
    ∃ __v : (List (KoreElemVar × KorePattern)), __out = .ret_cn_bindings_all __v ∧ __kayo_fn_cn_bindings_all_fuel __k th ls ts acc = .ok __v := by
  rw [cn_bindings_all_dispatch] at __h
  cases __r : __kayo_fn_cn_bindings_all_fuel __k th ls ts acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_bindings_all_request_eval {ε : Type} (__k : Nat) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) :
    KayoProg.eval (__kayo_req_cn_bindings_all (ε := ε) th ls ts acc) (runFuel kayo_cn_bindings_step __k) =
      match __kayo_fn_cn_bindings_all_fuel __k th ls ts acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_bindings_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_bindings_all_dispatch]
  cases __kayo_fn_cn_bindings_all_fuel __k th ls ts acc <;> rfl

theorem cn_bindings_all_request_run (__k : Nat) (th : Theory) (ls : (List KorePattern)) (ts : (List KorePattern)) (acc : (List (KoreElemVar × KorePattern))) :
    KayoProg.run (__kayo_req_cn_bindings_all (ε := Empty) th ls ts acc) (runFuel kayo_cn_bindings_step __k) = __kayo_fn_cn_bindings_all_fuel __k th ls ts acc := by
  unfold KayoProg.run
  rw [cn_bindings_all_request_eval]
  cases __kayo_fn_cn_bindings_all_fuel __k th ls ts acc <;> rfl


end KayoSpec
