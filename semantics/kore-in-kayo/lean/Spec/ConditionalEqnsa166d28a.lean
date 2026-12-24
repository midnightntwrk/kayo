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


theorem unnamed_calls_zero (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_unnamed_calls_fuel 0 th p acc = .timeout := rfl

theorem unnamed_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_unnamed_calls_step (__k + 1) (.call_unnamed_calls th p acc) =
      tagOutcome kayo_unnamed_callsOut.ret_unnamed_calls (KayoProg.run (__kayo_body_unnamed_calls th p acc) (runFuel kayo_unnamed_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unnamed_calls th p acc) (runFuel kayo_unnamed_calls_step __k) kayo_unnamed_callsOut.ret_unnamed_calls

theorem unnamed_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_unnamed_calls_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_unnamed_calls th p acc) (runFuel kayo_unnamed_calls_step __k) := by
  unfold __kayo_fn_unnamed_calls_fuel
  rw [unnamed_calls_raw_succ]
  cases KayoProg.run (__kayo_body_unnamed_calls th p acc) (runFuel kayo_unnamed_calls_step __k) <;> rfl

theorem unnamed_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_unnamed_calls_step __k (.call_unnamed_calls th p acc) = tagOutcome kayo_unnamed_callsOut.ret_unnamed_calls (__kayo_fn_unnamed_calls_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unnamed_calls_raw_succ, unnamed_calls_succ]

theorem unnamed_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_unnamed_callsOut)
    (__h : runFuel kayo_unnamed_calls_step __k (.call_unnamed_calls th p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_unnamed_calls __v ∧ __kayo_fn_unnamed_calls_fuel __k th p acc = .ok __v := by
  rw [unnamed_calls_dispatch] at __h
  cases __r : __kayo_fn_unnamed_calls_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unnamed_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_unnamed_calls (ε := ε) th p acc) (runFuel kayo_unnamed_calls_step __k) =
      match __kayo_fn_unnamed_calls_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unnamed_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unnamed_calls_dispatch]
  cases __kayo_fn_unnamed_calls_fuel __k th p acc <;> rfl

theorem unnamed_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_unnamed_calls (ε := Empty) th p acc) (runFuel kayo_unnamed_calls_step __k) = __kayo_fn_unnamed_calls_fuel __k th p acc := by
  unfold KayoProg.run
  rw [unnamed_calls_request_eval]
  cases __kayo_fn_unnamed_calls_fuel __k th p acc <;> rfl


theorem unsure_value_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_unsure_value_fuel 0 th p = .timeout := rfl

theorem unsure_value_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unsure_value_step (__k + 1) (.call_unsure_value th p) =
      tagOutcome kayo_unsure_valueOut.ret_unsure_value (KayoProg.run (__kayo_body_unsure_value th p) (runFuel kayo_unsure_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unsure_value th p) (runFuel kayo_unsure_value_step __k) kayo_unsure_valueOut.ret_unsure_value

theorem unsure_value_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_unsure_value_fuel (__k + 1) th p = KayoProg.run (__kayo_body_unsure_value th p) (runFuel kayo_unsure_value_step __k) := by
  unfold __kayo_fn_unsure_value_fuel
  rw [unsure_value_raw_succ]
  cases KayoProg.run (__kayo_body_unsure_value th p) (runFuel kayo_unsure_value_step __k) <;> rfl

theorem unsure_value_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_unsure_value_step __k (.call_unsure_value th p) = tagOutcome kayo_unsure_valueOut.ret_unsure_value (__kayo_fn_unsure_value_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unsure_value_raw_succ, unsure_value_succ]

theorem unsure_value_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_unsure_valueOut)
    (__h : runFuel kayo_unsure_value_step __k (.call_unsure_value th p) = .ok __out) :
    ∃ __v : (List String), __out = .ret_unsure_value __v ∧ __kayo_fn_unsure_value_fuel __k th p = .ok __v := by
  rw [unsure_value_dispatch] at __h
  cases __r : __kayo_fn_unsure_value_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unsure_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unsure_value (ε := ε) th p) (runFuel kayo_unsure_value_step __k) =
      match __kayo_fn_unsure_value_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unsure_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unsure_value_dispatch]
  cases __kayo_fn_unsure_value_fuel __k th p <;> rfl

theorem unsure_value_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_unsure_value (ε := Empty) th p) (runFuel kayo_unsure_value_step __k) = __kayo_fn_unsure_value_fuel __k th p := by
  unfold KayoProg.run
  rw [unsure_value_request_eval]
  cases __kayo_fn_unsure_value_fuel __k th p <;> rfl


end KayoSpec
