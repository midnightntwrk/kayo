module
public import Spec.Conditional

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem calls_partial_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_partial_fuel 0 th p = .timeout := rfl

theorem calls_partial_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_partial_step (__k + 1) (.call_calls_partial th p) =
      tagOutcome kayo_calls_partialOut.ret_calls_partial (KayoProg.run (__kayo_body_calls_partial th p) (runFuel kayo_calls_partial_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_partial th p) (runFuel kayo_calls_partial_step __k) kayo_calls_partialOut.ret_calls_partial

theorem calls_partial_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_partial_fuel (__k + 1) th p = KayoProg.run (__kayo_body_calls_partial th p) (runFuel kayo_calls_partial_step __k) := by
  unfold __kayo_fn_calls_partial_fuel
  rw [calls_partial_raw_succ]
  cases KayoProg.run (__kayo_body_calls_partial th p) (runFuel kayo_calls_partial_step __k) <;> rfl

theorem calls_partial_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_partial_step __k (.call_calls_partial th p) = tagOutcome kayo_calls_partialOut.ret_calls_partial (__kayo_fn_calls_partial_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_partial_raw_succ, calls_partial_succ]

theorem calls_partial_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_calls_partialOut)
    (__h : runFuel kayo_calls_partial_step __k (.call_calls_partial th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_partial __v ∧ __kayo_fn_calls_partial_fuel __k th p = .ok __v := by
  rw [calls_partial_dispatch] at __h
  cases __r : __kayo_fn_calls_partial_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_partial_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls_partial (ε := ε) th p) (runFuel kayo_calls_partial_step __k) =
      match __kayo_fn_calls_partial_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_partial KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_partial_dispatch]
  cases __kayo_fn_calls_partial_fuel __k th p <;> rfl

theorem calls_partial_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls_partial (ε := Empty) th p) (runFuel kayo_calls_partial_step __k) = __kayo_fn_calls_partial_fuel __k th p := by
  unfold KayoProg.run
  rw [calls_partial_request_eval]
  cases __kayo_fn_calls_partial_fuel __k th p <;> rfl


theorem cn_walk_zero (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) :
    __kayo_fn_cn_walk_fuel 0 th thin wide queue seen terms finals split budget = .timeout := rfl

theorem cn_walk_raw_succ (__k : Nat) (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) :
    runFuel kayo_cn_walk_step (__k + 1) (.call_cn_walk th thin wide queue seen terms finals split budget) =
      tagOutcome kayo_cn_walkOut.ret_cn_walk (KayoProg.run (__kayo_body_cn_walk th thin wide queue seen terms finals split budget) (runFuel kayo_cn_walk_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_walk th thin wide queue seen terms finals split budget) (runFuel kayo_cn_walk_step __k) kayo_cn_walkOut.ret_cn_walk

theorem cn_walk_succ (__k : Nat) (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) :
    __kayo_fn_cn_walk_fuel (__k + 1) th thin wide queue seen terms finals split budget = KayoProg.run (__kayo_body_cn_walk th thin wide queue seen terms finals split budget) (runFuel kayo_cn_walk_step __k) := by
  unfold __kayo_fn_cn_walk_fuel
  rw [cn_walk_raw_succ]
  cases KayoProg.run (__kayo_body_cn_walk th thin wide queue seen terms finals split budget) (runFuel kayo_cn_walk_step __k) <;> rfl

theorem cn_walk_dispatch (__k : Nat) (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) :
    runFuel kayo_cn_walk_step __k (.call_cn_walk th thin wide queue seen terms finals split budget) = tagOutcome kayo_cn_walkOut.ret_cn_walk (__kayo_fn_cn_walk_fuel __k th thin wide queue seen terms finals split budget) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_walk_raw_succ, cn_walk_succ]

theorem cn_walk_return_tag (__k : Nat) (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) (__out : kayo_cn_walkOut)
    (__h : runFuel kayo_cn_walk_step __k (.call_cn_walk th thin wide queue seen terms finals split budget) = .ok __out) :
    ∃ __v : CnWalk, __out = .ret_cn_walk __v ∧ __kayo_fn_cn_walk_fuel __k th thin wide queue seen terms finals split budget = .ok __v := by
  rw [cn_walk_dispatch] at __h
  cases __r : __kayo_fn_cn_walk_fuel __k th thin wide queue seen terms finals split budget <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_walk_request_eval {ε : Type} (__k : Nat) (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) :
    KayoProg.eval (__kayo_req_cn_walk (ε := ε) th thin wide queue seen terms finals split budget) (runFuel kayo_cn_walk_step __k) =
      match __kayo_fn_cn_walk_fuel __k th thin wide queue seen terms finals split budget with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_walk KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_walk_dispatch]
  cases __kayo_fn_cn_walk_fuel __k th thin wide queue seen terms finals split budget <;> rfl

theorem cn_walk_request_run (__k : Nat) (th : Theory) (thin : Theory) (wide : Theory) (queue : (List CnState)) (seen : (KayoSet String)) (terms : (List KorePattern)) (finals : (List KorePattern)) (split : Bool) (budget : Int) :
    KayoProg.run (__kayo_req_cn_walk (ε := Empty) th thin wide queue seen terms finals split budget) (runFuel kayo_cn_walk_step __k) = __kayo_fn_cn_walk_fuel __k th thin wide queue seen terms finals split budget := by
  unfold KayoProg.run
  rw [cn_walk_request_eval]
  cases __kayo_fn_cn_walk_fuel __k th thin wide queue seen terms finals split budget <;> rfl


theorem cn_coll_in_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_coll_in_fuel 0 th p = .timeout := rfl

theorem cn_coll_in_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_coll_in_step (__k + 1) (.call_cn_coll_in th p) =
      tagOutcome kayo_cn_coll_inOut.ret_cn_coll_in (KayoProg.run (__kayo_body_cn_coll_in th p) (runFuel kayo_cn_coll_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_coll_in th p) (runFuel kayo_cn_coll_in_step __k) kayo_cn_coll_inOut.ret_cn_coll_in

theorem cn_coll_in_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_cn_coll_in_fuel (__k + 1) th p = KayoProg.run (__kayo_body_cn_coll_in th p) (runFuel kayo_cn_coll_in_step __k) := by
  unfold __kayo_fn_cn_coll_in_fuel
  rw [cn_coll_in_raw_succ]
  cases KayoProg.run (__kayo_body_cn_coll_in th p) (runFuel kayo_cn_coll_in_step __k) <;> rfl

theorem cn_coll_in_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_cn_coll_in_step __k (.call_cn_coll_in th p) = tagOutcome kayo_cn_coll_inOut.ret_cn_coll_in (__kayo_fn_cn_coll_in_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_coll_in_raw_succ, cn_coll_in_succ]

theorem cn_coll_in_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_cn_coll_inOut)
    (__h : runFuel kayo_cn_coll_in_step __k (.call_cn_coll_in th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cn_coll_in __v ∧ __kayo_fn_cn_coll_in_fuel __k th p = .ok __v := by
  rw [cn_coll_in_dispatch] at __h
  cases __r : __kayo_fn_cn_coll_in_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_coll_in_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_cn_coll_in (ε := ε) th p) (runFuel kayo_cn_coll_in_step __k) =
      match __kayo_fn_cn_coll_in_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_coll_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_coll_in_dispatch]
  cases __kayo_fn_cn_coll_in_fuel __k th p <;> rfl

theorem cn_coll_in_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_cn_coll_in (ε := Empty) th p) (runFuel kayo_cn_coll_in_step __k) = __kayo_fn_cn_coll_in_fuel __k th p := by
  unfold KayoProg.run
  rw [cn_coll_in_request_eval]
  cases __kayo_fn_cn_coll_in_fuel __k th p <;> rfl


theorem raw_head_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_raw_head_fuel 0 th p = .timeout := rfl

theorem raw_head_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_raw_head_step (__k + 1) (.call_raw_head th p) =
      tagOutcome kayo_raw_headOut.ret_raw_head (KayoProg.run (__kayo_body_raw_head th p) (runFuel kayo_raw_head_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_raw_head th p) (runFuel kayo_raw_head_step __k) kayo_raw_headOut.ret_raw_head

theorem raw_head_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_raw_head_fuel (__k + 1) th p = KayoProg.run (__kayo_body_raw_head th p) (runFuel kayo_raw_head_step __k) := by
  unfold __kayo_fn_raw_head_fuel
  rw [raw_head_raw_succ]
  cases KayoProg.run (__kayo_body_raw_head th p) (runFuel kayo_raw_head_step __k) <;> rfl

theorem raw_head_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_raw_head_step __k (.call_raw_head th p) = tagOutcome kayo_raw_headOut.ret_raw_head (__kayo_fn_raw_head_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [raw_head_raw_succ, raw_head_succ]

theorem raw_head_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_raw_headOut)
    (__h : runFuel kayo_raw_head_step __k (.call_raw_head th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_raw_head __v ∧ __kayo_fn_raw_head_fuel __k th p = .ok __v := by
  rw [raw_head_dispatch] at __h
  cases __r : __kayo_fn_raw_head_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem raw_head_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_raw_head (ε := ε) th p) (runFuel kayo_raw_head_step __k) =
      match __kayo_fn_raw_head_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_raw_head KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, raw_head_dispatch]
  cases __kayo_fn_raw_head_fuel __k th p <;> rfl

theorem raw_head_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_raw_head (ε := Empty) th p) (runFuel kayo_raw_head_step __k) = __kayo_fn_raw_head_fuel __k th p := by
  unfold KayoProg.run
  rw [raw_head_request_eval]
  cases __kayo_fn_raw_head_fuel __k th p <;> rfl


theorem cn_one_value_zero (th : Theory) (t : KorePattern) :
    __kayo_fn_cn_one_value_fuel 0 th t = .timeout := rfl

theorem cn_one_value_raw_succ (__k : Nat) (th : Theory) (t : KorePattern) :
    runFuel kayo_cn_one_value_step (__k + 1) (.call_cn_one_value th t) =
      tagOutcome kayo_cn_one_valueOut.ret_cn_one_value (KayoProg.run (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k) kayo_cn_one_valueOut.ret_cn_one_value

theorem cn_one_value_succ (__k : Nat) (th : Theory) (t : KorePattern) :
    __kayo_fn_cn_one_value_fuel (__k + 1) th t = KayoProg.run (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k) := by
  unfold __kayo_fn_cn_one_value_fuel
  rw [cn_one_value_raw_succ]
  cases KayoProg.run (__kayo_body_cn_one_value th t) (runFuel kayo_cn_one_value_step __k) <;> rfl

theorem cn_one_value_dispatch (__k : Nat) (th : Theory) (t : KorePattern) :
    runFuel kayo_cn_one_value_step __k (.call_cn_one_value th t) = tagOutcome kayo_cn_one_valueOut.ret_cn_one_value (__kayo_fn_cn_one_value_fuel __k th t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [cn_one_value_raw_succ, cn_one_value_succ]

theorem cn_one_value_return_tag (__k : Nat) (th : Theory) (t : KorePattern) (__out : kayo_cn_one_valueOut)
    (__h : runFuel kayo_cn_one_value_step __k (.call_cn_one_value th t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_cn_one_value __v ∧ __kayo_fn_cn_one_value_fuel __k th t = .ok __v := by
  rw [cn_one_value_dispatch] at __h
  cases __r : __kayo_fn_cn_one_value_fuel __k th t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem cn_one_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (t : KorePattern) :
    KayoProg.eval (__kayo_req_cn_one_value (ε := ε) th t) (runFuel kayo_cn_one_value_step __k) =
      match __kayo_fn_cn_one_value_fuel __k th t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_cn_one_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, cn_one_value_dispatch]
  cases __kayo_fn_cn_one_value_fuel __k th t <;> rfl

theorem cn_one_value_request_run (__k : Nat) (th : Theory) (t : KorePattern) :
    KayoProg.run (__kayo_req_cn_one_value (ε := Empty) th t) (runFuel kayo_cn_one_value_step __k) = __kayo_fn_cn_one_value_fuel __k th t := by
  unfold KayoProg.run
  rw [cn_one_value_request_eval]
  cases __kayo_fn_cn_one_value_fuel __k th t <;> rfl


end KayoSpec
