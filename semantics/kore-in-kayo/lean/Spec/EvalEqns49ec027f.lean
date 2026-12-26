module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem unsure_parts_zero (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    __kayo_fn_unsure_parts_fuel 0 th p inside acc = .timeout := rfl

theorem unsure_parts_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    runFuel kayo_unsure_parts_step (__k + 1) (.call_unsure_parts th p inside acc) =
      tagOutcome kayo_unsure_partsOut.ret_unsure_parts (KayoProg.run (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k) kayo_unsure_partsOut.ret_unsure_parts

theorem unsure_parts_succ (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    __kayo_fn_unsure_parts_fuel (__k + 1) th p inside acc = KayoProg.run (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k) := by
  unfold __kayo_fn_unsure_parts_fuel
  rw [unsure_parts_raw_succ]
  cases KayoProg.run (__kayo_body_unsure_parts th p inside acc) (runFuel kayo_unsure_parts_step __k) <;> rfl

theorem unsure_parts_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    runFuel kayo_unsure_parts_step __k (.call_unsure_parts th p inside acc) = tagOutcome kayo_unsure_partsOut.ret_unsure_parts (__kayo_fn_unsure_parts_fuel __k th p inside acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unsure_parts_raw_succ, unsure_parts_succ]

theorem unsure_parts_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) (__out : kayo_unsure_partsOut)
    (__h : runFuel kayo_unsure_parts_step __k (.call_unsure_parts th p inside acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_unsure_parts __v ∧ __kayo_fn_unsure_parts_fuel __k th p inside acc = .ok __v := by
  rw [unsure_parts_dispatch] at __h
  cases __r : __kayo_fn_unsure_parts_fuel __k th p inside acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unsure_parts_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_unsure_parts (ε := ε) th p inside acc) (runFuel kayo_unsure_parts_step __k) =
      match __kayo_fn_unsure_parts_fuel __k th p inside acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unsure_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unsure_parts_dispatch]
  cases __kayo_fn_unsure_parts_fuel __k th p inside acc <;> rfl

theorem unsure_parts_request_run (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_unsure_parts (ε := Empty) th p inside acc) (runFuel kayo_unsure_parts_step __k) = __kayo_fn_unsure_parts_fuel __k th p inside acc := by
  unfold KayoProg.run
  rw [unsure_parts_request_eval]
  cases __kayo_fn_unsure_parts_fuel __k th p inside acc <;> rfl


theorem premise_nnf_zero (th : Theory) (p : KorePattern) (wanted : Bool) :
    __kayo_fn_premise_nnf_fuel 0 th p wanted = .timeout := rfl

theorem premise_nnf_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (wanted : Bool) :
    runFuel kayo_premise_nnf_step (__k + 1) (.call_premise_nnf th p wanted) =
      tagOutcome kayo_premise_nnfOut.ret_premise_nnf (KayoProg.run (__kayo_body_premise_nnf th p wanted) (runFuel kayo_premise_nnf_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_premise_nnf th p wanted) (runFuel kayo_premise_nnf_step __k) kayo_premise_nnfOut.ret_premise_nnf

theorem premise_nnf_succ (__k : Nat) (th : Theory) (p : KorePattern) (wanted : Bool) :
    __kayo_fn_premise_nnf_fuel (__k + 1) th p wanted = KayoProg.run (__kayo_body_premise_nnf th p wanted) (runFuel kayo_premise_nnf_step __k) := by
  unfold __kayo_fn_premise_nnf_fuel
  rw [premise_nnf_raw_succ]
  cases KayoProg.run (__kayo_body_premise_nnf th p wanted) (runFuel kayo_premise_nnf_step __k) <;> rfl

theorem premise_nnf_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (wanted : Bool) :
    runFuel kayo_premise_nnf_step __k (.call_premise_nnf th p wanted) = tagOutcome kayo_premise_nnfOut.ret_premise_nnf (__kayo_fn_premise_nnf_fuel __k th p wanted) := by
  cases __k with
  | zero => rfl
  | succ k => rw [premise_nnf_raw_succ, premise_nnf_succ]

theorem premise_nnf_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (wanted : Bool) (__out : kayo_premise_nnfOut)
    (__h : runFuel kayo_premise_nnf_step __k (.call_premise_nnf th p wanted) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_premise_nnf __v ∧ __kayo_fn_premise_nnf_fuel __k th p wanted = .ok __v := by
  rw [premise_nnf_dispatch] at __h
  cases __r : __kayo_fn_premise_nnf_fuel __k th p wanted <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem premise_nnf_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (wanted : Bool) :
    KayoProg.eval (__kayo_req_premise_nnf (ε := ε) th p wanted) (runFuel kayo_premise_nnf_step __k) =
      match __kayo_fn_premise_nnf_fuel __k th p wanted with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_premise_nnf KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, premise_nnf_dispatch]
  cases __kayo_fn_premise_nnf_fuel __k th p wanted <;> rfl

theorem premise_nnf_request_run (__k : Nat) (th : Theory) (p : KorePattern) (wanted : Bool) :
    KayoProg.run (__kayo_req_premise_nnf (ε := Empty) th p wanted) (runFuel kayo_premise_nnf_step __k) = __kayo_fn_premise_nnf_fuel __k th p wanted := by
  unfold KayoProg.run
  rw [premise_nnf_request_eval]
  cases __kayo_fn_premise_nnf_fuel __k th p wanted <;> rfl


theorem turned_args_zero (th : Theory) (f : String) (fs : (List KoreSort)) (done : (List KorePattern)) (ps : (List KorePattern)) :
    __kayo_fn_turned_args_fuel 0 th f fs done ps = .timeout := rfl

theorem turned_args_raw_succ (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (done : (List KorePattern)) (ps : (List KorePattern)) :
    runFuel kayo_turned_args_step (__k + 1) (.call_turned_args th f fs done ps) =
      tagOutcome kayo_turned_argsOut.ret_turned_args (KayoProg.run (__kayo_body_turned_args th f fs done ps) (runFuel kayo_turned_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_turned_args th f fs done ps) (runFuel kayo_turned_args_step __k) kayo_turned_argsOut.ret_turned_args

theorem turned_args_succ (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (done : (List KorePattern)) (ps : (List KorePattern)) :
    __kayo_fn_turned_args_fuel (__k + 1) th f fs done ps = KayoProg.run (__kayo_body_turned_args th f fs done ps) (runFuel kayo_turned_args_step __k) := by
  unfold __kayo_fn_turned_args_fuel
  rw [turned_args_raw_succ]
  cases KayoProg.run (__kayo_body_turned_args th f fs done ps) (runFuel kayo_turned_args_step __k) <;> rfl

theorem turned_args_dispatch (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (done : (List KorePattern)) (ps : (List KorePattern)) :
    runFuel kayo_turned_args_step __k (.call_turned_args th f fs done ps) = tagOutcome kayo_turned_argsOut.ret_turned_args (__kayo_fn_turned_args_fuel __k th f fs done ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [turned_args_raw_succ, turned_args_succ]

theorem turned_args_return_tag (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (done : (List KorePattern)) (ps : (List KorePattern)) (__out : kayo_turned_argsOut)
    (__h : runFuel kayo_turned_args_step __k (.call_turned_args th f fs done ps) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_turned_args __v ∧ __kayo_fn_turned_args_fuel __k th f fs done ps = .ok __v := by
  rw [turned_args_dispatch] at __h
  cases __r : __kayo_fn_turned_args_fuel __k th f fs done ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem turned_args_request_eval {ε : Type} (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (done : (List KorePattern)) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_turned_args (ε := ε) th f fs done ps) (runFuel kayo_turned_args_step __k) =
      match __kayo_fn_turned_args_fuel __k th f fs done ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_turned_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, turned_args_dispatch]
  cases __kayo_fn_turned_args_fuel __k th f fs done ps <;> rfl

theorem turned_args_request_run (__k : Nat) (th : Theory) (f : String) (fs : (List KoreSort)) (done : (List KorePattern)) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_turned_args (ε := Empty) th f fs done ps) (runFuel kayo_turned_args_step __k) = __kayo_fn_turned_args_fuel __k th f fs done ps := by
  unfold KayoProg.run
  rw [turned_args_request_eval]
  cases __kayo_fn_turned_args_fuel __k th f fs done ps <;> rfl


theorem turned_inside_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_turned_inside_fuel 0 th p = .timeout := rfl

theorem turned_inside_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_turned_args_step (__k + 1) (.call_turned_inside th p) =
      tagOutcome kayo_turned_argsOut.ret_turned_inside (KayoProg.run (__kayo_body_turned_inside th p) (runFuel kayo_turned_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_turned_inside th p) (runFuel kayo_turned_args_step __k) kayo_turned_argsOut.ret_turned_inside

theorem turned_inside_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_turned_inside_fuel (__k + 1) th p = KayoProg.run (__kayo_body_turned_inside th p) (runFuel kayo_turned_args_step __k) := by
  unfold __kayo_fn_turned_inside_fuel
  rw [turned_inside_raw_succ]
  cases KayoProg.run (__kayo_body_turned_inside th p) (runFuel kayo_turned_args_step __k) <;> rfl

theorem turned_inside_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_turned_args_step __k (.call_turned_inside th p) = tagOutcome kayo_turned_argsOut.ret_turned_inside (__kayo_fn_turned_inside_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [turned_inside_raw_succ, turned_inside_succ]

theorem turned_inside_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_turned_argsOut)
    (__h : runFuel kayo_turned_args_step __k (.call_turned_inside th p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_turned_inside __v ∧ __kayo_fn_turned_inside_fuel __k th p = .ok __v := by
  rw [turned_inside_dispatch] at __h
  cases __r : __kayo_fn_turned_inside_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem turned_inside_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_turned_inside (ε := ε) th p) (runFuel kayo_turned_args_step __k) =
      match __kayo_fn_turned_inside_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_turned_inside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, turned_inside_dispatch]
  cases __kayo_fn_turned_inside_fuel __k th p <;> rfl

theorem turned_inside_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_turned_inside (ε := Empty) th p) (runFuel kayo_turned_args_step __k) = __kayo_fn_turned_inside_fuel __k th p := by
  unfold KayoProg.run
  rw [turned_inside_request_eval]
  cases __kayo_fn_turned_inside_fuel __k th p <;> rfl


end KayoSpec
