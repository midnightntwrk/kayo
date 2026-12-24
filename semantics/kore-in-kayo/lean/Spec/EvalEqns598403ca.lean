module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem stray_zero (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_stray_fuel 0 env keys p = .timeout := rfl

theorem stray_raw_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_stray_step (__k + 1) (.call_stray env keys p) =
      tagOutcome kayo_strayOut.ret_stray (KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) kayo_strayOut.ret_stray

theorem stray_succ (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    __kayo_fn_stray_fuel (__k + 1) env keys p = KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) := by
  unfold __kayo_fn_stray_fuel
  rw [stray_raw_succ]
  cases KayoProg.run (__kayo_body_stray env keys p) (runFuel kayo_stray_step __k) <;> rfl

theorem stray_dispatch (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    runFuel kayo_stray_step __k (.call_stray env keys p) = tagOutcome kayo_strayOut.ret_stray (__kayo_fn_stray_fuel __k env keys p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stray_raw_succ, stray_succ]

theorem stray_return_tag (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) (__out : kayo_strayOut)
    (__h : runFuel kayo_stray_step __k (.call_stray env keys p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_stray __v ∧ __kayo_fn_stray_fuel __k env keys p = .ok __v := by
  rw [stray_dispatch] at __h
  cases __r : __kayo_fn_stray_fuel __k env keys p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stray_request_eval {ε : Type} (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stray (ε := ε) env keys p) (runFuel kayo_stray_step __k) =
      match __kayo_fn_stray_fuel __k env keys p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stray KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stray_dispatch]
  cases __kayo_fn_stray_fuel __k env keys p <;> rfl

theorem stray_request_run (__k : Nat) (env : Env) (keys : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_stray (ε := Empty) env keys p) (runFuel kayo_stray_step __k) = __kayo_fn_stray_fuel __k env keys p := by
  unfold KayoProg.run
  rw [stray_request_eval]
  cases __kayo_fn_stray_fuel __k env keys p <;> rfl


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


theorem firm_keys_zero (th : Theory) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_firm_keys_fuel 0 th p acc = .timeout := rfl

theorem firm_keys_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_firm_keys_step (__k + 1) (.call_firm_keys th p acc) =
      tagOutcome kayo_firm_keysOut.ret_firm_keys (KayoProg.run (__kayo_body_firm_keys th p acc) (runFuel kayo_firm_keys_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_firm_keys th p acc) (runFuel kayo_firm_keys_step __k) kayo_firm_keysOut.ret_firm_keys

theorem firm_keys_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_firm_keys_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_firm_keys th p acc) (runFuel kayo_firm_keys_step __k) := by
  unfold __kayo_fn_firm_keys_fuel
  rw [firm_keys_raw_succ]
  cases KayoProg.run (__kayo_body_firm_keys th p acc) (runFuel kayo_firm_keys_step __k) <;> rfl

theorem firm_keys_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_firm_keys_step __k (.call_firm_keys th p acc) = tagOutcome kayo_firm_keysOut.ret_firm_keys (__kayo_fn_firm_keys_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [firm_keys_raw_succ, firm_keys_succ]

theorem firm_keys_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) (__out : kayo_firm_keysOut)
    (__h : runFuel kayo_firm_keys_step __k (.call_firm_keys th p acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_firm_keys __v ∧ __kayo_fn_firm_keys_fuel __k th p acc = .ok __v := by
  rw [firm_keys_dispatch] at __h
  cases __r : __kayo_fn_firm_keys_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem firm_keys_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    KayoProg.eval (__kayo_req_firm_keys (ε := ε) th p acc) (runFuel kayo_firm_keys_step __k) =
      match __kayo_fn_firm_keys_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_firm_keys KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, firm_keys_dispatch]
  cases __kayo_fn_firm_keys_fuel __k th p acc <;> rfl

theorem firm_keys_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) :
    KayoProg.run (__kayo_req_firm_keys (ε := Empty) th p acc) (runFuel kayo_firm_keys_step __k) = __kayo_fn_firm_keys_fuel __k th p acc := by
  unfold KayoProg.run
  rw [firm_keys_request_eval]
  cases __kayo_fn_firm_keys_fuel __k th p acc <;> rfl


theorem calls_out_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_out_fuel 0 th p = .timeout := rfl

theorem calls_out_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_out_step (__k + 1) (.call_calls_out th p) =
      tagOutcome kayo_calls_outOut.ret_calls_out (KayoProg.run (__kayo_body_calls_out th p) (runFuel kayo_calls_out_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_out th p) (runFuel kayo_calls_out_step __k) kayo_calls_outOut.ret_calls_out

theorem calls_out_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_calls_out_fuel (__k + 1) th p = KayoProg.run (__kayo_body_calls_out th p) (runFuel kayo_calls_out_step __k) := by
  unfold __kayo_fn_calls_out_fuel
  rw [calls_out_raw_succ]
  cases KayoProg.run (__kayo_body_calls_out th p) (runFuel kayo_calls_out_step __k) <;> rfl

theorem calls_out_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_calls_out_step __k (.call_calls_out th p) = tagOutcome kayo_calls_outOut.ret_calls_out (__kayo_fn_calls_out_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_out_raw_succ, calls_out_succ]

theorem calls_out_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_calls_outOut)
    (__h : runFuel kayo_calls_out_step __k (.call_calls_out th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_out __v ∧ __kayo_fn_calls_out_fuel __k th p = .ok __v := by
  rw [calls_out_dispatch] at __h
  cases __r : __kayo_fn_calls_out_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_out_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_calls_out (ε := ε) th p) (runFuel kayo_calls_out_step __k) =
      match __kayo_fn_calls_out_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_out KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_out_dispatch]
  cases __kayo_fn_calls_out_fuel __k th p <;> rfl

theorem calls_out_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_calls_out (ε := Empty) th p) (runFuel kayo_calls_out_step __k) = __kayo_fn_calls_out_fuel __k th p := by
  unfold KayoProg.run
  rw [calls_out_request_eval]
  cases __kayo_fn_calls_out_fuel __k th p <;> rfl


end KayoSpec
