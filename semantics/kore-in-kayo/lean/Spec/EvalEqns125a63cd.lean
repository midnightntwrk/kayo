module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem args_gap_zero (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) :
    __kayo_fn_args_gap_fuel 0 th ls xs = .timeout := rfl

theorem args_gap_raw_succ (__k : Nat) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) :
    runFuel kayo_args_gap_step (__k + 1) (.call_args_gap th ls xs) =
      tagOutcome kayo_args_gapOut.ret_args_gap (KayoProg.run (__kayo_body_args_gap th ls xs) (runFuel kayo_args_gap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_args_gap th ls xs) (runFuel kayo_args_gap_step __k) kayo_args_gapOut.ret_args_gap

theorem args_gap_succ (__k : Nat) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) :
    __kayo_fn_args_gap_fuel (__k + 1) th ls xs = KayoProg.run (__kayo_body_args_gap th ls xs) (runFuel kayo_args_gap_step __k) := by
  unfold __kayo_fn_args_gap_fuel
  rw [args_gap_raw_succ]
  cases KayoProg.run (__kayo_body_args_gap th ls xs) (runFuel kayo_args_gap_step __k) <;> rfl

theorem args_gap_dispatch (__k : Nat) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) :
    runFuel kayo_args_gap_step __k (.call_args_gap th ls xs) = tagOutcome kayo_args_gapOut.ret_args_gap (__kayo_fn_args_gap_fuel __k th ls xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [args_gap_raw_succ, args_gap_succ]

theorem args_gap_return_tag (__k : Nat) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) (__out : kayo_args_gapOut)
    (__h : runFuel kayo_args_gap_step __k (.call_args_gap th ls xs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_args_gap __v ∧ __kayo_fn_args_gap_fuel __k th ls xs = .ok __v := by
  rw [args_gap_dispatch] at __h
  cases __r : __kayo_fn_args_gap_fuel __k th ls xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem args_gap_request_eval {ε : Type} (__k : Nat) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_args_gap (ε := ε) th ls xs) (runFuel kayo_args_gap_step __k) =
      match __kayo_fn_args_gap_fuel __k th ls xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_args_gap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, args_gap_dispatch]
  cases __kayo_fn_args_gap_fuel __k th ls xs <;> rfl

theorem args_gap_request_run (__k : Nat) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_args_gap (ε := Empty) th ls xs) (runFuel kayo_args_gap_step __k) = __kayo_fn_args_gap_fuel __k th ls xs := by
  unfold KayoProg.run
  rw [args_gap_request_eval]
  cases __kayo_fn_args_gap_fuel __k th ls xs <;> rfl


theorem head_gap_zero (th : Theory) (l : KorePattern) (s : KorePattern) :
    __kayo_fn_head_gap_fuel 0 th l s = .timeout := rfl

theorem head_gap_raw_succ (__k : Nat) (th : Theory) (l : KorePattern) (s : KorePattern) :
    runFuel kayo_args_gap_step (__k + 1) (.call_head_gap th l s) =
      tagOutcome kayo_args_gapOut.ret_head_gap (KayoProg.run (__kayo_body_head_gap th l s) (runFuel kayo_args_gap_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_head_gap th l s) (runFuel kayo_args_gap_step __k) kayo_args_gapOut.ret_head_gap

theorem head_gap_succ (__k : Nat) (th : Theory) (l : KorePattern) (s : KorePattern) :
    __kayo_fn_head_gap_fuel (__k + 1) th l s = KayoProg.run (__kayo_body_head_gap th l s) (runFuel kayo_args_gap_step __k) := by
  unfold __kayo_fn_head_gap_fuel
  rw [head_gap_raw_succ]
  cases KayoProg.run (__kayo_body_head_gap th l s) (runFuel kayo_args_gap_step __k) <;> rfl

theorem head_gap_dispatch (__k : Nat) (th : Theory) (l : KorePattern) (s : KorePattern) :
    runFuel kayo_args_gap_step __k (.call_head_gap th l s) = tagOutcome kayo_args_gapOut.ret_head_gap (__kayo_fn_head_gap_fuel __k th l s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [head_gap_raw_succ, head_gap_succ]

theorem head_gap_return_tag (__k : Nat) (th : Theory) (l : KorePattern) (s : KorePattern) (__out : kayo_args_gapOut)
    (__h : runFuel kayo_args_gap_step __k (.call_head_gap th l s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_head_gap __v ∧ __kayo_fn_head_gap_fuel __k th l s = .ok __v := by
  rw [head_gap_dispatch] at __h
  cases __r : __kayo_fn_head_gap_fuel __k th l s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem head_gap_request_eval {ε : Type} (__k : Nat) (th : Theory) (l : KorePattern) (s : KorePattern) :
    KayoProg.eval (__kayo_req_head_gap (ε := ε) th l s) (runFuel kayo_args_gap_step __k) =
      match __kayo_fn_head_gap_fuel __k th l s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_head_gap KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, head_gap_dispatch]
  cases __kayo_fn_head_gap_fuel __k th l s <;> rfl

theorem head_gap_request_run (__k : Nat) (th : Theory) (l : KorePattern) (s : KorePattern) :
    KayoProg.run (__kayo_req_head_gap (ε := Empty) th l s) (runFuel kayo_args_gap_step __k) = __kayo_fn_head_gap_fuel __k th l s := by
  unfold KayoProg.run
  rw [head_gap_request_eval]
  cases __kayo_fn_head_gap_fuel __k th l s <;> rfl


theorem settled_calls_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_settled_calls_fuel 0 th p = .timeout := rfl

theorem settled_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_settled_calls_step (__k + 1) (.call_settled_calls th p) =
      tagOutcome kayo_settled_callsOut.ret_settled_calls (KayoProg.run (__kayo_body_settled_calls th p) (runFuel kayo_settled_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settled_calls th p) (runFuel kayo_settled_calls_step __k) kayo_settled_callsOut.ret_settled_calls

theorem settled_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_settled_calls_fuel (__k + 1) th p = KayoProg.run (__kayo_body_settled_calls th p) (runFuel kayo_settled_calls_step __k) := by
  unfold __kayo_fn_settled_calls_fuel
  rw [settled_calls_raw_succ]
  cases KayoProg.run (__kayo_body_settled_calls th p) (runFuel kayo_settled_calls_step __k) <;> rfl

theorem settled_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_settled_calls_step __k (.call_settled_calls th p) = tagOutcome kayo_settled_callsOut.ret_settled_calls (__kayo_fn_settled_calls_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settled_calls_raw_succ, settled_calls_succ]

theorem settled_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_settled_callsOut)
    (__h : runFuel kayo_settled_calls_step __k (.call_settled_calls th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_settled_calls __v ∧ __kayo_fn_settled_calls_fuel __k th p = .ok __v := by
  rw [settled_calls_dispatch] at __h
  cases __r : __kayo_fn_settled_calls_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settled_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_settled_calls (ε := ε) th p) (runFuel kayo_settled_calls_step __k) =
      match __kayo_fn_settled_calls_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settled_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settled_calls_dispatch]
  cases __kayo_fn_settled_calls_fuel __k th p <;> rfl

theorem settled_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_settled_calls (ε := Empty) th p) (runFuel kayo_settled_calls_step __k) = __kayo_fn_settled_calls_fuel __k th p := by
  unfold KayoProg.run
  rw [settled_calls_request_eval]
  cases __kayo_fn_settled_calls_fuel __k th p <;> rfl


theorem try_rule_zero (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    __kayo_fn_try_rule_fuel 0 th fuel state r = .timeout := rfl

theorem try_rule_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    runFuel kayo_try_rule_step (__k + 1) (.call_try_rule th fuel state r) =
      tagOutcome kayo_try_ruleOut.ret_try_rule (KayoProg.run (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k) kayo_try_ruleOut.ret_try_rule

theorem try_rule_succ (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    __kayo_fn_try_rule_fuel (__k + 1) th fuel state r = KayoProg.run (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k) := by
  unfold __kayo_fn_try_rule_fuel
  rw [try_rule_raw_succ]
  cases KayoProg.run (__kayo_body_try_rule th fuel state r) (runFuel kayo_try_rule_step __k) <;> rfl

theorem try_rule_dispatch (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    runFuel kayo_try_rule_step __k (.call_try_rule th fuel state r) = tagOutcome kayo_try_ruleOut.ret_try_rule (__kayo_fn_try_rule_fuel __k th fuel state r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_rule_raw_succ, try_rule_succ]

theorem try_rule_return_tag (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) (__out : kayo_try_ruleOut)
    (__h : runFuel kayo_try_rule_step __k (.call_try_rule th fuel state r) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_try_rule __v ∧ __kayo_fn_try_rule_fuel __k th fuel state r = .ok __v := by
  rw [try_rule_dispatch] at __h
  cases __r : __kayo_fn_try_rule_fuel __k th fuel state r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_rule_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    KayoProg.eval (__kayo_req_try_rule (ε := ε) th fuel state r) (runFuel kayo_try_rule_step __k) =
      match __kayo_fn_try_rule_fuel __k th fuel state r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_rule KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_rule_dispatch]
  cases __kayo_fn_try_rule_fuel __k th fuel state r <;> rfl

theorem try_rule_request_run (__k : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) :
    KayoProg.run (__kayo_req_try_rule (ε := Empty) th fuel state r) (runFuel kayo_try_rule_step __k) = __kayo_fn_try_rule_fuel __k th fuel state r := by
  unfold KayoProg.run
  rw [try_rule_request_eval]
  cases __kayo_fn_try_rule_fuel __k th fuel state r <;> rfl


end KayoSpec
