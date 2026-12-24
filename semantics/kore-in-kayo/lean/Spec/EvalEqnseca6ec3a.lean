module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem varied_call_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_varied_call_fuel 0 th p = .timeout := rfl

theorem varied_call_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_varied_call_step (__k + 1) (.call_varied_call th p) =
      tagOutcome kayo_varied_callOut.ret_varied_call (KayoProg.run (__kayo_body_varied_call th p) (runFuel kayo_varied_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_varied_call th p) (runFuel kayo_varied_call_step __k) kayo_varied_callOut.ret_varied_call

theorem varied_call_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_varied_call_fuel (__k + 1) th p = KayoProg.run (__kayo_body_varied_call th p) (runFuel kayo_varied_call_step __k) := by
  unfold __kayo_fn_varied_call_fuel
  rw [varied_call_raw_succ]
  cases KayoProg.run (__kayo_body_varied_call th p) (runFuel kayo_varied_call_step __k) <;> rfl

theorem varied_call_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_varied_call_step __k (.call_varied_call th p) = tagOutcome kayo_varied_callOut.ret_varied_call (__kayo_fn_varied_call_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [varied_call_raw_succ, varied_call_succ]

theorem varied_call_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_varied_callOut)
    (__h : runFuel kayo_varied_call_step __k (.call_varied_call th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_varied_call __v ∧ __kayo_fn_varied_call_fuel __k th p = .ok __v := by
  rw [varied_call_dispatch] at __h
  cases __r : __kayo_fn_varied_call_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem varied_call_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_varied_call (ε := ε) th p) (runFuel kayo_varied_call_step __k) =
      match __kayo_fn_varied_call_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_varied_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, varied_call_dispatch]
  cases __kayo_fn_varied_call_fuel __k th p <;> rfl

theorem varied_call_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_varied_call (ε := Empty) th p) (runFuel kayo_varied_call_step __k) = __kayo_fn_varied_call_fuel __k th p := by
  unfold KayoProg.run
  rw [varied_call_request_eval]
  cases __kayo_fn_varied_call_fuel __k th p <;> rfl


theorem rule_at_zero (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) :
    __kayo_fn_rule_at_fuel 0 th fuel env p conds rhs posts written = .timeout := rfl

theorem rule_at_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) :
    runFuel kayo_rule_at_step (__k + 1) (.call_rule_at th fuel env p conds rhs posts written) =
      tagOutcome kayo_rule_atOut.ret_rule_at (KayoProg.run (__kayo_body_rule_at th fuel env p conds rhs posts written) (runFuel kayo_rule_at_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rule_at th fuel env p conds rhs posts written) (runFuel kayo_rule_at_step __k) kayo_rule_atOut.ret_rule_at

theorem rule_at_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) :
    __kayo_fn_rule_at_fuel (__k + 1) th fuel env p conds rhs posts written = KayoProg.run (__kayo_body_rule_at th fuel env p conds rhs posts written) (runFuel kayo_rule_at_step __k) := by
  unfold __kayo_fn_rule_at_fuel
  rw [rule_at_raw_succ]
  cases KayoProg.run (__kayo_body_rule_at th fuel env p conds rhs posts written) (runFuel kayo_rule_at_step __k) <;> rfl

theorem rule_at_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) :
    runFuel kayo_rule_at_step __k (.call_rule_at th fuel env p conds rhs posts written) = tagOutcome kayo_rule_atOut.ret_rule_at (__kayo_fn_rule_at_fuel __k th fuel env p conds rhs posts written) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rule_at_raw_succ, rule_at_succ]

theorem rule_at_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) (__out : kayo_rule_atOut)
    (__h : runFuel kayo_rule_at_step __k (.call_rule_at th fuel env p conds rhs posts written) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_rule_at __v ∧ __kayo_fn_rule_at_fuel __k th fuel env p conds rhs posts written = .ok __v := by
  rw [rule_at_dispatch] at __h
  cases __r : __kayo_fn_rule_at_fuel __k th fuel env p conds rhs posts written <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rule_at_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) :
    KayoProg.eval (__kayo_req_rule_at (ε := ε) th fuel env p conds rhs posts written) (runFuel kayo_rule_at_step __k) =
      match __kayo_fn_rule_at_fuel __k th fuel env p conds rhs posts written with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rule_at KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rule_at_dispatch]
  cases __kayo_fn_rule_at_fuel __k th fuel env p conds rhs posts written <;> rfl

theorem rule_at_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) :
    KayoProg.run (__kayo_req_rule_at (ε := Empty) th fuel env p conds rhs posts written) (runFuel kayo_rule_at_step __k) = __kayo_fn_rule_at_fuel __k th fuel env p conds rhs posts written := by
  unfold KayoProg.run
  rw [rule_at_request_eval]
  cases __kayo_fn_rule_at_fuel __k th fuel env p conds rhs posts written <;> rfl


theorem held_veiled_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_held_veiled_fuel 0 th p = .timeout := rfl

theorem held_veiled_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_held_veiled_step (__k + 1) (.call_held_veiled th p) =
      tagOutcome kayo_held_veiledOut.ret_held_veiled (KayoProg.run (__kayo_body_held_veiled th p) (runFuel kayo_held_veiled_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_veiled th p) (runFuel kayo_held_veiled_step __k) kayo_held_veiledOut.ret_held_veiled

theorem held_veiled_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_held_veiled_fuel (__k + 1) th p = KayoProg.run (__kayo_body_held_veiled th p) (runFuel kayo_held_veiled_step __k) := by
  unfold __kayo_fn_held_veiled_fuel
  rw [held_veiled_raw_succ]
  cases KayoProg.run (__kayo_body_held_veiled th p) (runFuel kayo_held_veiled_step __k) <;> rfl

theorem held_veiled_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_held_veiled_step __k (.call_held_veiled th p) = tagOutcome kayo_held_veiledOut.ret_held_veiled (__kayo_fn_held_veiled_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_veiled_raw_succ, held_veiled_succ]

theorem held_veiled_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_held_veiledOut)
    (__h : runFuel kayo_held_veiled_step __k (.call_held_veiled th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_held_veiled __v ∧ __kayo_fn_held_veiled_fuel __k th p = .ok __v := by
  rw [held_veiled_dispatch] at __h
  cases __r : __kayo_fn_held_veiled_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_veiled_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_held_veiled (ε := ε) th p) (runFuel kayo_held_veiled_step __k) =
      match __kayo_fn_held_veiled_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_veiled KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_veiled_dispatch]
  cases __kayo_fn_held_veiled_fuel __k th p <;> rfl

theorem held_veiled_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_held_veiled (ε := Empty) th p) (runFuel kayo_held_veiled_step __k) = __kayo_fn_held_veiled_fuel __k th p := by
  unfold KayoProg.run
  rw [held_veiled_request_eval]
  cases __kayo_fn_held_veiled_fuel __k th p <;> rfl


theorem varies_on_literal_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_varies_on_literal_fuel 0 th p = .timeout := rfl

theorem varies_on_literal_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_varies_on_literal_step (__k + 1) (.call_varies_on_literal th p) =
      tagOutcome kayo_varies_on_literalOut.ret_varies_on_literal (KayoProg.run (__kayo_body_varies_on_literal th p) (runFuel kayo_varies_on_literal_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_varies_on_literal th p) (runFuel kayo_varies_on_literal_step __k) kayo_varies_on_literalOut.ret_varies_on_literal

theorem varies_on_literal_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_varies_on_literal_fuel (__k + 1) th p = KayoProg.run (__kayo_body_varies_on_literal th p) (runFuel kayo_varies_on_literal_step __k) := by
  unfold __kayo_fn_varies_on_literal_fuel
  rw [varies_on_literal_raw_succ]
  cases KayoProg.run (__kayo_body_varies_on_literal th p) (runFuel kayo_varies_on_literal_step __k) <;> rfl

theorem varies_on_literal_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_varies_on_literal_step __k (.call_varies_on_literal th p) = tagOutcome kayo_varies_on_literalOut.ret_varies_on_literal (__kayo_fn_varies_on_literal_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [varies_on_literal_raw_succ, varies_on_literal_succ]

theorem varies_on_literal_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_varies_on_literalOut)
    (__h : runFuel kayo_varies_on_literal_step __k (.call_varies_on_literal th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_varies_on_literal __v ∧ __kayo_fn_varies_on_literal_fuel __k th p = .ok __v := by
  rw [varies_on_literal_dispatch] at __h
  cases __r : __kayo_fn_varies_on_literal_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem varies_on_literal_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_varies_on_literal (ε := ε) th p) (runFuel kayo_varies_on_literal_step __k) =
      match __kayo_fn_varies_on_literal_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_varies_on_literal KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, varies_on_literal_dispatch]
  cases __kayo_fn_varies_on_literal_fuel __k th p <;> rfl

theorem varies_on_literal_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_varies_on_literal (ε := Empty) th p) (runFuel kayo_varies_on_literal_step __k) = __kayo_fn_varies_on_literal_fuel __k th p := by
  unfold KayoProg.run
  rw [varies_on_literal_request_eval]
  cases __kayo_fn_varies_on_literal_fuel __k th p <;> rfl


end KayoSpec
