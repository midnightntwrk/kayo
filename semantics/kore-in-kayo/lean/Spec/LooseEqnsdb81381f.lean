module
public import Spec.Loose

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem lone_zero (c : KorePattern) :
    __kayo_fn_lone_fuel 0 c = .timeout := rfl

theorem lone_raw_succ (__k : Nat) (c : KorePattern) :
    runFuel kayo_lone_step (__k + 1) (.call_lone c) =
      tagOutcome kayo_loneOut.ret_lone (KayoProg.run (__kayo_body_lone c) (runFuel kayo_lone_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lone c) (runFuel kayo_lone_step __k) kayo_loneOut.ret_lone

theorem lone_succ (__k : Nat) (c : KorePattern) :
    __kayo_fn_lone_fuel (__k + 1) c = KayoProg.run (__kayo_body_lone c) (runFuel kayo_lone_step __k) := by
  unfold __kayo_fn_lone_fuel
  rw [lone_raw_succ]
  cases KayoProg.run (__kayo_body_lone c) (runFuel kayo_lone_step __k) <;> rfl

theorem lone_dispatch (__k : Nat) (c : KorePattern) :
    runFuel kayo_lone_step __k (.call_lone c) = tagOutcome kayo_loneOut.ret_lone (__kayo_fn_lone_fuel __k c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lone_raw_succ, lone_succ]

theorem lone_return_tag (__k : Nat) (c : KorePattern) (__out : kayo_loneOut)
    (__h : runFuel kayo_lone_step __k (.call_lone c) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_lone __v ∧ __kayo_fn_lone_fuel __k c = .ok __v := by
  rw [lone_dispatch] at __h
  cases __r : __kayo_fn_lone_fuel __k c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lone_request_eval {ε : Type} (__k : Nat) (c : KorePattern) :
    KayoProg.eval (__kayo_req_lone (ε := ε) c) (runFuel kayo_lone_step __k) =
      match __kayo_fn_lone_fuel __k c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lone KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lone_dispatch]
  cases __kayo_fn_lone_fuel __k c <;> rfl

theorem lone_request_run (__k : Nat) (c : KorePattern) :
    KayoProg.run (__kayo_req_lone (ε := Empty) c) (runFuel kayo_lone_step __k) = __kayo_fn_lone_fuel __k c := by
  unfold KayoProg.run
  rw [lone_request_eval]
  cases __kayo_fn_lone_fuel __k c <;> rfl


theorem open_vars_m5loose_zero (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_open_vars_m5loose_fuel 0 p acc = .timeout := rfl

theorem open_vars_m5loose_raw_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_open_vars_m5loose_step (__k + 1) (.call_open_vars_m5loose p acc) =
      tagOutcome kayo_open_vars_m5looseOut.ret_open_vars_m5loose (KayoProg.run (__kayo_body_open_vars_m5loose p acc) (runFuel kayo_open_vars_m5loose_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_vars_m5loose p acc) (runFuel kayo_open_vars_m5loose_step __k) kayo_open_vars_m5looseOut.ret_open_vars_m5loose

theorem open_vars_m5loose_succ (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    __kayo_fn_open_vars_m5loose_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_open_vars_m5loose p acc) (runFuel kayo_open_vars_m5loose_step __k) := by
  unfold __kayo_fn_open_vars_m5loose_fuel
  rw [open_vars_m5loose_raw_succ]
  cases KayoProg.run (__kayo_body_open_vars_m5loose p acc) (runFuel kayo_open_vars_m5loose_step __k) <;> rfl

theorem open_vars_m5loose_dispatch (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    runFuel kayo_open_vars_m5loose_step __k (.call_open_vars_m5loose p acc) = tagOutcome kayo_open_vars_m5looseOut.ret_open_vars_m5loose (__kayo_fn_open_vars_m5loose_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_vars_m5loose_raw_succ, open_vars_m5loose_succ]

theorem open_vars_m5loose_return_tag (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) (__out : kayo_open_vars_m5looseOut)
    (__h : runFuel kayo_open_vars_m5loose_step __k (.call_open_vars_m5loose p acc) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_open_vars_m5loose __v ∧ __kayo_fn_open_vars_m5loose_fuel __k p acc = .ok __v := by
  rw [open_vars_m5loose_dispatch] at __h
  cases __r : __kayo_fn_open_vars_m5loose_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_vars_m5loose_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.eval (__kayo_req_open_vars_m5loose (ε := ε) p acc) (runFuel kayo_open_vars_m5loose_step __k) =
      match __kayo_fn_open_vars_m5loose_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_vars_m5loose KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_vars_m5loose_dispatch]
  cases __kayo_fn_open_vars_m5loose_fuel __k p acc <;> rfl

theorem open_vars_m5loose_request_run (__k : Nat) (p : KorePattern) (acc : (List KoreElemVar)) :
    KayoProg.run (__kayo_req_open_vars_m5loose (ε := Empty) p acc) (runFuel kayo_open_vars_m5loose_step __k) = __kayo_fn_open_vars_m5loose_fuel __k p acc := by
  unfold KayoProg.run
  rw [open_vars_m5loose_request_eval]
  cases __kayo_fn_open_vars_m5loose_fuel __k p acc <;> rfl


theorem solved_zero (th : Theory) (w : Walk) :
    __kayo_fn_solved_fuel 0 th w = .timeout := rfl

theorem solved_raw_succ (__k : Nat) (th : Theory) (w : Walk) :
    runFuel kayo_solved_step (__k + 1) (.call_solved th w) =
      tagOutcome kayo_solvedOut.ret_solved (KayoProg.run (__kayo_body_solved th w) (runFuel kayo_solved_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solved th w) (runFuel kayo_solved_step __k) kayo_solvedOut.ret_solved

theorem solved_succ (__k : Nat) (th : Theory) (w : Walk) :
    __kayo_fn_solved_fuel (__k + 1) th w = KayoProg.run (__kayo_body_solved th w) (runFuel kayo_solved_step __k) := by
  unfold __kayo_fn_solved_fuel
  rw [solved_raw_succ]
  cases KayoProg.run (__kayo_body_solved th w) (runFuel kayo_solved_step __k) <;> rfl

theorem solved_dispatch (__k : Nat) (th : Theory) (w : Walk) :
    runFuel kayo_solved_step __k (.call_solved th w) = tagOutcome kayo_solvedOut.ret_solved (__kayo_fn_solved_fuel __k th w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solved_raw_succ, solved_succ]

theorem solved_return_tag (__k : Nat) (th : Theory) (w : Walk) (__out : kayo_solvedOut)
    (__h : runFuel kayo_solved_step __k (.call_solved th w) = .ok __out) :
    ∃ __v : (Option Walk), __out = .ret_solved __v ∧ __kayo_fn_solved_fuel __k th w = .ok __v := by
  rw [solved_dispatch] at __h
  cases __r : __kayo_fn_solved_fuel __k th w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solved_request_eval {ε : Type} (__k : Nat) (th : Theory) (w : Walk) :
    KayoProg.eval (__kayo_req_solved (ε := ε) th w) (runFuel kayo_solved_step __k) =
      match __kayo_fn_solved_fuel __k th w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solved KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solved_dispatch]
  cases __kayo_fn_solved_fuel __k th w <;> rfl

theorem solved_request_run (__k : Nat) (th : Theory) (w : Walk) :
    KayoProg.run (__kayo_req_solved (ε := Empty) th w) (runFuel kayo_solved_step __k) = __kayo_fn_solved_fuel __k th w := by
  unfold KayoProg.run
  rw [solved_request_eval]
  cases __kayo_fn_solved_fuel __k th w <;> rfl


end KayoSpec
