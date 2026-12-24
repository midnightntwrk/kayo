module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem open_equality_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_open_equality_fuel 0 th p = .timeout := rfl

theorem open_equality_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_open_equality_step (__k + 1) (.call_open_equality th p) =
      tagOutcome kayo_open_equalityOut.ret_open_equality (KayoProg.run (__kayo_body_open_equality th p) (runFuel kayo_open_equality_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_equality th p) (runFuel kayo_open_equality_step __k) kayo_open_equalityOut.ret_open_equality

theorem open_equality_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_open_equality_fuel (__k + 1) th p = KayoProg.run (__kayo_body_open_equality th p) (runFuel kayo_open_equality_step __k) := by
  unfold __kayo_fn_open_equality_fuel
  rw [open_equality_raw_succ]
  cases KayoProg.run (__kayo_body_open_equality th p) (runFuel kayo_open_equality_step __k) <;> rfl

theorem open_equality_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_open_equality_step __k (.call_open_equality th p) = tagOutcome kayo_open_equalityOut.ret_open_equality (__kayo_fn_open_equality_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_equality_raw_succ, open_equality_succ]

theorem open_equality_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_open_equalityOut)
    (__h : runFuel kayo_open_equality_step __k (.call_open_equality th p) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_open_equality __v ∧ __kayo_fn_open_equality_fuel __k th p = .ok __v := by
  rw [open_equality_dispatch] at __h
  cases __r : __kayo_fn_open_equality_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_equality_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_open_equality (ε := ε) th p) (runFuel kayo_open_equality_step __k) =
      match __kayo_fn_open_equality_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_equality KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_equality_dispatch]
  cases __kayo_fn_open_equality_fuel __k th p <;> rfl

theorem open_equality_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_open_equality (ε := Empty) th p) (runFuel kayo_open_equality_step __k) = __kayo_fn_open_equality_fuel __k th p := by
  unfold KayoProg.run
  rw [open_equality_request_eval]
  cases __kayo_fn_open_equality_fuel __k th p <;> rfl


theorem norm_or_hold_zero (th : Theory) (fuel : Int) (p : KorePattern) :
    __kayo_fn_norm_or_hold_fuel 0 th fuel p = .timeout := rfl

theorem norm_or_hold_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    runFuel kayo_norm_or_hold_step (__k + 1) (.call_norm_or_hold th fuel p) =
      tagOutcome kayo_norm_or_holdOut.ret_norm_or_hold (KayoProg.run (__kayo_body_norm_or_hold th fuel p) (runFuel kayo_norm_or_hold_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_or_hold th fuel p) (runFuel kayo_norm_or_hold_step __k) kayo_norm_or_holdOut.ret_norm_or_hold

theorem norm_or_hold_succ (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    __kayo_fn_norm_or_hold_fuel (__k + 1) th fuel p = KayoProg.run (__kayo_body_norm_or_hold th fuel p) (runFuel kayo_norm_or_hold_step __k) := by
  unfold __kayo_fn_norm_or_hold_fuel
  rw [norm_or_hold_raw_succ]
  cases KayoProg.run (__kayo_body_norm_or_hold th fuel p) (runFuel kayo_norm_or_hold_step __k) <;> rfl

theorem norm_or_hold_dispatch (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    runFuel kayo_norm_or_hold_step __k (.call_norm_or_hold th fuel p) = tagOutcome kayo_norm_or_holdOut.ret_norm_or_hold (__kayo_fn_norm_or_hold_fuel __k th fuel p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_or_hold_raw_succ, norm_or_hold_succ]

theorem norm_or_hold_return_tag (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) (__out : kayo_norm_or_holdOut)
    (__h : runFuel kayo_norm_or_hold_step __k (.call_norm_or_hold th fuel p) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_norm_or_hold __v ∧ __kayo_fn_norm_or_hold_fuel __k th fuel p = .ok __v := by
  rw [norm_or_hold_dispatch] at __h
  cases __r : __kayo_fn_norm_or_hold_fuel __k th fuel p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem norm_or_hold_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    KayoProg.eval (__kayo_req_norm_or_hold (ε := ε) th fuel p) (runFuel kayo_norm_or_hold_step __k) =
      match __kayo_fn_norm_or_hold_fuel __k th fuel p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_or_hold KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_or_hold_dispatch]
  cases __kayo_fn_norm_or_hold_fuel __k th fuel p <;> rfl

theorem norm_or_hold_request_run (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    KayoProg.run (__kayo_req_norm_or_hold (ε := Empty) th fuel p) (runFuel kayo_norm_or_hold_step __k) = __kayo_fn_norm_or_hold_fuel __k th fuel p := by
  unfold KayoProg.run
  rw [norm_or_hold_request_eval]
  cases __kayo_fn_norm_or_hold_fuel __k th fuel p <;> rfl


theorem replaced_zero (p : KorePattern) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_replaced_fuel 0 p x y = .timeout := rfl

theorem replaced_raw_succ (__k : Nat) (p : KorePattern) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_replaced_step (__k + 1) (.call_replaced p x y) =
      tagOutcome kayo_replacedOut.ret_replaced (KayoProg.run (__kayo_body_replaced p x y) (runFuel kayo_replaced_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replaced p x y) (runFuel kayo_replaced_step __k) kayo_replacedOut.ret_replaced

theorem replaced_succ (__k : Nat) (p : KorePattern) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_replaced_fuel (__k + 1) p x y = KayoProg.run (__kayo_body_replaced p x y) (runFuel kayo_replaced_step __k) := by
  unfold __kayo_fn_replaced_fuel
  rw [replaced_raw_succ]
  cases KayoProg.run (__kayo_body_replaced p x y) (runFuel kayo_replaced_step __k) <;> rfl

theorem replaced_dispatch (__k : Nat) (p : KorePattern) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_replaced_step __k (.call_replaced p x y) = tagOutcome kayo_replacedOut.ret_replaced (__kayo_fn_replaced_fuel __k p x y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replaced_raw_succ, replaced_succ]

theorem replaced_return_tag (__k : Nat) (p : KorePattern) (x : KorePattern) (y : KorePattern) (__out : kayo_replacedOut)
    (__h : runFuel kayo_replaced_step __k (.call_replaced p x y) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_replaced __v ∧ __kayo_fn_replaced_fuel __k p x y = .ok __v := by
  rw [replaced_dispatch] at __h
  cases __r : __kayo_fn_replaced_fuel __k p x y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replaced_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (x : KorePattern) (y : KorePattern) :
    KayoProg.eval (__kayo_req_replaced (ε := ε) p x y) (runFuel kayo_replaced_step __k) =
      match __kayo_fn_replaced_fuel __k p x y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replaced KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replaced_dispatch]
  cases __kayo_fn_replaced_fuel __k p x y <;> rfl

theorem replaced_request_run (__k : Nat) (p : KorePattern) (x : KorePattern) (y : KorePattern) :
    KayoProg.run (__kayo_req_replaced (ε := Empty) p x y) (runFuel kayo_replaced_step __k) = __kayo_fn_replaced_fuel __k p x y := by
  unfold KayoProg.run
  rw [replaced_request_eval]
  cases __kayo_fn_replaced_fuel __k p x y <;> rfl


theorem ground_ctor_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_ground_ctor_fuel 0 th p = .timeout := rfl

theorem ground_ctor_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_ground_ctor_step (__k + 1) (.call_ground_ctor th p) =
      tagOutcome kayo_ground_ctorOut.ret_ground_ctor (KayoProg.run (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k) kayo_ground_ctorOut.ret_ground_ctor

theorem ground_ctor_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_ground_ctor_fuel (__k + 1) th p = KayoProg.run (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k) := by
  unfold __kayo_fn_ground_ctor_fuel
  rw [ground_ctor_raw_succ]
  cases KayoProg.run (__kayo_body_ground_ctor th p) (runFuel kayo_ground_ctor_step __k) <;> rfl

theorem ground_ctor_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_ground_ctor_step __k (.call_ground_ctor th p) = tagOutcome kayo_ground_ctorOut.ret_ground_ctor (__kayo_fn_ground_ctor_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ground_ctor_raw_succ, ground_ctor_succ]

theorem ground_ctor_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_ground_ctorOut)
    (__h : runFuel kayo_ground_ctor_step __k (.call_ground_ctor th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_ground_ctor __v ∧ __kayo_fn_ground_ctor_fuel __k th p = .ok __v := by
  rw [ground_ctor_dispatch] at __h
  cases __r : __kayo_fn_ground_ctor_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ground_ctor_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_ground_ctor (ε := ε) th p) (runFuel kayo_ground_ctor_step __k) =
      match __kayo_fn_ground_ctor_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ground_ctor KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ground_ctor_dispatch]
  cases __kayo_fn_ground_ctor_fuel __k th p <;> rfl

theorem ground_ctor_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_ground_ctor (ε := Empty) th p) (runFuel kayo_ground_ctor_step __k) = __kayo_fn_ground_ctor_fuel __k th p := by
  unfold KayoProg.run
  rw [ground_ctor_request_eval]
  cases __kayo_fn_ground_ctor_fuel __k th p <;> rfl


theorem unread_calls_zero (th : Theory) (p : KorePattern) (fixed : Bool) (acc : (List String)) :
    __kayo_fn_unread_calls_fuel 0 th p fixed acc = .timeout := rfl

theorem unread_calls_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (fixed : Bool) (acc : (List String)) :
    runFuel kayo_unread_calls_step (__k + 1) (.call_unread_calls th p fixed acc) =
      tagOutcome kayo_unread_callsOut.ret_unread_calls (KayoProg.run (__kayo_body_unread_calls th p fixed acc) (runFuel kayo_unread_calls_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unread_calls th p fixed acc) (runFuel kayo_unread_calls_step __k) kayo_unread_callsOut.ret_unread_calls

theorem unread_calls_succ (__k : Nat) (th : Theory) (p : KorePattern) (fixed : Bool) (acc : (List String)) :
    __kayo_fn_unread_calls_fuel (__k + 1) th p fixed acc = KayoProg.run (__kayo_body_unread_calls th p fixed acc) (runFuel kayo_unread_calls_step __k) := by
  unfold __kayo_fn_unread_calls_fuel
  rw [unread_calls_raw_succ]
  cases KayoProg.run (__kayo_body_unread_calls th p fixed acc) (runFuel kayo_unread_calls_step __k) <;> rfl

theorem unread_calls_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (fixed : Bool) (acc : (List String)) :
    runFuel kayo_unread_calls_step __k (.call_unread_calls th p fixed acc) = tagOutcome kayo_unread_callsOut.ret_unread_calls (__kayo_fn_unread_calls_fuel __k th p fixed acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unread_calls_raw_succ, unread_calls_succ]

theorem unread_calls_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (fixed : Bool) (acc : (List String)) (__out : kayo_unread_callsOut)
    (__h : runFuel kayo_unread_calls_step __k (.call_unread_calls th p fixed acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_unread_calls __v ∧ __kayo_fn_unread_calls_fuel __k th p fixed acc = .ok __v := by
  rw [unread_calls_dispatch] at __h
  cases __r : __kayo_fn_unread_calls_fuel __k th p fixed acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unread_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (fixed : Bool) (acc : (List String)) :
    KayoProg.eval (__kayo_req_unread_calls (ε := ε) th p fixed acc) (runFuel kayo_unread_calls_step __k) =
      match __kayo_fn_unread_calls_fuel __k th p fixed acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unread_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unread_calls_dispatch]
  cases __kayo_fn_unread_calls_fuel __k th p fixed acc <;> rfl

theorem unread_calls_request_run (__k : Nat) (th : Theory) (p : KorePattern) (fixed : Bool) (acc : (List String)) :
    KayoProg.run (__kayo_req_unread_calls (ε := Empty) th p fixed acc) (runFuel kayo_unread_calls_step __k) = __kayo_fn_unread_calls_fuel __k th p fixed acc := by
  unfold KayoProg.run
  rw [unread_calls_request_eval]
  cases __kayo_fn_unread_calls_fuel __k th p fixed acc <;> rfl


end KayoSpec
