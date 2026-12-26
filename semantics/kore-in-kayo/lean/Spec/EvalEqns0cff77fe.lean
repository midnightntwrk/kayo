module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem apply_function_zero (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    __kayo_fn_apply_function_fuel 0 th eqs fuel f app = .timeout := rfl

theorem apply_function_raw_succ (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_apply_function th eqs fuel f app) =
      tagOutcome kayo_apply_functionOut.ret_apply_function (KayoProg.run (__kayo_body_apply_function th eqs fuel f app) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_apply_function th eqs fuel f app) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_apply_function

theorem apply_function_succ (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    __kayo_fn_apply_function_fuel (__k + 1) th eqs fuel f app = KayoProg.run (__kayo_body_apply_function th eqs fuel f app) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_apply_function_fuel
  rw [apply_function_raw_succ]
  cases KayoProg.run (__kayo_body_apply_function th eqs fuel f app) (runFuel kayo_apply_function_step __k) <;> rfl

theorem apply_function_dispatch (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_apply_function th eqs fuel f app) = tagOutcome kayo_apply_functionOut.ret_apply_function (__kayo_fn_apply_function_fuel __k th eqs fuel f app) := by
  cases __k with
  | zero => rfl
  | succ k => rw [apply_function_raw_succ, apply_function_succ]

theorem apply_function_return_tag (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_apply_function th eqs fuel f app) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_apply_function __v ∧ __kayo_fn_apply_function_fuel __k th eqs fuel f app = .ok __v := by
  rw [apply_function_dispatch] at __h
  cases __r : __kayo_fn_apply_function_fuel __k th eqs fuel f app <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem apply_function_request_eval {ε : Type} (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    KayoProg.eval (__kayo_req_apply_function (ε := ε) th eqs fuel f app) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_apply_function_fuel __k th eqs fuel f app with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_apply_function KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, apply_function_dispatch]
  cases __kayo_fn_apply_function_fuel __k th eqs fuel f app <;> rfl

theorem apply_function_request_run (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    KayoProg.run (__kayo_req_apply_function (ε := Empty) th eqs fuel f app) (runFuel kayo_apply_function_step __k) = __kayo_fn_apply_function_fuel __k th eqs fuel f app := by
  unfold KayoProg.run
  rw [apply_function_request_eval]
  cases __kayo_fn_apply_function_fuel __k th eqs fuel f app <;> rfl


theorem apply_written_zero (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    __kayo_fn_apply_written_fuel 0 th eqs fuel f app = .timeout := rfl

theorem apply_written_raw_succ (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_apply_written th eqs fuel f app) =
      tagOutcome kayo_apply_functionOut.ret_apply_written (KayoProg.run (__kayo_body_apply_written th eqs fuel f app) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_apply_written th eqs fuel f app) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_apply_written

theorem apply_written_succ (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    __kayo_fn_apply_written_fuel (__k + 1) th eqs fuel f app = KayoProg.run (__kayo_body_apply_written th eqs fuel f app) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_apply_written_fuel
  rw [apply_written_raw_succ]
  cases KayoProg.run (__kayo_body_apply_written th eqs fuel f app) (runFuel kayo_apply_function_step __k) <;> rfl

theorem apply_written_dispatch (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_apply_written th eqs fuel f app) = tagOutcome kayo_apply_functionOut.ret_apply_written (__kayo_fn_apply_written_fuel __k th eqs fuel f app) := by
  cases __k with
  | zero => rfl
  | succ k => rw [apply_written_raw_succ, apply_written_succ]

theorem apply_written_return_tag (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_apply_written th eqs fuel f app) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_apply_written __v ∧ __kayo_fn_apply_written_fuel __k th eqs fuel f app = .ok __v := by
  rw [apply_written_dispatch] at __h
  cases __r : __kayo_fn_apply_written_fuel __k th eqs fuel f app <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem apply_written_request_eval {ε : Type} (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    KayoProg.eval (__kayo_req_apply_written (ε := ε) th eqs fuel f app) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_apply_written_fuel __k th eqs fuel f app with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_apply_written KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, apply_written_dispatch]
  cases __kayo_fn_apply_written_fuel __k th eqs fuel f app <;> rfl

theorem apply_written_request_run (__k : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    KayoProg.run (__kayo_req_apply_written (ε := Empty) th eqs fuel f app) (runFuel kayo_apply_function_step __k) = __kayo_fn_apply_written_fuel __k th eqs fuel f app := by
  unfold KayoProg.run
  rw [apply_written_request_eval]
  cases __kayo_fn_apply_written_fuel __k th eqs fuel f app <;> rfl


theorem compare_zero (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_compare_fuel 0 th fuel env a b = .timeout := rfl

theorem compare_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_compare th fuel env a b) =
      tagOutcome kayo_apply_functionOut.ret_compare (KayoProg.run (__kayo_body_compare th fuel env a b) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_compare th fuel env a b) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_compare

theorem compare_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_compare_fuel (__k + 1) th fuel env a b = KayoProg.run (__kayo_body_compare th fuel env a b) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_compare_fuel
  rw [compare_raw_succ]
  cases KayoProg.run (__kayo_body_compare th fuel env a b) (runFuel kayo_apply_function_step __k) <;> rfl

theorem compare_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_compare th fuel env a b) = tagOutcome kayo_apply_functionOut.ret_compare (__kayo_fn_compare_fuel __k th fuel env a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [compare_raw_succ, compare_succ]

theorem compare_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_compare th fuel env a b) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_compare __v ∧ __kayo_fn_compare_fuel __k th fuel env a b = .ok __v := by
  rw [compare_dispatch] at __h
  cases __r : __kayo_fn_compare_fuel __k th fuel env a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem compare_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_compare (ε := ε) th fuel env a b) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_compare_fuel __k th fuel env a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_compare KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, compare_dispatch]
  cases __kayo_fn_compare_fuel __k th fuel env a b <;> rfl

theorem compare_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_compare (ε := Empty) th fuel env a b) (runFuel kayo_apply_function_step __k) = __kayo_fn_compare_fuel __k th fuel env a b := by
  unfold KayoProg.run
  rw [compare_request_eval]
  cases __kayo_fn_compare_fuel __k th fuel env a b <;> rfl


theorem doubted_eqn_zero (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) :
    __kayo_fn_doubted_eqn_fuel 0 th fuel app e es = .timeout := rfl

theorem doubted_eqn_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_doubted_eqn th fuel app e es) =
      tagOutcome kayo_apply_functionOut.ret_doubted_eqn (KayoProg.run (__kayo_body_doubted_eqn th fuel app e es) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_doubted_eqn th fuel app e es) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_doubted_eqn

theorem doubted_eqn_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) :
    __kayo_fn_doubted_eqn_fuel (__k + 1) th fuel app e es = KayoProg.run (__kayo_body_doubted_eqn th fuel app e es) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_doubted_eqn_fuel
  rw [doubted_eqn_raw_succ]
  cases KayoProg.run (__kayo_body_doubted_eqn th fuel app e es) (runFuel kayo_apply_function_step __k) <;> rfl

theorem doubted_eqn_dispatch (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) :
    runFuel kayo_apply_function_step __k (.call_doubted_eqn th fuel app e es) = tagOutcome kayo_apply_functionOut.ret_doubted_eqn (__kayo_fn_doubted_eqn_fuel __k th fuel app e es) := by
  cases __k with
  | zero => rfl
  | succ k => rw [doubted_eqn_raw_succ, doubted_eqn_succ]

theorem doubted_eqn_return_tag (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_doubted_eqn th fuel app e es) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_doubted_eqn __v ∧ __kayo_fn_doubted_eqn_fuel __k th fuel app e es = .ok __v := by
  rw [doubted_eqn_dispatch] at __h
  cases __r : __kayo_fn_doubted_eqn_fuel __k th fuel app e es <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem doubted_eqn_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) :
    KayoProg.eval (__kayo_req_doubted_eqn (ε := ε) th fuel app e es) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_doubted_eqn_fuel __k th fuel app e es with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_doubted_eqn KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, doubted_eqn_dispatch]
  cases __kayo_fn_doubted_eqn_fuel __k th fuel app e es <;> rfl

theorem doubted_eqn_request_run (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) :
    KayoProg.run (__kayo_req_doubted_eqn (ε := Empty) th fuel app e es) (runFuel kayo_apply_function_step __k) = __kayo_fn_doubted_eqn_fuel __k th fuel app e es := by
  unfold KayoProg.run
  rw [doubted_eqn_request_eval]
  cases __kayo_fn_doubted_eqn_fuel __k th fuel app e es <;> rfl


theorem dropped_calls_zero (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    __kayo_fn_dropped_calls_fuel 0 th fuel raw v = .timeout := rfl

theorem dropped_calls_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_dropped_calls th fuel raw v) =
      tagOutcome kayo_apply_functionOut.ret_dropped_calls (KayoProg.run (__kayo_body_dropped_calls th fuel raw v) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_dropped_calls th fuel raw v) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_dropped_calls

theorem dropped_calls_succ (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    __kayo_fn_dropped_calls_fuel (__k + 1) th fuel raw v = KayoProg.run (__kayo_body_dropped_calls th fuel raw v) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_dropped_calls_fuel
  rw [dropped_calls_raw_succ]
  cases KayoProg.run (__kayo_body_dropped_calls th fuel raw v) (runFuel kayo_apply_function_step __k) <;> rfl

theorem dropped_calls_dispatch (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_dropped_calls th fuel raw v) = tagOutcome kayo_apply_functionOut.ret_dropped_calls (__kayo_fn_dropped_calls_fuel __k th fuel raw v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [dropped_calls_raw_succ, dropped_calls_succ]

theorem dropped_calls_return_tag (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_dropped_calls th fuel raw v) = .ok __out) :
    ∃ __v : (Evs × Int), __out = .ret_dropped_calls __v ∧ __kayo_fn_dropped_calls_fuel __k th fuel raw v = .ok __v := by
  rw [dropped_calls_dispatch] at __h
  cases __r : __kayo_fn_dropped_calls_fuel __k th fuel raw v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem dropped_calls_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    KayoProg.eval (__kayo_req_dropped_calls (ε := ε) th fuel raw v) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_dropped_calls_fuel __k th fuel raw v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_dropped_calls KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, dropped_calls_dispatch]
  cases __kayo_fn_dropped_calls_fuel __k th fuel raw v <;> rfl

theorem dropped_calls_request_run (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    KayoProg.run (__kayo_req_dropped_calls (ε := Empty) th fuel raw v) (runFuel kayo_apply_function_step __k) = __kayo_fn_dropped_calls_fuel __k th fuel raw v := by
  unfold KayoProg.run
  rw [dropped_calls_request_eval]
  cases __kayo_fn_dropped_calls_fuel __k th fuel raw v <;> rfl


theorem drops_call_zero (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    __kayo_fn_drops_call_fuel 0 th fuel raw v = .timeout := rfl

theorem drops_call_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_drops_call th fuel raw v) =
      tagOutcome kayo_apply_functionOut.ret_drops_call (KayoProg.run (__kayo_body_drops_call th fuel raw v) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_drops_call th fuel raw v) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_drops_call

theorem drops_call_succ (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    __kayo_fn_drops_call_fuel (__k + 1) th fuel raw v = KayoProg.run (__kayo_body_drops_call th fuel raw v) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_drops_call_fuel
  rw [drops_call_raw_succ]
  cases KayoProg.run (__kayo_body_drops_call th fuel raw v) (runFuel kayo_apply_function_step __k) <;> rfl

theorem drops_call_dispatch (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_drops_call th fuel raw v) = tagOutcome kayo_apply_functionOut.ret_drops_call (__kayo_fn_drops_call_fuel __k th fuel raw v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [drops_call_raw_succ, drops_call_succ]

theorem drops_call_return_tag (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_drops_call th fuel raw v) = .ok __out) :
    ∃ __v : Bool, __out = .ret_drops_call __v ∧ __kayo_fn_drops_call_fuel __k th fuel raw v = .ok __v := by
  rw [drops_call_dispatch] at __h
  cases __r : __kayo_fn_drops_call_fuel __k th fuel raw v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem drops_call_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    KayoProg.eval (__kayo_req_drops_call (ε := ε) th fuel raw v) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_drops_call_fuel __k th fuel raw v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_drops_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, drops_call_dispatch]
  cases __kayo_fn_drops_call_fuel __k th fuel raw v <;> rfl

theorem drops_call_request_run (__k : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    KayoProg.run (__kayo_req_drops_call (ε := Empty) th fuel raw v) (runFuel kayo_apply_function_step __k) = __kayo_fn_drops_call_fuel __k th fuel raw v := by
  unfold KayoProg.run
  rw [drops_call_request_eval]
  cases __kayo_fn_drops_call_fuel __k th fuel raw v <;> rfl


theorem either_side_zero (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_either_side_fuel 0 th env x y = .timeout := rfl

theorem either_side_raw_succ (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_either_side th env x y) =
      tagOutcome kayo_apply_functionOut.ret_either_side (KayoProg.run (__kayo_body_either_side th env x y) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_either_side th env x y) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_either_side

theorem either_side_succ (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_either_side_fuel (__k + 1) th env x y = KayoProg.run (__kayo_body_either_side th env x y) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_either_side_fuel
  rw [either_side_raw_succ]
  cases KayoProg.run (__kayo_body_either_side th env x y) (runFuel kayo_apply_function_step __k) <;> rfl

theorem either_side_dispatch (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_either_side th env x y) = tagOutcome kayo_apply_functionOut.ret_either_side (__kayo_fn_either_side_fuel __k th env x y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [either_side_raw_succ, either_side_succ]

theorem either_side_return_tag (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_either_side th env x y) = .ok __out) :
    ∃ __v : (Option (String × KorePattern)), __out = .ret_either_side __v ∧ __kayo_fn_either_side_fuel __k th env x y = .ok __v := by
  rw [either_side_dispatch] at __h
  cases __r : __kayo_fn_either_side_fuel __k th env x y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem either_side_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) :
    KayoProg.eval (__kayo_req_either_side (ε := ε) th env x y) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_either_side_fuel __k th env x y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_either_side KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, either_side_dispatch]
  cases __kayo_fn_either_side_fuel __k th env x y <;> rfl

theorem either_side_request_run (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) :
    KayoProg.run (__kayo_req_either_side (ε := Empty) th env x y) (runFuel kayo_apply_function_step __k) = __kayo_fn_either_side_fuel __k th env x y := by
  unfold KayoProg.run
  rw [either_side_request_eval]
  cases __kayo_fn_either_side_fuel __k th env x y <;> rfl


theorem eqn_at_zero (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) :
    __kayo_fn_eqn_at_fuel 0 th fuel app p lhs matched conds rhs posts = .timeout := rfl

theorem eqn_at_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_eqn_at th fuel app p lhs matched conds rhs posts) =
      tagOutcome kayo_apply_functionOut.ret_eqn_at (KayoProg.run (__kayo_body_eqn_at th fuel app p lhs matched conds rhs posts) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eqn_at th fuel app p lhs matched conds rhs posts) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_eqn_at

theorem eqn_at_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) :
    __kayo_fn_eqn_at_fuel (__k + 1) th fuel app p lhs matched conds rhs posts = KayoProg.run (__kayo_body_eqn_at th fuel app p lhs matched conds rhs posts) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_eqn_at_fuel
  rw [eqn_at_raw_succ]
  cases KayoProg.run (__kayo_body_eqn_at th fuel app p lhs matched conds rhs posts) (runFuel kayo_apply_function_step __k) <;> rfl

theorem eqn_at_dispatch (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_eqn_at th fuel app p lhs matched conds rhs posts) = tagOutcome kayo_apply_functionOut.ret_eqn_at (__kayo_fn_eqn_at_fuel __k th fuel app p lhs matched conds rhs posts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eqn_at_raw_succ, eqn_at_succ]

theorem eqn_at_return_tag (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_eqn_at th fuel app p lhs matched conds rhs posts) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_eqn_at __v ∧ __kayo_fn_eqn_at_fuel __k th fuel app p lhs matched conds rhs posts = .ok __v := by
  rw [eqn_at_dispatch] at __h
  cases __r : __kayo_fn_eqn_at_fuel __k th fuel app p lhs matched conds rhs posts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eqn_at_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) :
    KayoProg.eval (__kayo_req_eqn_at (ε := ε) th fuel app p lhs matched conds rhs posts) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_eqn_at_fuel __k th fuel app p lhs matched conds rhs posts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eqn_at KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eqn_at_dispatch]
  cases __kayo_fn_eqn_at_fuel __k th fuel app p lhs matched conds rhs posts <;> rfl

theorem eqn_at_request_run (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) :
    KayoProg.run (__kayo_req_eqn_at (ε := Empty) th fuel app p lhs matched conds rhs posts) (runFuel kayo_apply_function_step __k) = __kayo_fn_eqn_at_fuel __k th fuel app p lhs matched conds rhs posts := by
  unfold KayoProg.run
  rw [eqn_at_request_eval]
  cases __kayo_fn_eqn_at_fuel __k th fuel app p lhs matched conds rhs posts <;> rfl


theorem equality_atom_zero (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_equality_atom_fuel 0 th env a x y = .timeout := rfl

theorem equality_atom_raw_succ (__k : Nat) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_equality_atom th env a x y) =
      tagOutcome kayo_apply_functionOut.ret_equality_atom (KayoProg.run (__kayo_body_equality_atom th env a x y) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_equality_atom th env a x y) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_equality_atom

theorem equality_atom_succ (__k : Nat) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_equality_atom_fuel (__k + 1) th env a x y = KayoProg.run (__kayo_body_equality_atom th env a x y) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_equality_atom_fuel
  rw [equality_atom_raw_succ]
  cases KayoProg.run (__kayo_body_equality_atom th env a x y) (runFuel kayo_apply_function_step __k) <;> rfl

theorem equality_atom_dispatch (__k : Nat) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_equality_atom th env a x y) = tagOutcome kayo_apply_functionOut.ret_equality_atom (__kayo_fn_equality_atom_fuel __k th env a x y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [equality_atom_raw_succ, equality_atom_succ]

theorem equality_atom_return_tag (__k : Nat) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_equality_atom th env a x y) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_equality_atom __v ∧ __kayo_fn_equality_atom_fuel __k th env a x y = .ok __v := by
  rw [equality_atom_dispatch] at __h
  cases __r : __kayo_fn_equality_atom_fuel __k th env a x y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem equality_atom_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) :
    KayoProg.eval (__kayo_req_equality_atom (ε := ε) th env a x y) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_equality_atom_fuel __k th env a x y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_equality_atom KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, equality_atom_dispatch]
  cases __kayo_fn_equality_atom_fuel __k th env a x y <;> rfl

theorem equality_atom_request_run (__k : Nat) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) :
    KayoProg.run (__kayo_req_equality_atom (ε := Empty) th env a x y) (runFuel kayo_apply_function_step __k) = __kayo_fn_equality_atom_fuel __k th env a x y := by
  unfold KayoProg.run
  rw [equality_atom_request_eval]
  cases __kayo_fn_equality_atom_fuel __k th env a x y <;> rfl


theorem eval_app_zero (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) :
    __kayo_fn_eval_app_fuel 0 th fuel t f ss args read = .timeout := rfl

theorem eval_app_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) :
    runFuel kayo_apply_function_step (__k + 1) (.call_eval_app th fuel t f ss args read) =
      tagOutcome kayo_apply_functionOut.ret_eval_app (KayoProg.run (__kayo_body_eval_app th fuel t f ss args read) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_app th fuel t f ss args read) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_eval_app

theorem eval_app_succ (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) :
    __kayo_fn_eval_app_fuel (__k + 1) th fuel t f ss args read = KayoProg.run (__kayo_body_eval_app th fuel t f ss args read) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_eval_app_fuel
  rw [eval_app_raw_succ]
  cases KayoProg.run (__kayo_body_eval_app th fuel t f ss args read) (runFuel kayo_apply_function_step __k) <;> rfl

theorem eval_app_dispatch (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) :
    runFuel kayo_apply_function_step __k (.call_eval_app th fuel t f ss args read) = tagOutcome kayo_apply_functionOut.ret_eval_app (__kayo_fn_eval_app_fuel __k th fuel t f ss args read) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_app_raw_succ, eval_app_succ]

theorem eval_app_return_tag (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_eval_app th fuel t f ss args read) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_eval_app __v ∧ __kayo_fn_eval_app_fuel __k th fuel t f ss args read = .ok __v := by
  rw [eval_app_dispatch] at __h
  cases __r : __kayo_fn_eval_app_fuel __k th fuel t f ss args read <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_app_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) :
    KayoProg.eval (__kayo_req_eval_app (ε := ε) th fuel t f ss args read) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_eval_app_fuel __k th fuel t f ss args read with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_app KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_app_dispatch]
  cases __kayo_fn_eval_app_fuel __k th fuel t f ss args read <;> rfl

theorem eval_app_request_run (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) :
    KayoProg.run (__kayo_req_eval_app (ε := Empty) th fuel t f ss args read) (runFuel kayo_apply_function_step __k) = __kayo_fn_eval_app_fuel __k th fuel t f ss args read := by
  unfold KayoProg.run
  rw [eval_app_request_eval]
  cases __kayo_fn_eval_app_fuel __k th fuel t f ss args read <;> rfl


theorem existence_atom_zero (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) :
    __kayo_fn_existence_atom_fuel 0 th env v body = .timeout := rfl

theorem existence_atom_raw_succ (__k : Nat) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_existence_atom th env v body) =
      tagOutcome kayo_apply_functionOut.ret_existence_atom (KayoProg.run (__kayo_body_existence_atom th env v body) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_existence_atom th env v body) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_existence_atom

theorem existence_atom_succ (__k : Nat) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) :
    __kayo_fn_existence_atom_fuel (__k + 1) th env v body = KayoProg.run (__kayo_body_existence_atom th env v body) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_existence_atom_fuel
  rw [existence_atom_raw_succ]
  cases KayoProg.run (__kayo_body_existence_atom th env v body) (runFuel kayo_apply_function_step __k) <;> rfl

theorem existence_atom_dispatch (__k : Nat) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_existence_atom th env v body) = tagOutcome kayo_apply_functionOut.ret_existence_atom (__kayo_fn_existence_atom_fuel __k th env v body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [existence_atom_raw_succ, existence_atom_succ]

theorem existence_atom_return_tag (__k : Nat) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_existence_atom th env v body) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_existence_atom __v ∧ __kayo_fn_existence_atom_fuel __k th env v body = .ok __v := by
  rw [existence_atom_dispatch] at __h
  cases __r : __kayo_fn_existence_atom_fuel __k th env v body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem existence_atom_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) :
    KayoProg.eval (__kayo_req_existence_atom (ε := ε) th env v body) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_existence_atom_fuel __k th env v body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_existence_atom KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, existence_atom_dispatch]
  cases __kayo_fn_existence_atom_fuel __k th env v body <;> rfl

theorem existence_atom_request_run (__k : Nat) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) :
    KayoProg.run (__kayo_req_existence_atom (ε := Empty) th env v body) (runFuel kayo_apply_function_step __k) = __kayo_fn_existence_atom_fuel __k th env v body := by
  unfold KayoProg.run
  rw [existence_atom_request_eval]
  cases __kayo_fn_existence_atom_fuel __k th env v body <;> rfl


theorem gives_value_zero (th : Theory) (fuel : Int) (p : KorePattern) :
    __kayo_fn_gives_value_fuel 0 th fuel p = .timeout := rfl

theorem gives_value_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_gives_value th fuel p) =
      tagOutcome kayo_apply_functionOut.ret_gives_value (KayoProg.run (__kayo_body_gives_value th fuel p) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gives_value th fuel p) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_gives_value

theorem gives_value_succ (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    __kayo_fn_gives_value_fuel (__k + 1) th fuel p = KayoProg.run (__kayo_body_gives_value th fuel p) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_gives_value_fuel
  rw [gives_value_raw_succ]
  cases KayoProg.run (__kayo_body_gives_value th fuel p) (runFuel kayo_apply_function_step __k) <;> rfl

theorem gives_value_dispatch (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_gives_value th fuel p) = tagOutcome kayo_apply_functionOut.ret_gives_value (__kayo_fn_gives_value_fuel __k th fuel p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gives_value_raw_succ, gives_value_succ]

theorem gives_value_return_tag (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_gives_value th fuel p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gives_value __v ∧ __kayo_fn_gives_value_fuel __k th fuel p = .ok __v := by
  rw [gives_value_dispatch] at __h
  cases __r : __kayo_fn_gives_value_fuel __k th fuel p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gives_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gives_value (ε := ε) th fuel p) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_gives_value_fuel __k th fuel p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gives_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gives_value_dispatch]
  cases __kayo_fn_gives_value_fuel __k th fuel p <;> rfl

theorem gives_value_request_run (__k : Nat) (th : Theory) (fuel : Int) (p : KorePattern) :
    KayoProg.run (__kayo_req_gives_value (ε := Empty) th fuel p) (runFuel kayo_apply_function_step __k) = __kayo_fn_gives_value_fuel __k th fuel p := by
  unfold KayoProg.run
  rw [gives_value_request_eval]
  cases __kayo_fn_gives_value_fuel __k th fuel p <;> rfl


theorem held_equated_zero (th : Theory) (fuel : Int) (f : String) (app : KorePattern) :
    __kayo_fn_held_equated_fuel 0 th fuel f app = .timeout := rfl

theorem held_equated_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_held_equated th fuel f app) =
      tagOutcome kayo_apply_functionOut.ret_held_equated (KayoProg.run (__kayo_body_held_equated th fuel f app) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_equated th fuel f app) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_held_equated

theorem held_equated_succ (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) :
    __kayo_fn_held_equated_fuel (__k + 1) th fuel f app = KayoProg.run (__kayo_body_held_equated th fuel f app) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_held_equated_fuel
  rw [held_equated_raw_succ]
  cases KayoProg.run (__kayo_body_held_equated th fuel f app) (runFuel kayo_apply_function_step __k) <;> rfl

theorem held_equated_dispatch (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_held_equated th fuel f app) = tagOutcome kayo_apply_functionOut.ret_held_equated (__kayo_fn_held_equated_fuel __k th fuel f app) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_equated_raw_succ, held_equated_succ]

theorem held_equated_return_tag (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_held_equated th fuel f app) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_held_equated __v ∧ __kayo_fn_held_equated_fuel __k th fuel f app = .ok __v := by
  rw [held_equated_dispatch] at __h
  cases __r : __kayo_fn_held_equated_fuel __k th fuel f app <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_equated_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) :
    KayoProg.eval (__kayo_req_held_equated (ε := ε) th fuel f app) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_held_equated_fuel __k th fuel f app with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_equated KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_equated_dispatch]
  cases __kayo_fn_held_equated_fuel __k th fuel f app <;> rfl

theorem held_equated_request_run (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) :
    KayoProg.run (__kayo_req_held_equated (ε := Empty) th fuel f app) (runFuel kayo_apply_function_step __k) = __kayo_fn_held_equated_fuel __k th fuel f app := by
  unfold KayoProg.run
  rw [held_equated_request_eval]
  cases __kayo_fn_held_equated_fuel __k th fuel f app <;> rfl


theorem held_loose_zero (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    __kayo_fn_held_loose_fuel 0 th fuel xs = .timeout := rfl

theorem held_loose_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_held_loose th fuel xs) =
      tagOutcome kayo_apply_functionOut.ret_held_loose (KayoProg.run (__kayo_body_held_loose th fuel xs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_loose th fuel xs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_held_loose

theorem held_loose_succ (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    __kayo_fn_held_loose_fuel (__k + 1) th fuel xs = KayoProg.run (__kayo_body_held_loose th fuel xs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_held_loose_fuel
  rw [held_loose_raw_succ]
  cases KayoProg.run (__kayo_body_held_loose th fuel xs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem held_loose_dispatch (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_held_loose th fuel xs) = tagOutcome kayo_apply_functionOut.ret_held_loose (__kayo_fn_held_loose_fuel __k th fuel xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_loose_raw_succ, held_loose_succ]

theorem held_loose_return_tag (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_held_loose th fuel xs) = .ok __out) :
    ∃ __v : (Bool × Int), __out = .ret_held_loose __v ∧ __kayo_fn_held_loose_fuel __k th fuel xs = .ok __v := by
  rw [held_loose_dispatch] at __h
  cases __r : __kayo_fn_held_loose_fuel __k th fuel xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_loose_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_held_loose (ε := ε) th fuel xs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_held_loose_fuel __k th fuel xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_loose KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_loose_dispatch]
  cases __kayo_fn_held_loose_fuel __k th fuel xs <;> rfl

theorem held_loose_request_run (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_held_loose (ε := Empty) th fuel xs) (runFuel kayo_apply_function_step __k) = __kayo_fn_held_loose_fuel __k th fuel xs := by
  unfold KayoProg.run
  rw [held_loose_request_eval]
  cases __kayo_fn_held_loose_fuel __k th fuel xs <;> rfl


theorem holds_zero (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    __kayo_fn_holds_fuel 0 th fuel env c = .timeout := rfl

theorem holds_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_holds th fuel env c) =
      tagOutcome kayo_apply_functionOut.ret_holds (KayoProg.run (__kayo_body_holds th fuel env c) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds th fuel env c) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_holds

theorem holds_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    __kayo_fn_holds_fuel (__k + 1) th fuel env c = KayoProg.run (__kayo_body_holds th fuel env c) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_holds_fuel
  rw [holds_raw_succ]
  cases KayoProg.run (__kayo_body_holds th fuel env c) (runFuel kayo_apply_function_step __k) <;> rfl

theorem holds_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_holds th fuel env c) = tagOutcome kayo_apply_functionOut.ret_holds (__kayo_fn_holds_fuel __k th fuel env c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_raw_succ, holds_succ]

theorem holds_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_holds th fuel env c) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_holds __v ∧ __kayo_fn_holds_fuel __k th fuel env c = .ok __v := by
  rw [holds_dispatch] at __h
  cases __r : __kayo_fn_holds_fuel __k th fuel env c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    KayoProg.eval (__kayo_req_holds (ε := ε) th fuel env c) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_holds_fuel __k th fuel env c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_dispatch]
  cases __kayo_fn_holds_fuel __k th fuel env c <;> rfl

theorem holds_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    KayoProg.run (__kayo_req_holds (ε := Empty) th fuel env c) (runFuel kayo_apply_function_step __k) = __kayo_fn_holds_fuel __k th fuel env c := by
  unfold KayoProg.run
  rw [holds_request_eval]
  cases __kayo_fn_holds_fuel __k th fuel env c <;> rfl


theorem holds_all_zero (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    __kayo_fn_holds_all_fuel 0 th fuel env conds = .timeout := rfl

theorem holds_all_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_holds_all th fuel env conds) =
      tagOutcome kayo_apply_functionOut.ret_holds_all (KayoProg.run (__kayo_body_holds_all th fuel env conds) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_all th fuel env conds) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_holds_all

theorem holds_all_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    __kayo_fn_holds_all_fuel (__k + 1) th fuel env conds = KayoProg.run (__kayo_body_holds_all th fuel env conds) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_holds_all_fuel
  rw [holds_all_raw_succ]
  cases KayoProg.run (__kayo_body_holds_all th fuel env conds) (runFuel kayo_apply_function_step __k) <;> rfl

theorem holds_all_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_holds_all th fuel env conds) = tagOutcome kayo_apply_functionOut.ret_holds_all (__kayo_fn_holds_all_fuel __k th fuel env conds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_all_raw_succ, holds_all_succ]

theorem holds_all_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_holds_all th fuel env conds) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_holds_all __v ∧ __kayo_fn_holds_all_fuel __k th fuel env conds = .ok __v := by
  rw [holds_all_dispatch] at __h
  cases __r : __kayo_fn_holds_all_fuel __k th fuel env conds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_all_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    KayoProg.eval (__kayo_req_holds_all (ε := ε) th fuel env conds) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_holds_all_fuel __k th fuel env conds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_all_dispatch]
  cases __kayo_fn_holds_all_fuel __k th fuel env conds <;> rfl

theorem holds_all_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    KayoProg.run (__kayo_req_holds_all (ε := Empty) th fuel env conds) (runFuel kayo_apply_function_step __k) = __kayo_fn_holds_all_fuel __k th fuel env conds := by
  unfold KayoProg.run
  rw [holds_all_request_eval]
  cases __kayo_fn_holds_all_fuel __k th fuel env conds <;> rfl


theorem holds_any_zero (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) :
    __kayo_fn_holds_any_fuel 0 th fuel env xs = .timeout := rfl

theorem holds_any_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_holds_any th fuel env xs) =
      tagOutcome kayo_apply_functionOut.ret_holds_any (KayoProg.run (__kayo_body_holds_any th fuel env xs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_any th fuel env xs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_holds_any

theorem holds_any_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) :
    __kayo_fn_holds_any_fuel (__k + 1) th fuel env xs = KayoProg.run (__kayo_body_holds_any th fuel env xs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_holds_any_fuel
  rw [holds_any_raw_succ]
  cases KayoProg.run (__kayo_body_holds_any th fuel env xs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem holds_any_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_holds_any th fuel env xs) = tagOutcome kayo_apply_functionOut.ret_holds_any (__kayo_fn_holds_any_fuel __k th fuel env xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_any_raw_succ, holds_any_succ]

theorem holds_any_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_holds_any th fuel env xs) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_holds_any __v ∧ __kayo_fn_holds_any_fuel __k th fuel env xs = .ok __v := by
  rw [holds_any_dispatch] at __h
  cases __r : __kayo_fn_holds_any_fuel __k th fuel env xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_any_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_holds_any (ε := ε) th fuel env xs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_holds_any_fuel __k th fuel env xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_any KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_any_dispatch]
  cases __kayo_fn_holds_any_fuel __k th fuel env xs <;> rfl

theorem holds_any_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_holds_any (ε := Empty) th fuel env xs) (runFuel kayo_apply_function_step __k) = __kayo_fn_holds_any_fuel __k th fuel env xs := by
  unfold KayoProg.run
  rw [holds_any_request_eval]
  cases __kayo_fn_holds_any_fuel __k th fuel env xs <;> rfl


theorem holds_as_true_zero (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    __kayo_fn_holds_as_true_fuel 0 th fuel env p = .timeout := rfl

theorem holds_as_true_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_holds_as_true th fuel env p) =
      tagOutcome kayo_apply_functionOut.ret_holds_as_true (KayoProg.run (__kayo_body_holds_as_true th fuel env p) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_as_true th fuel env p) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_holds_as_true

theorem holds_as_true_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    __kayo_fn_holds_as_true_fuel (__k + 1) th fuel env p = KayoProg.run (__kayo_body_holds_as_true th fuel env p) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_holds_as_true_fuel
  rw [holds_as_true_raw_succ]
  cases KayoProg.run (__kayo_body_holds_as_true th fuel env p) (runFuel kayo_apply_function_step __k) <;> rfl

theorem holds_as_true_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_holds_as_true th fuel env p) = tagOutcome kayo_apply_functionOut.ret_holds_as_true (__kayo_fn_holds_as_true_fuel __k th fuel env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_as_true_raw_succ, holds_as_true_succ]

theorem holds_as_true_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_holds_as_true th fuel env p) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_holds_as_true __v ∧ __kayo_fn_holds_as_true_fuel __k th fuel env p = .ok __v := by
  rw [holds_as_true_dispatch] at __h
  cases __r : __kayo_fn_holds_as_true_fuel __k th fuel env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_as_true_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_as_true (ε := ε) th fuel env p) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_holds_as_true_fuel __k th fuel env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_as_true KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_as_true_dispatch]
  cases __kayo_fn_holds_as_true_fuel __k th fuel env p <;> rfl

theorem holds_as_true_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_as_true (ε := Empty) th fuel env p) (runFuel kayo_apply_function_step __k) = __kayo_fn_holds_as_true_fuel __k th fuel env p := by
  unfold KayoProg.run
  rw [holds_as_true_request_eval]
  cases __kayo_fn_holds_as_true_fuel __k th fuel env p <;> rfl


theorem holds_plain_zero (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    __kayo_fn_holds_plain_fuel 0 th fuel env c = .timeout := rfl

theorem holds_plain_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_holds_plain th fuel env c) =
      tagOutcome kayo_apply_functionOut.ret_holds_plain (KayoProg.run (__kayo_body_holds_plain th fuel env c) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_plain th fuel env c) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_holds_plain

theorem holds_plain_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    __kayo_fn_holds_plain_fuel (__k + 1) th fuel env c = KayoProg.run (__kayo_body_holds_plain th fuel env c) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_holds_plain_fuel
  rw [holds_plain_raw_succ]
  cases KayoProg.run (__kayo_body_holds_plain th fuel env c) (runFuel kayo_apply_function_step __k) <;> rfl

theorem holds_plain_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_holds_plain th fuel env c) = tagOutcome kayo_apply_functionOut.ret_holds_plain (__kayo_fn_holds_plain_fuel __k th fuel env c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_plain_raw_succ, holds_plain_succ]

theorem holds_plain_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_holds_plain th fuel env c) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_holds_plain __v ∧ __kayo_fn_holds_plain_fuel __k th fuel env c = .ok __v := by
  rw [holds_plain_dispatch] at __h
  cases __r : __kayo_fn_holds_plain_fuel __k th fuel env c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_plain_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    KayoProg.eval (__kayo_req_holds_plain (ε := ε) th fuel env c) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_holds_plain_fuel __k th fuel env c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_plain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_plain_dispatch]
  cases __kayo_fn_holds_plain_fuel __k th fuel env c <;> rfl

theorem holds_plain_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    KayoProg.run (__kayo_req_holds_plain (ε := Empty) th fuel env c) (runFuel kayo_apply_function_step __k) = __kayo_fn_holds_plain_fuel __k th fuel env c := by
  unfold KayoProg.run
  rw [holds_plain_request_eval]
  cases __kayo_fn_holds_plain_fuel __k th fuel env c <;> rfl


theorem lazy_ite_zero (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    __kayo_fn_lazy_ite_fuel 0 th fuel t f ss args = .timeout := rfl

theorem lazy_ite_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_lazy_ite th fuel t f ss args) =
      tagOutcome kayo_apply_functionOut.ret_lazy_ite (KayoProg.run (__kayo_body_lazy_ite th fuel t f ss args) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lazy_ite th fuel t f ss args) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_lazy_ite

theorem lazy_ite_succ (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    __kayo_fn_lazy_ite_fuel (__k + 1) th fuel t f ss args = KayoProg.run (__kayo_body_lazy_ite th fuel t f ss args) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_lazy_ite_fuel
  rw [lazy_ite_raw_succ]
  cases KayoProg.run (__kayo_body_lazy_ite th fuel t f ss args) (runFuel kayo_apply_function_step __k) <;> rfl

theorem lazy_ite_dispatch (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_lazy_ite th fuel t f ss args) = tagOutcome kayo_apply_functionOut.ret_lazy_ite (__kayo_fn_lazy_ite_fuel __k th fuel t f ss args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lazy_ite_raw_succ, lazy_ite_succ]

theorem lazy_ite_return_tag (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_lazy_ite th fuel t f ss args) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_lazy_ite __v ∧ __kayo_fn_lazy_ite_fuel __k th fuel t f ss args = .ok __v := by
  rw [lazy_ite_dispatch] at __h
  cases __r : __kayo_fn_lazy_ite_fuel __k th fuel t f ss args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lazy_ite_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_lazy_ite (ε := ε) th fuel t f ss args) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_lazy_ite_fuel __k th fuel t f ss args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lazy_ite KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lazy_ite_dispatch]
  cases __kayo_fn_lazy_ite_fuel __k th fuel t f ss args <;> rfl

theorem lazy_ite_request_run (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_lazy_ite (ε := Empty) th fuel t f ss args) (runFuel kayo_apply_function_step __k) = __kayo_fn_lazy_ite_fuel __k th fuel t f ss args := by
  unfold KayoProg.run
  rw [lazy_ite_request_eval]
  cases __kayo_fn_lazy_ite_fuel __k th fuel t f ss args <;> rfl


theorem may_be_empty_zero (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    __kayo_fn_may_be_empty_fuel 0 th fuel env p = .timeout := rfl

theorem may_be_empty_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_may_be_empty th fuel env p) =
      tagOutcome kayo_apply_functionOut.ret_may_be_empty (KayoProg.run (__kayo_body_may_be_empty th fuel env p) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_may_be_empty th fuel env p) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_may_be_empty

theorem may_be_empty_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    __kayo_fn_may_be_empty_fuel (__k + 1) th fuel env p = KayoProg.run (__kayo_body_may_be_empty th fuel env p) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_may_be_empty_fuel
  rw [may_be_empty_raw_succ]
  cases KayoProg.run (__kayo_body_may_be_empty th fuel env p) (runFuel kayo_apply_function_step __k) <;> rfl

theorem may_be_empty_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_may_be_empty th fuel env p) = tagOutcome kayo_apply_functionOut.ret_may_be_empty (__kayo_fn_may_be_empty_fuel __k th fuel env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [may_be_empty_raw_succ, may_be_empty_succ]

theorem may_be_empty_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_may_be_empty th fuel env p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_may_be_empty __v ∧ __kayo_fn_may_be_empty_fuel __k th fuel env p = .ok __v := by
  rw [may_be_empty_dispatch] at __h
  cases __r : __kayo_fn_may_be_empty_fuel __k th fuel env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem may_be_empty_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    KayoProg.eval (__kayo_req_may_be_empty (ε := ε) th fuel env p) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_may_be_empty_fuel __k th fuel env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_may_be_empty KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, may_be_empty_dispatch]
  cases __kayo_fn_may_be_empty_fuel __k th fuel env p <;> rfl

theorem may_be_empty_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    KayoProg.run (__kayo_req_may_be_empty (ε := Empty) th fuel env p) (runFuel kayo_apply_function_step __k) = __kayo_fn_may_be_empty_fuel __k th fuel env p := by
  unfold KayoProg.run
  rw [may_be_empty_request_eval]
  cases __kayo_fn_may_be_empty_fuel __k th fuel env p <;> rfl


theorem may_miss_zero (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_may_miss_fuel 0 th p acc = .timeout := rfl

theorem may_miss_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_may_miss th p acc) =
      tagOutcome kayo_apply_functionOut.ret_may_miss (KayoProg.run (__kayo_body_may_miss th p acc) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_may_miss th p acc) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_may_miss

theorem may_miss_succ (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    __kayo_fn_may_miss_fuel (__k + 1) th p acc = KayoProg.run (__kayo_body_may_miss th p acc) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_may_miss_fuel
  rw [may_miss_raw_succ]
  cases KayoProg.run (__kayo_body_may_miss th p acc) (runFuel kayo_apply_function_step __k) <;> rfl

theorem may_miss_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_may_miss th p acc) = tagOutcome kayo_apply_functionOut.ret_may_miss (__kayo_fn_may_miss_fuel __k th p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [may_miss_raw_succ, may_miss_succ]

theorem may_miss_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_may_miss th p acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_may_miss __v ∧ __kayo_fn_may_miss_fuel __k th p acc = .ok __v := by
  rw [may_miss_dispatch] at __h
  cases __r : __kayo_fn_may_miss_fuel __k th p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem may_miss_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_may_miss (ε := ε) th p acc) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_may_miss_fuel __k th p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_may_miss KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, may_miss_dispatch]
  cases __kayo_fn_may_miss_fuel __k th p acc <;> rfl

theorem may_miss_request_run (__k : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_may_miss (ε := Empty) th p acc) (runFuel kayo_apply_function_step __k) = __kayo_fn_may_miss_fuel __k th p acc := by
  unfold KayoProg.run
  rw [may_miss_request_eval]
  cases __kayo_fn_may_miss_fuel __k th p acc <;> rfl


theorem member_side_zero (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) :
    __kayo_fn_member_side_fuel 0 th env x t = .timeout := rfl

theorem member_side_raw_succ (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_member_side th env x t) =
      tagOutcome kayo_apply_functionOut.ret_member_side (KayoProg.run (__kayo_body_member_side th env x t) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_member_side th env x t) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_member_side

theorem member_side_succ (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) :
    __kayo_fn_member_side_fuel (__k + 1) th env x t = KayoProg.run (__kayo_body_member_side th env x t) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_member_side_fuel
  rw [member_side_raw_succ]
  cases KayoProg.run (__kayo_body_member_side th env x t) (runFuel kayo_apply_function_step __k) <;> rfl

theorem member_side_dispatch (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_member_side th env x t) = tagOutcome kayo_apply_functionOut.ret_member_side (__kayo_fn_member_side_fuel __k th env x t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [member_side_raw_succ, member_side_succ]

theorem member_side_return_tag (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_member_side th env x t) = .ok __out) :
    ∃ __v : (Option (String × KorePattern)), __out = .ret_member_side __v ∧ __kayo_fn_member_side_fuel __k th env x t = .ok __v := by
  rw [member_side_dispatch] at __h
  cases __r : __kayo_fn_member_side_fuel __k th env x t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem member_side_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_member_side (ε := ε) th env x t) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_member_side_fuel __k th env x t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_member_side KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, member_side_dispatch]
  cases __kayo_fn_member_side_fuel __k th env x t <;> rfl

theorem member_side_request_run (__k : Nat) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_member_side (ε := Empty) th env x t) (runFuel kayo_apply_function_step __k) = __kayo_fn_member_side_fuel __k th env x t := by
  unfold KayoProg.run
  rw [member_side_request_eval]
  cases __kayo_fn_member_side_fuel __k th env x t <;> rfl


theorem missed_inside_zero (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    __kayo_fn_missed_inside_fuel 0 th p inside acc = .timeout := rfl

theorem missed_inside_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_missed_inside th p inside acc) =
      tagOutcome kayo_apply_functionOut.ret_missed_inside (KayoProg.run (__kayo_body_missed_inside th p inside acc) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_missed_inside th p inside acc) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_missed_inside

theorem missed_inside_succ (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    __kayo_fn_missed_inside_fuel (__k + 1) th p inside acc = KayoProg.run (__kayo_body_missed_inside th p inside acc) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_missed_inside_fuel
  rw [missed_inside_raw_succ]
  cases KayoProg.run (__kayo_body_missed_inside th p inside acc) (runFuel kayo_apply_function_step __k) <;> rfl

theorem missed_inside_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_missed_inside th p inside acc) = tagOutcome kayo_apply_functionOut.ret_missed_inside (__kayo_fn_missed_inside_fuel __k th p inside acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [missed_inside_raw_succ, missed_inside_succ]

theorem missed_inside_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_missed_inside th p inside acc) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_missed_inside __v ∧ __kayo_fn_missed_inside_fuel __k th p inside acc = .ok __v := by
  rw [missed_inside_dispatch] at __h
  cases __r : __kayo_fn_missed_inside_fuel __k th p inside acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem missed_inside_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    KayoProg.eval (__kayo_req_missed_inside (ε := ε) th p inside acc) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_missed_inside_fuel __k th p inside acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_missed_inside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, missed_inside_dispatch]
  cases __kayo_fn_missed_inside_fuel __k th p inside acc <;> rfl

theorem missed_inside_request_run (__k : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    KayoProg.run (__kayo_req_missed_inside (ε := Empty) th p inside acc) (runFuel kayo_apply_function_step __k) = __kayo_fn_missed_inside_fuel __k th p inside acc := by
  unfold KayoProg.run
  rw [missed_inside_request_eval]
  cases __kayo_fn_missed_inside_fuel __k th p inside acc <;> rfl


theorem norm_zero (th : Theory) (fuel : Int) (t : KorePattern) :
    __kayo_fn_norm_fuel 0 th fuel t = .timeout := rfl

theorem norm_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_norm th fuel t) =
      tagOutcome kayo_apply_functionOut.ret_norm (KayoProg.run (__kayo_body_norm th fuel t) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm th fuel t) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_norm

theorem norm_succ (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) :
    __kayo_fn_norm_fuel (__k + 1) th fuel t = KayoProg.run (__kayo_body_norm th fuel t) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_norm_fuel
  rw [norm_raw_succ]
  cases KayoProg.run (__kayo_body_norm th fuel t) (runFuel kayo_apply_function_step __k) <;> rfl

theorem norm_dispatch (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_norm th fuel t) = tagOutcome kayo_apply_functionOut.ret_norm (__kayo_fn_norm_fuel __k th fuel t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_raw_succ, norm_succ]

theorem norm_return_tag (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_norm th fuel t) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_norm __v ∧ __kayo_fn_norm_fuel __k th fuel t = .ok __v := by
  rw [norm_dispatch] at __h
  cases __r : __kayo_fn_norm_fuel __k th fuel t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem norm_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) :
    KayoProg.eval (__kayo_req_norm (ε := ε) th fuel t) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_norm_fuel __k th fuel t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_dispatch]
  cases __kayo_fn_norm_fuel __k th fuel t <;> rfl

theorem norm_request_run (__k : Nat) (th : Theory) (fuel : Int) (t : KorePattern) :
    KayoProg.run (__kayo_req_norm (ε := Empty) th fuel t) (runFuel kayo_apply_function_step __k) = __kayo_fn_norm_fuel __k th fuel t := by
  unfold KayoProg.run
  rw [norm_request_eval]
  cases __kayo_fn_norm_fuel __k th fuel t <;> rfl


theorem norm_list_zero (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    __kayo_fn_norm_list_fuel 0 th fuel xs = .timeout := rfl

theorem norm_list_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_norm_list th fuel xs) =
      tagOutcome kayo_apply_functionOut.ret_norm_list (KayoProg.run (__kayo_body_norm_list th fuel xs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_norm_list th fuel xs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_norm_list

theorem norm_list_succ (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    __kayo_fn_norm_list_fuel (__k + 1) th fuel xs = KayoProg.run (__kayo_body_norm_list th fuel xs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_norm_list_fuel
  rw [norm_list_raw_succ]
  cases KayoProg.run (__kayo_body_norm_list th fuel xs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem norm_list_dispatch (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_norm_list th fuel xs) = tagOutcome kayo_apply_functionOut.ret_norm_list (__kayo_fn_norm_list_fuel __k th fuel xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [norm_list_raw_succ, norm_list_succ]

theorem norm_list_return_tag (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_norm_list th fuel xs) = .ok __out) :
    ∃ __v : (Evs × Int), __out = .ret_norm_list __v ∧ __kayo_fn_norm_list_fuel __k th fuel xs = .ok __v := by
  rw [norm_list_dispatch] at __h
  cases __r : __kayo_fn_norm_list_fuel __k th fuel xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem norm_list_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_norm_list (ε := ε) th fuel xs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_norm_list_fuel __k th fuel xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_norm_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, norm_list_dispatch]
  cases __kayo_fn_norm_list_fuel __k th fuel xs <;> rfl

theorem norm_list_request_run (__k : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_norm_list (ε := Empty) th fuel xs) (runFuel kayo_apply_function_step __k) = __kayo_fn_norm_list_fuel __k th fuel xs := by
  unfold KayoProg.run
  rw [norm_list_request_eval]
  cases __kayo_fn_norm_list_fuel __k th fuel xs <;> rfl


theorem normal_ground_zero (th : Theory) (env : Env) (p : KorePattern) :
    __kayo_fn_normal_ground_fuel 0 th env p = .timeout := rfl

theorem normal_ground_raw_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_normal_ground th env p) =
      tagOutcome kayo_apply_functionOut.ret_normal_ground (KayoProg.run (__kayo_body_normal_ground th env p) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_normal_ground th env p) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_normal_ground

theorem normal_ground_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) :
    __kayo_fn_normal_ground_fuel (__k + 1) th env p = KayoProg.run (__kayo_body_normal_ground th env p) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_normal_ground_fuel
  rw [normal_ground_raw_succ]
  cases KayoProg.run (__kayo_body_normal_ground th env p) (runFuel kayo_apply_function_step __k) <;> rfl

theorem normal_ground_dispatch (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_normal_ground th env p) = tagOutcome kayo_apply_functionOut.ret_normal_ground (__kayo_fn_normal_ground_fuel __k th env p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [normal_ground_raw_succ, normal_ground_succ]

theorem normal_ground_return_tag (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_normal_ground th env p) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_normal_ground __v ∧ __kayo_fn_normal_ground_fuel __k th env p = .ok __v := by
  rw [normal_ground_dispatch] at __h
  cases __r : __kayo_fn_normal_ground_fuel __k th env p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem normal_ground_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) :
    KayoProg.eval (__kayo_req_normal_ground (ε := ε) th env p) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_normal_ground_fuel __k th env p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_normal_ground KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, normal_ground_dispatch]
  cases __kayo_fn_normal_ground_fuel __k th env p <;> rfl

theorem normal_ground_request_run (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) :
    KayoProg.run (__kayo_req_normal_ground (ε := Empty) th env p) (runFuel kayo_apply_function_step __k) = __kayo_fn_normal_ground_fuel __k th env p := by
  unfold KayoProg.run
  rw [normal_ground_request_eval]
  cases __kayo_fn_normal_ground_fuel __k th env p <;> rfl


theorem one_member_zero (th : Theory) (env : Env) (c : KorePattern) :
    __kayo_fn_one_member_fuel 0 th env c = .timeout := rfl

theorem one_member_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_one_member th env c) =
      tagOutcome kayo_apply_functionOut.ret_one_member (KayoProg.run (__kayo_body_one_member th env c) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_one_member th env c) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_one_member

theorem one_member_succ (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    __kayo_fn_one_member_fuel (__k + 1) th env c = KayoProg.run (__kayo_body_one_member th env c) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_one_member_fuel
  rw [one_member_raw_succ]
  cases KayoProg.run (__kayo_body_one_member th env c) (runFuel kayo_apply_function_step __k) <;> rfl

theorem one_member_dispatch (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_one_member th env c) = tagOutcome kayo_apply_functionOut.ret_one_member (__kayo_fn_one_member_fuel __k th env c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [one_member_raw_succ, one_member_succ]

theorem one_member_return_tag (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_one_member th env c) = .ok __out) :
    ∃ __v : (Option (String × KorePattern)), __out = .ret_one_member __v ∧ __kayo_fn_one_member_fuel __k th env c = .ok __v := by
  rw [one_member_dispatch] at __h
  cases __r : __kayo_fn_one_member_fuel __k th env c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem one_member_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    KayoProg.eval (__kayo_req_one_member (ε := ε) th env c) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_one_member_fuel __k th env c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_one_member KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, one_member_dispatch]
  cases __kayo_fn_one_member_fuel __k th env c <;> rfl

theorem one_member_request_run (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    KayoProg.run (__kayo_req_one_member (ε := Empty) th env c) (runFuel kayo_apply_function_step __k) = __kayo_fn_one_member_fuel __k th env c := by
  unfold KayoProg.run
  rw [one_member_request_eval]
  cases __kayo_fn_one_member_fuel __k th env c <;> rfl


theorem premise_atom_zero (th : Theory) (env : Env) (c : KorePattern) :
    __kayo_fn_premise_atom_fuel 0 th env c = .timeout := rfl

theorem premise_atom_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_premise_atom th env c) =
      tagOutcome kayo_apply_functionOut.ret_premise_atom (KayoProg.run (__kayo_body_premise_atom th env c) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_premise_atom th env c) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_premise_atom

theorem premise_atom_succ (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    __kayo_fn_premise_atom_fuel (__k + 1) th env c = KayoProg.run (__kayo_body_premise_atom th env c) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_premise_atom_fuel
  rw [premise_atom_raw_succ]
  cases KayoProg.run (__kayo_body_premise_atom th env c) (runFuel kayo_apply_function_step __k) <;> rfl

theorem premise_atom_dispatch (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_premise_atom th env c) = tagOutcome kayo_apply_functionOut.ret_premise_atom (__kayo_fn_premise_atom_fuel __k th env c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [premise_atom_raw_succ, premise_atom_succ]

theorem premise_atom_return_tag (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_premise_atom th env c) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_premise_atom __v ∧ __kayo_fn_premise_atom_fuel __k th env c = .ok __v := by
  rw [premise_atom_dispatch] at __h
  cases __r : __kayo_fn_premise_atom_fuel __k th env c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem premise_atom_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    KayoProg.eval (__kayo_req_premise_atom (ε := ε) th env c) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_premise_atom_fuel __k th env c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_premise_atom KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, premise_atom_dispatch]
  cases __kayo_fn_premise_atom_fuel __k th env c <;> rfl

theorem premise_atom_request_run (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    KayoProg.run (__kayo_req_premise_atom (ε := Empty) th env c) (runFuel kayo_apply_function_step __k) = __kayo_fn_premise_atom_fuel __k th env c := by
  unfold KayoProg.run
  rw [premise_atom_request_eval]
  cases __kayo_fn_premise_atom_fuel __k th env c <;> rfl


theorem premise_denied_zero (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_premise_denied_fuel 0 th env cs = .timeout := rfl

theorem premise_denied_raw_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_premise_denied th env cs) =
      tagOutcome kayo_apply_functionOut.ret_premise_denied (KayoProg.run (__kayo_body_premise_denied th env cs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_premise_denied th env cs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_premise_denied

theorem premise_denied_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_premise_denied_fuel (__k + 1) th env cs = KayoProg.run (__kayo_body_premise_denied th env cs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_premise_denied_fuel
  rw [premise_denied_raw_succ]
  cases KayoProg.run (__kayo_body_premise_denied th env cs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem premise_denied_dispatch (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_premise_denied th env cs) = tagOutcome kayo_apply_functionOut.ret_premise_denied (__kayo_fn_premise_denied_fuel __k th env cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [premise_denied_raw_succ, premise_denied_succ]

theorem premise_denied_return_tag (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_premise_denied th env cs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_premise_denied __v ∧ __kayo_fn_premise_denied_fuel __k th env cs = .ok __v := by
  rw [premise_denied_dispatch] at __h
  cases __r : __kayo_fn_premise_denied_fuel __k th env cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem premise_denied_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_premise_denied (ε := ε) th env cs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_premise_denied_fuel __k th env cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_premise_denied KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, premise_denied_dispatch]
  cases __kayo_fn_premise_denied_fuel __k th env cs <;> rfl

theorem premise_denied_request_run (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.run (__kayo_req_premise_denied (ε := Empty) th env cs) (runFuel kayo_apply_function_step __k) = __kayo_fn_premise_denied_fuel __k th env cs := by
  unfold KayoProg.run
  rw [premise_denied_request_eval]
  cases __kayo_fn_premise_denied_fuel __k th env cs <;> rfl


theorem premise_of_zero (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_premise_of_fuel 0 th env cs = .timeout := rfl

theorem premise_of_raw_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_premise_of th env cs) =
      tagOutcome kayo_apply_functionOut.ret_premise_of (KayoProg.run (__kayo_body_premise_of th env cs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_premise_of th env cs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_premise_of

theorem premise_of_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_premise_of_fuel (__k + 1) th env cs = KayoProg.run (__kayo_body_premise_of th env cs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_premise_of_fuel
  rw [premise_of_raw_succ]
  cases KayoProg.run (__kayo_body_premise_of th env cs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem premise_of_dispatch (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_premise_of th env cs) = tagOutcome kayo_apply_functionOut.ret_premise_of (__kayo_fn_premise_of_fuel __k th env cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [premise_of_raw_succ, premise_of_succ]

theorem premise_of_return_tag (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_premise_of th env cs) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_premise_of __v ∧ __kayo_fn_premise_of_fuel __k th env cs = .ok __v := by
  rw [premise_of_dispatch] at __h
  cases __r : __kayo_fn_premise_of_fuel __k th env cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem premise_of_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_premise_of (ε := ε) th env cs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_premise_of_fuel __k th env cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_premise_of KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, premise_of_dispatch]
  cases __kayo_fn_premise_of_fuel __k th env cs <;> rfl

theorem premise_of_request_run (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.run (__kayo_req_premise_of (ε := Empty) th env cs) (runFuel kayo_apply_function_step __k) = __kayo_fn_premise_of_fuel __k th env cs := by
  unfold KayoProg.run
  rw [premise_of_request_eval]
  cases __kayo_fn_premise_of_fuel __k th env cs <;> rfl


theorem refuted_zero (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    __kayo_fn_refuted_fuel 0 th fuel env conds = .timeout := rfl

theorem refuted_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_refuted th fuel env conds) =
      tagOutcome kayo_apply_functionOut.ret_refuted (KayoProg.run (__kayo_body_refuted th fuel env conds) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_refuted th fuel env conds) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_refuted

theorem refuted_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    __kayo_fn_refuted_fuel (__k + 1) th fuel env conds = KayoProg.run (__kayo_body_refuted th fuel env conds) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_refuted_fuel
  rw [refuted_raw_succ]
  cases KayoProg.run (__kayo_body_refuted th fuel env conds) (runFuel kayo_apply_function_step __k) <;> rfl

theorem refuted_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_refuted th fuel env conds) = tagOutcome kayo_apply_functionOut.ret_refuted (__kayo_fn_refuted_fuel __k th fuel env conds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [refuted_raw_succ, refuted_succ]

theorem refuted_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_refuted th fuel env conds) = .ok __out) :
    ∃ __v : (Bool × Int), __out = .ret_refuted __v ∧ __kayo_fn_refuted_fuel __k th fuel env conds = .ok __v := by
  rw [refuted_dispatch] at __h
  cases __r : __kayo_fn_refuted_fuel __k th fuel env conds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem refuted_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    KayoProg.eval (__kayo_req_refuted (ε := ε) th fuel env conds) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_refuted_fuel __k th fuel env conds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_refuted KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, refuted_dispatch]
  cases __kayo_fn_refuted_fuel __k th fuel env conds <;> rfl

theorem refuted_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    KayoProg.run (__kayo_req_refuted (ε := Empty) th fuel env conds) (runFuel kayo_apply_function_step __k) = __kayo_fn_refuted_fuel __k th fuel env conds := by
  unfold KayoProg.run
  rw [refuted_request_eval]
  cases __kayo_fn_refuted_fuel __k th fuel env conds <;> rfl


theorem settled_beside_zero (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) :
    __kayo_fn_settled_beside_fuel 0 th fuel eqs app e = .timeout := rfl

theorem settled_beside_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step (__k + 1) (.call_settled_beside th fuel eqs app e) =
      tagOutcome kayo_apply_functionOut.ret_settled_beside (KayoProg.run (__kayo_body_settled_beside th fuel eqs app e) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settled_beside th fuel eqs app e) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_settled_beside

theorem settled_beside_succ (__k : Nat) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) :
    __kayo_fn_settled_beside_fuel (__k + 1) th fuel eqs app e = KayoProg.run (__kayo_body_settled_beside th fuel eqs app e) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_settled_beside_fuel
  rw [settled_beside_raw_succ]
  cases KayoProg.run (__kayo_body_settled_beside th fuel eqs app e) (runFuel kayo_apply_function_step __k) <;> rfl

theorem settled_beside_dispatch (__k : Nat) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step __k (.call_settled_beside th fuel eqs app e) = tagOutcome kayo_apply_functionOut.ret_settled_beside (__kayo_fn_settled_beside_fuel __k th fuel eqs app e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settled_beside_raw_succ, settled_beside_succ]

theorem settled_beside_return_tag (__k : Nat) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_settled_beside th fuel eqs app e) = .ok __out) :
    ∃ __v : (Option KorePattern), __out = .ret_settled_beside __v ∧ __kayo_fn_settled_beside_fuel __k th fuel eqs app e = .ok __v := by
  rw [settled_beside_dispatch] at __h
  cases __r : __kayo_fn_settled_beside_fuel __k th fuel eqs app e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settled_beside_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) :
    KayoProg.eval (__kayo_req_settled_beside (ε := ε) th fuel eqs app e) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_settled_beside_fuel __k th fuel eqs app e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settled_beside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settled_beside_dispatch]
  cases __kayo_fn_settled_beside_fuel __k th fuel eqs app e <;> rfl

theorem settled_beside_request_run (__k : Nat) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) :
    KayoProg.run (__kayo_req_settled_beside (ε := Empty) th fuel eqs app e) (runFuel kayo_apply_function_step __k) = __kayo_fn_settled_beside_fuel __k th fuel eqs app e := by
  unfold KayoProg.run
  rw [settled_beside_request_eval]
  cases __kayo_fn_settled_beside_fuel __k th fuel eqs app e <;> rfl


theorem solve_zero (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    __kayo_fn_solve_fuel 0 th fuel env keys cs = .timeout := rfl

theorem solve_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_solve th fuel env keys cs) =
      tagOutcome kayo_apply_functionOut.ret_solve (KayoProg.run (__kayo_body_solve th fuel env keys cs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve th fuel env keys cs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_solve

theorem solve_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    __kayo_fn_solve_fuel (__k + 1) th fuel env keys cs = KayoProg.run (__kayo_body_solve th fuel env keys cs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_solve_fuel
  rw [solve_raw_succ]
  cases KayoProg.run (__kayo_body_solve th fuel env keys cs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem solve_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_solve th fuel env keys cs) = tagOutcome kayo_apply_functionOut.ret_solve (__kayo_fn_solve_fuel __k th fuel env keys cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_raw_succ, solve_succ]

theorem solve_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_solve th fuel env keys cs) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_solve __v ∧ __kayo_fn_solve_fuel __k th fuel env keys cs = .ok __v := by
  rw [solve_dispatch] at __h
  cases __r : __kayo_fn_solve_fuel __k th fuel env keys cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_solve (ε := ε) th fuel env keys cs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_solve_fuel __k th fuel env keys cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_dispatch]
  cases __kayo_fn_solve_fuel __k th fuel env keys cs <;> rfl

theorem solve_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    KayoProg.run (__kayo_req_solve (ε := Empty) th fuel env keys cs) (runFuel kayo_apply_function_step __k) = __kayo_fn_solve_fuel __k th fuel env keys cs := by
  unfold KayoProg.run
  rw [solve_request_eval]
  cases __kayo_fn_solve_fuel __k th fuel env keys cs <;> rfl


theorem solve_split_zero (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    __kayo_fn_solve_split_fuel 0 th fuel env keys cs = .timeout := rfl

theorem solve_split_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_solve_split th fuel env keys cs) =
      tagOutcome kayo_apply_functionOut.ret_solve_split (KayoProg.run (__kayo_body_solve_split th fuel env keys cs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve_split th fuel env keys cs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_solve_split

theorem solve_split_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    __kayo_fn_solve_split_fuel (__k + 1) th fuel env keys cs = KayoProg.run (__kayo_body_solve_split th fuel env keys cs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_solve_split_fuel
  rw [solve_split_raw_succ]
  cases KayoProg.run (__kayo_body_solve_split th fuel env keys cs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem solve_split_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_solve_split th fuel env keys cs) = tagOutcome kayo_apply_functionOut.ret_solve_split (__kayo_fn_solve_split_fuel __k th fuel env keys cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_split_raw_succ, solve_split_succ]

theorem solve_split_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_solve_split th fuel env keys cs) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_solve_split __v ∧ __kayo_fn_solve_split_fuel __k th fuel env keys cs = .ok __v := by
  rw [solve_split_dispatch] at __h
  cases __r : __kayo_fn_solve_split_fuel __k th fuel env keys cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_split_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_solve_split (ε := ε) th fuel env keys cs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_solve_split_fuel __k th fuel env keys cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve_split KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_split_dispatch]
  cases __kayo_fn_solve_split_fuel __k th fuel env keys cs <;> rfl

theorem solve_split_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    KayoProg.run (__kayo_req_solve_split (ε := Empty) th fuel env keys cs) (runFuel kayo_apply_function_step __k) = __kayo_fn_solve_split_fuel __k th fuel env keys cs := by
  unfold KayoProg.run
  rw [solve_split_request_eval]
  cases __kayo_fn_solve_split_fuel __k th fuel env keys cs <;> rfl


theorem solve_witness_zero (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    __kayo_fn_solve_witness_fuel 0 th fuel env keys cs = .timeout := rfl

theorem solve_witness_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_solve_witness th fuel env keys cs) =
      tagOutcome kayo_apply_functionOut.ret_solve_witness (KayoProg.run (__kayo_body_solve_witness th fuel env keys cs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve_witness th fuel env keys cs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_solve_witness

theorem solve_witness_succ (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    __kayo_fn_solve_witness_fuel (__k + 1) th fuel env keys cs = KayoProg.run (__kayo_body_solve_witness th fuel env keys cs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_solve_witness_fuel
  rw [solve_witness_raw_succ]
  cases KayoProg.run (__kayo_body_solve_witness th fuel env keys cs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem solve_witness_dispatch (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_solve_witness th fuel env keys cs) = tagOutcome kayo_apply_functionOut.ret_solve_witness (__kayo_fn_solve_witness_fuel __k th fuel env keys cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_witness_raw_succ, solve_witness_succ]

theorem solve_witness_return_tag (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_solve_witness th fuel env keys cs) = .ok __out) :
    ∃ __v : (Truth × Int), __out = .ret_solve_witness __v ∧ __kayo_fn_solve_witness_fuel __k th fuel env keys cs = .ok __v := by
  rw [solve_witness_dispatch] at __h
  cases __r : __kayo_fn_solve_witness_fuel __k th fuel env keys cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_witness_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_solve_witness (ε := ε) th fuel env keys cs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_solve_witness_fuel __k th fuel env keys cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve_witness KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_witness_dispatch]
  cases __kayo_fn_solve_witness_fuel __k th fuel env keys cs <;> rfl

theorem solve_witness_request_run (__k : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    KayoProg.run (__kayo_req_solve_witness (ε := Empty) th fuel env keys cs) (runFuel kayo_apply_function_step __k) = __kayo_fn_solve_witness_fuel __k th fuel env keys cs := by
  unfold KayoProg.run
  rw [solve_witness_request_eval]
  cases __kayo_fn_solve_witness_fuel __k th fuel env keys cs <;> rfl


theorem told_by_assumption_zero (th : Theory) (env : Env) (c : KorePattern) :
    __kayo_fn_told_by_assumption_fuel 0 th env c = .timeout := rfl

theorem told_by_assumption_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_told_by_assumption th env c) =
      tagOutcome kayo_apply_functionOut.ret_told_by_assumption (KayoProg.run (__kayo_body_told_by_assumption th env c) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_told_by_assumption th env c) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_told_by_assumption

theorem told_by_assumption_succ (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    __kayo_fn_told_by_assumption_fuel (__k + 1) th env c = KayoProg.run (__kayo_body_told_by_assumption th env c) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_told_by_assumption_fuel
  rw [told_by_assumption_raw_succ]
  cases KayoProg.run (__kayo_body_told_by_assumption th env c) (runFuel kayo_apply_function_step __k) <;> rfl

theorem told_by_assumption_dispatch (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_told_by_assumption th env c) = tagOutcome kayo_apply_functionOut.ret_told_by_assumption (__kayo_fn_told_by_assumption_fuel __k th env c) := by
  cases __k with
  | zero => rfl
  | succ k => rw [told_by_assumption_raw_succ, told_by_assumption_succ]

theorem told_by_assumption_return_tag (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_told_by_assumption th env c) = .ok __out) :
    ∃ __v : (Option Bool), __out = .ret_told_by_assumption __v ∧ __kayo_fn_told_by_assumption_fuel __k th env c = .ok __v := by
  rw [told_by_assumption_dispatch] at __h
  cases __r : __kayo_fn_told_by_assumption_fuel __k th env c <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem told_by_assumption_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    KayoProg.eval (__kayo_req_told_by_assumption (ε := ε) th env c) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_told_by_assumption_fuel __k th env c with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_told_by_assumption KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, told_by_assumption_dispatch]
  cases __kayo_fn_told_by_assumption_fuel __k th env c <;> rfl

theorem told_by_assumption_request_run (__k : Nat) (th : Theory) (env : Env) (c : KorePattern) :
    KayoProg.run (__kayo_req_told_by_assumption (ε := Empty) th env c) (runFuel kayo_apply_function_step __k) = __kayo_fn_told_by_assumption_fuel __k th env c := by
  unfold KayoProg.run
  rw [told_by_assumption_request_eval]
  cases __kayo_fn_told_by_assumption_fuel __k th env c <;> rfl


theorem tried_eqn_zero (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    __kayo_fn_tried_eqn_fuel 0 th fuel app e = .timeout := rfl

theorem tried_eqn_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step (__k + 1) (.call_tried_eqn th fuel app e) =
      tagOutcome kayo_apply_functionOut.ret_tried_eqn (KayoProg.run (__kayo_body_tried_eqn th fuel app e) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tried_eqn th fuel app e) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_tried_eqn

theorem tried_eqn_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    __kayo_fn_tried_eqn_fuel (__k + 1) th fuel app e = KayoProg.run (__kayo_body_tried_eqn th fuel app e) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_tried_eqn_fuel
  rw [tried_eqn_raw_succ]
  cases KayoProg.run (__kayo_body_tried_eqn th fuel app e) (runFuel kayo_apply_function_step __k) <;> rfl

theorem tried_eqn_dispatch (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step __k (.call_tried_eqn th fuel app e) = tagOutcome kayo_apply_functionOut.ret_tried_eqn (__kayo_fn_tried_eqn_fuel __k th fuel app e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tried_eqn_raw_succ, tried_eqn_succ]

theorem tried_eqn_return_tag (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_tried_eqn th fuel app e) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_tried_eqn __v ∧ __kayo_fn_tried_eqn_fuel __k th fuel app e = .ok __v := by
  rw [tried_eqn_dispatch] at __h
  cases __r : __kayo_fn_tried_eqn_fuel __k th fuel app e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tried_eqn_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    KayoProg.eval (__kayo_req_tried_eqn (ε := ε) th fuel app e) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_tried_eqn_fuel __k th fuel app e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tried_eqn KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tried_eqn_dispatch]
  cases __kayo_fn_tried_eqn_fuel __k th fuel app e <;> rfl

theorem tried_eqn_request_run (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    KayoProg.run (__kayo_req_tried_eqn (ε := Empty) th fuel app e) (runFuel kayo_apply_function_step __k) = __kayo_fn_tried_eqn_fuel __k th fuel app e := by
  unfold KayoProg.run
  rw [tried_eqn_request_eval]
  cases __kayo_fn_tried_eqn_fuel __k th fuel app e <;> rfl


theorem try_eqn_zero (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    __kayo_fn_try_eqn_fuel 0 th fuel app e = .timeout := rfl

theorem try_eqn_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step (__k + 1) (.call_try_eqn th fuel app e) =
      tagOutcome kayo_apply_functionOut.ret_try_eqn (KayoProg.run (__kayo_body_try_eqn th fuel app e) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_eqn th fuel app e) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_try_eqn

theorem try_eqn_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    __kayo_fn_try_eqn_fuel (__k + 1) th fuel app e = KayoProg.run (__kayo_body_try_eqn th fuel app e) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_try_eqn_fuel
  rw [try_eqn_raw_succ]
  cases KayoProg.run (__kayo_body_try_eqn th fuel app e) (runFuel kayo_apply_function_step __k) <;> rfl

theorem try_eqn_dispatch (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step __k (.call_try_eqn th fuel app e) = tagOutcome kayo_apply_functionOut.ret_try_eqn (__kayo_fn_try_eqn_fuel __k th fuel app e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_eqn_raw_succ, try_eqn_succ]

theorem try_eqn_return_tag (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_try_eqn th fuel app e) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_try_eqn __v ∧ __kayo_fn_try_eqn_fuel __k th fuel app e = .ok __v := by
  rw [try_eqn_dispatch] at __h
  cases __r : __kayo_fn_try_eqn_fuel __k th fuel app e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_eqn_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    KayoProg.eval (__kayo_req_try_eqn (ε := ε) th fuel app e) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_try_eqn_fuel __k th fuel app e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_eqn KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_eqn_dispatch]
  cases __kayo_fn_try_eqn_fuel __k th fuel app e <;> rfl

theorem try_eqn_request_run (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    KayoProg.run (__kayo_req_try_eqn (ε := Empty) th fuel app e) (runFuel kayo_apply_function_step __k) = __kayo_fn_try_eqn_fuel __k th fuel app e := by
  unfold KayoProg.run
  rw [try_eqn_request_eval]
  cases __kayo_fn_try_eqn_fuel __k th fuel app e <;> rfl


theorem turned_eqn_zero (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    __kayo_fn_turned_eqn_fuel 0 th fuel app e = .timeout := rfl

theorem turned_eqn_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step (__k + 1) (.call_turned_eqn th fuel app e) =
      tagOutcome kayo_apply_functionOut.ret_turned_eqn (KayoProg.run (__kayo_body_turned_eqn th fuel app e) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_turned_eqn th fuel app e) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_turned_eqn

theorem turned_eqn_succ (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    __kayo_fn_turned_eqn_fuel (__k + 1) th fuel app e = KayoProg.run (__kayo_body_turned_eqn th fuel app e) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_turned_eqn_fuel
  rw [turned_eqn_raw_succ]
  cases KayoProg.run (__kayo_body_turned_eqn th fuel app e) (runFuel kayo_apply_function_step __k) <;> rfl

theorem turned_eqn_dispatch (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    runFuel kayo_apply_function_step __k (.call_turned_eqn th fuel app e) = tagOutcome kayo_apply_functionOut.ret_turned_eqn (__kayo_fn_turned_eqn_fuel __k th fuel app e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [turned_eqn_raw_succ, turned_eqn_succ]

theorem turned_eqn_return_tag (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_turned_eqn th fuel app e) = .ok __out) :
    ∃ __v : (Fire × Int), __out = .ret_turned_eqn __v ∧ __kayo_fn_turned_eqn_fuel __k th fuel app e = .ok __v := by
  rw [turned_eqn_dispatch] at __h
  cases __r : __kayo_fn_turned_eqn_fuel __k th fuel app e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem turned_eqn_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    KayoProg.eval (__kayo_req_turned_eqn (ε := ε) th fuel app e) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_turned_eqn_fuel __k th fuel app e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_turned_eqn KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, turned_eqn_dispatch]
  cases __kayo_fn_turned_eqn_fuel __k th fuel app e <;> rfl

theorem turned_eqn_request_run (__k : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    KayoProg.run (__kayo_req_turned_eqn (ε := Empty) th fuel app e) (runFuel kayo_apply_function_step __k) = __kayo_fn_turned_eqn_fuel __k th fuel app e := by
  unfold KayoProg.run
  rw [turned_eqn_request_eval]
  cases __kayo_fn_turned_eqn_fuel __k th fuel app e <;> rfl


theorem undecided_conds_zero (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_undecided_conds_fuel 0 th env cs = .timeout := rfl

theorem undecided_conds_raw_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_undecided_conds th env cs) =
      tagOutcome kayo_apply_functionOut.ret_undecided_conds (KayoProg.run (__kayo_body_undecided_conds th env cs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_undecided_conds th env cs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_undecided_conds

theorem undecided_conds_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_undecided_conds_fuel (__k + 1) th env cs = KayoProg.run (__kayo_body_undecided_conds th env cs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_undecided_conds_fuel
  rw [undecided_conds_raw_succ]
  cases KayoProg.run (__kayo_body_undecided_conds th env cs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem undecided_conds_dispatch (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_undecided_conds th env cs) = tagOutcome kayo_apply_functionOut.ret_undecided_conds (__kayo_fn_undecided_conds_fuel __k th env cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [undecided_conds_raw_succ, undecided_conds_succ]

theorem undecided_conds_return_tag (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_undecided_conds th env cs) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_undecided_conds __v ∧ __kayo_fn_undecided_conds_fuel __k th env cs = .ok __v := by
  rw [undecided_conds_dispatch] at __h
  cases __r : __kayo_fn_undecided_conds_fuel __k th env cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem undecided_conds_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_undecided_conds (ε := ε) th env cs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_undecided_conds_fuel __k th env cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_undecided_conds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, undecided_conds_dispatch]
  cases __kayo_fn_undecided_conds_fuel __k th env cs <;> rfl

theorem undecided_conds_request_run (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.run (__kayo_req_undecided_conds (ε := Empty) th env cs) (runFuel kayo_apply_function_step __k) = __kayo_fn_undecided_conds_fuel __k th env cs := by
  unfold KayoProg.run
  rw [undecided_conds_request_eval]
  cases __kayo_fn_undecided_conds_fuel __k th env cs <;> rfl


theorem valued_by_equation_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_valued_by_equation_fuel 0 th p = .timeout := rfl

theorem valued_by_equation_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_valued_by_equation th p) =
      tagOutcome kayo_apply_functionOut.ret_valued_by_equation (KayoProg.run (__kayo_body_valued_by_equation th p) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_valued_by_equation th p) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_valued_by_equation

theorem valued_by_equation_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_valued_by_equation_fuel (__k + 1) th p = KayoProg.run (__kayo_body_valued_by_equation th p) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_valued_by_equation_fuel
  rw [valued_by_equation_raw_succ]
  cases KayoProg.run (__kayo_body_valued_by_equation th p) (runFuel kayo_apply_function_step __k) <;> rfl

theorem valued_by_equation_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_valued_by_equation th p) = tagOutcome kayo_apply_functionOut.ret_valued_by_equation (__kayo_fn_valued_by_equation_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [valued_by_equation_raw_succ, valued_by_equation_succ]

theorem valued_by_equation_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_valued_by_equation th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_valued_by_equation __v ∧ __kayo_fn_valued_by_equation_fuel __k th p = .ok __v := by
  rw [valued_by_equation_dispatch] at __h
  cases __r : __kayo_fn_valued_by_equation_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem valued_by_equation_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_valued_by_equation (ε := ε) th p) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_valued_by_equation_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_valued_by_equation KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, valued_by_equation_dispatch]
  cases __kayo_fn_valued_by_equation_fuel __k th p <;> rfl

theorem valued_by_equation_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_valued_by_equation (ε := Empty) th p) (runFuel kayo_apply_function_step __k) = __kayo_fn_valued_by_equation_fuel __k th p := by
  unfold KayoProg.run
  rw [valued_by_equation_request_eval]
  cases __kayo_fn_valued_by_equation_fuel __k th p <;> rfl


theorem with_members_zero (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_with_members_fuel 0 th env cs = .timeout := rfl

theorem with_members_raw_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step (__k + 1) (.call_with_members th env cs) =
      tagOutcome kayo_apply_functionOut.ret_with_members (KayoProg.run (__kayo_body_with_members th env cs) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_with_members th env cs) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_with_members

theorem with_members_succ (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    __kayo_fn_with_members_fuel (__k + 1) th env cs = KayoProg.run (__kayo_body_with_members th env cs) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_with_members_fuel
  rw [with_members_raw_succ]
  cases KayoProg.run (__kayo_body_with_members th env cs) (runFuel kayo_apply_function_step __k) <;> rfl

theorem with_members_dispatch (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    runFuel kayo_apply_function_step __k (.call_with_members th env cs) = tagOutcome kayo_apply_functionOut.ret_with_members (__kayo_fn_with_members_fuel __k th env cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [with_members_raw_succ, with_members_succ]

theorem with_members_return_tag (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_with_members th env cs) = .ok __out) :
    ∃ __v : Env, __out = .ret_with_members __v ∧ __kayo_fn_with_members_fuel __k th env cs = .ok __v := by
  rw [with_members_dispatch] at __h
  cases __r : __kayo_fn_with_members_fuel __k th env cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem with_members_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_with_members (ε := ε) th env cs) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_with_members_fuel __k th env cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_with_members KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, with_members_dispatch]
  cases __kayo_fn_with_members_fuel __k th env cs <;> rfl

theorem with_members_request_run (__k : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    KayoProg.run (__kayo_req_with_members (ε := Empty) th env cs) (runFuel kayo_apply_function_step __k) = __kayo_fn_with_members_fuel __k th env cs := by
  unfold KayoProg.run
  rw [with_members_request_eval]
  cases __kayo_fn_with_members_fuel __k th env cs <;> rfl


theorem written_agrees_zero (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) :
    __kayo_fn_written_agrees_fuel 0 th fuel f app v = .timeout := rfl

theorem written_agrees_raw_succ (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) :
    runFuel kayo_apply_function_step (__k + 1) (.call_written_agrees th fuel f app v) =
      tagOutcome kayo_apply_functionOut.ret_written_agrees (KayoProg.run (__kayo_body_written_agrees th fuel f app v) (runFuel kayo_apply_function_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_written_agrees th fuel f app v) (runFuel kayo_apply_function_step __k) kayo_apply_functionOut.ret_written_agrees

theorem written_agrees_succ (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) :
    __kayo_fn_written_agrees_fuel (__k + 1) th fuel f app v = KayoProg.run (__kayo_body_written_agrees th fuel f app v) (runFuel kayo_apply_function_step __k) := by
  unfold __kayo_fn_written_agrees_fuel
  rw [written_agrees_raw_succ]
  cases KayoProg.run (__kayo_body_written_agrees th fuel f app v) (runFuel kayo_apply_function_step __k) <;> rfl

theorem written_agrees_dispatch (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) :
    runFuel kayo_apply_function_step __k (.call_written_agrees th fuel f app v) = tagOutcome kayo_apply_functionOut.ret_written_agrees (__kayo_fn_written_agrees_fuel __k th fuel f app v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [written_agrees_raw_succ, written_agrees_succ]

theorem written_agrees_return_tag (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) (__out : kayo_apply_functionOut)
    (__h : runFuel kayo_apply_function_step __k (.call_written_agrees th fuel f app v) = .ok __out) :
    ∃ __v : (Ev × Int), __out = .ret_written_agrees __v ∧ __kayo_fn_written_agrees_fuel __k th fuel f app v = .ok __v := by
  rw [written_agrees_dispatch] at __h
  cases __r : __kayo_fn_written_agrees_fuel __k th fuel f app v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem written_agrees_request_eval {ε : Type} (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) :
    KayoProg.eval (__kayo_req_written_agrees (ε := ε) th fuel f app v) (runFuel kayo_apply_function_step __k) =
      match __kayo_fn_written_agrees_fuel __k th fuel f app v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_written_agrees KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, written_agrees_dispatch]
  cases __kayo_fn_written_agrees_fuel __k th fuel f app v <;> rfl

theorem written_agrees_request_run (__k : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) :
    KayoProg.run (__kayo_req_written_agrees (ε := Empty) th fuel f app v) (runFuel kayo_apply_function_step __k) = __kayo_fn_written_agrees_fuel __k th fuel f app v := by
  unfold KayoProg.run
  rw [written_agrees_request_eval]
  cases __kayo_fn_written_agrees_fuel __k th fuel f app v <;> rfl


end KayoSpec
