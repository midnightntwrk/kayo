module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem dispatch_read_zero (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) :
    __kayo_fn_dispatch_read_fuel 0 th key g gs gargs = .timeout := rfl

theorem dispatch_read_raw_succ (__k : Nat) (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) :
    runFuel kayo_dispatch_read_step (__k + 1) (.call_dispatch_read th key g gs gargs) =
      tagOutcome kayo_dispatch_readOut.ret_dispatch_read (KayoProg.run (__kayo_body_dispatch_read th key g gs gargs) (runFuel kayo_dispatch_read_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_dispatch_read th key g gs gargs) (runFuel kayo_dispatch_read_step __k) kayo_dispatch_readOut.ret_dispatch_read

theorem dispatch_read_succ (__k : Nat) (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) :
    __kayo_fn_dispatch_read_fuel (__k + 1) th key g gs gargs = KayoProg.run (__kayo_body_dispatch_read th key g gs gargs) (runFuel kayo_dispatch_read_step __k) := by
  unfold __kayo_fn_dispatch_read_fuel
  rw [dispatch_read_raw_succ]
  cases KayoProg.run (__kayo_body_dispatch_read th key g gs gargs) (runFuel kayo_dispatch_read_step __k) <;> rfl

theorem dispatch_read_dispatch (__k : Nat) (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) :
    runFuel kayo_dispatch_read_step __k (.call_dispatch_read th key g gs gargs) = tagOutcome kayo_dispatch_readOut.ret_dispatch_read (__kayo_fn_dispatch_read_fuel __k th key g gs gargs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [dispatch_read_raw_succ, dispatch_read_succ]

theorem dispatch_read_return_tag (__k : Nat) (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) (__out : kayo_dispatch_readOut)
    (__h : runFuel kayo_dispatch_read_step __k (.call_dispatch_read th key g gs gargs) = .ok __out) :
    ∃ __v : HookOut, __out = .ret_dispatch_read __v ∧ __kayo_fn_dispatch_read_fuel __k th key g gs gargs = .ok __v := by
  rw [dispatch_read_dispatch] at __h
  cases __r : __kayo_fn_dispatch_read_fuel __k th key g gs gargs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem dispatch_read_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_dispatch_read (ε := ε) th key g gs gargs) (runFuel kayo_dispatch_read_step __k) =
      match __kayo_fn_dispatch_read_fuel __k th key g gs gargs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_dispatch_read KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, dispatch_read_dispatch]
  cases __kayo_fn_dispatch_read_fuel __k th key g gs gargs <;> rfl

theorem dispatch_read_request_run (__k : Nat) (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) :
    KayoProg.run (__kayo_req_dispatch_read (ε := Empty) th key g gs gargs) (runFuel kayo_dispatch_read_step __k) = __kayo_fn_dispatch_read_fuel __k th key g gs gargs := by
  unfold KayoProg.run
  rw [dispatch_read_request_eval]
  cases __kayo_fn_dispatch_read_fuel __k th key g gs gargs <;> rfl


theorem settles_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_settles_fuel 0 th p = .timeout := rfl

theorem settles_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_settles_step (__k + 1) (.call_settles th p) =
      tagOutcome kayo_settlesOut.ret_settles (KayoProg.run (__kayo_body_settles th p) (runFuel kayo_settles_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settles th p) (runFuel kayo_settles_step __k) kayo_settlesOut.ret_settles

theorem settles_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_settles_fuel (__k + 1) th p = KayoProg.run (__kayo_body_settles th p) (runFuel kayo_settles_step __k) := by
  unfold __kayo_fn_settles_fuel
  rw [settles_raw_succ]
  cases KayoProg.run (__kayo_body_settles th p) (runFuel kayo_settles_step __k) <;> rfl

theorem settles_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_settles_step __k (.call_settles th p) = tagOutcome kayo_settlesOut.ret_settles (__kayo_fn_settles_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settles_raw_succ, settles_succ]

theorem settles_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_settlesOut)
    (__h : runFuel kayo_settles_step __k (.call_settles th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_settles __v ∧ __kayo_fn_settles_fuel __k th p = .ok __v := by
  rw [settles_dispatch] at __h
  cases __r : __kayo_fn_settles_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settles_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_settles (ε := ε) th p) (runFuel kayo_settles_step __k) =
      match __kayo_fn_settles_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settles KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settles_dispatch]
  cases __kayo_fn_settles_fuel __k th p <;> rfl

theorem settles_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_settles (ε := Empty) th p) (runFuel kayo_settles_step __k) = __kayo_fn_settles_fuel __k th p := by
  unfold KayoProg.run
  rw [settles_request_eval]
  cases __kayo_fn_settles_fuel __k th p <;> rfl


theorem injective_pat_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_injective_pat_fuel 0 th p = .timeout := rfl

theorem injective_pat_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_injective_pat_step (__k + 1) (.call_injective_pat th p) =
      tagOutcome kayo_injective_patOut.ret_injective_pat (KayoProg.run (__kayo_body_injective_pat th p) (runFuel kayo_injective_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_injective_pat th p) (runFuel kayo_injective_pat_step __k) kayo_injective_patOut.ret_injective_pat

theorem injective_pat_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_injective_pat_fuel (__k + 1) th p = KayoProg.run (__kayo_body_injective_pat th p) (runFuel kayo_injective_pat_step __k) := by
  unfold __kayo_fn_injective_pat_fuel
  rw [injective_pat_raw_succ]
  cases KayoProg.run (__kayo_body_injective_pat th p) (runFuel kayo_injective_pat_step __k) <;> rfl

theorem injective_pat_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_injective_pat_step __k (.call_injective_pat th p) = tagOutcome kayo_injective_patOut.ret_injective_pat (__kayo_fn_injective_pat_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [injective_pat_raw_succ, injective_pat_succ]

theorem injective_pat_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_injective_patOut)
    (__h : runFuel kayo_injective_pat_step __k (.call_injective_pat th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_injective_pat __v ∧ __kayo_fn_injective_pat_fuel __k th p = .ok __v := by
  rw [injective_pat_dispatch] at __h
  cases __r : __kayo_fn_injective_pat_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem injective_pat_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_injective_pat (ε := ε) th p) (runFuel kayo_injective_pat_step __k) =
      match __kayo_fn_injective_pat_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_injective_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, injective_pat_dispatch]
  cases __kayo_fn_injective_pat_fuel __k th p <;> rfl

theorem injective_pat_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_injective_pat (ε := Empty) th p) (runFuel kayo_injective_pat_step __k) = __kayo_fn_injective_pat_fuel __k th p := by
  unfold KayoProg.run
  rw [injective_pat_request_eval]
  cases __kayo_fn_injective_pat_fuel __k th p <;> rfl


end KayoSpec
