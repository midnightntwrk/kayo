module
public import Spec.Hooks

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_format_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_format_fuel 0 th p = .timeout := rfl

theorem holds_format_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_format_step (__k + 1) (.call_holds_format th p) =
      tagOutcome kayo_holds_formatOut.ret_holds_format (KayoProg.run (__kayo_body_holds_format th p) (runFuel kayo_holds_format_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_format th p) (runFuel kayo_holds_format_step __k) kayo_holds_formatOut.ret_holds_format

theorem holds_format_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_holds_format_fuel (__k + 1) th p = KayoProg.run (__kayo_body_holds_format th p) (runFuel kayo_holds_format_step __k) := by
  unfold __kayo_fn_holds_format_fuel
  rw [holds_format_raw_succ]
  cases KayoProg.run (__kayo_body_holds_format th p) (runFuel kayo_holds_format_step __k) <;> rfl

theorem holds_format_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_holds_format_step __k (.call_holds_format th p) = tagOutcome kayo_holds_formatOut.ret_holds_format (__kayo_fn_holds_format_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_format_raw_succ, holds_format_succ]

theorem holds_format_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_holds_formatOut)
    (__h : runFuel kayo_holds_format_step __k (.call_holds_format th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_format __v ∧ __kayo_fn_holds_format_fuel __k th p = .ok __v := by
  rw [holds_format_dispatch] at __h
  cases __r : __kayo_fn_holds_format_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_format_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_format (ε := ε) th p) (runFuel kayo_holds_format_step __k) =
      match __kayo_fn_holds_format_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_format KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_format_dispatch]
  cases __kayo_fn_holds_format_fuel __k th p <;> rfl

theorem holds_format_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_format (ε := Empty) th p) (runFuel kayo_holds_format_step __k) = __kayo_fn_holds_format_fuel __k th p := by
  unfold KayoProg.run
  rw [holds_format_request_eval]
  cases __kayo_fn_holds_format_fuel __k th p <;> rfl


theorem dispatch_zero (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    __kayo_fn_dispatch_fuel 0 th key f ss args = .timeout := rfl

theorem dispatch_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    runFuel kayo_dispatch_step (__k + 1) (.call_dispatch th key f ss args) =
      tagOutcome kayo_dispatchOut.ret_dispatch (KayoProg.run (__kayo_body_dispatch th key f ss args) (runFuel kayo_dispatch_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_dispatch th key f ss args) (runFuel kayo_dispatch_step __k) kayo_dispatchOut.ret_dispatch

theorem dispatch_succ (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    __kayo_fn_dispatch_fuel (__k + 1) th key f ss args = KayoProg.run (__kayo_body_dispatch th key f ss args) (runFuel kayo_dispatch_step __k) := by
  unfold __kayo_fn_dispatch_fuel
  rw [dispatch_raw_succ]
  cases KayoProg.run (__kayo_body_dispatch th key f ss args) (runFuel kayo_dispatch_step __k) <;> rfl

theorem dispatch_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    runFuel kayo_dispatch_step __k (.call_dispatch th key f ss args) = tagOutcome kayo_dispatchOut.ret_dispatch (__kayo_fn_dispatch_fuel __k th key f ss args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [dispatch_raw_succ, dispatch_succ]

theorem dispatch_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (__out : kayo_dispatchOut)
    (__h : runFuel kayo_dispatch_step __k (.call_dispatch th key f ss args) = .ok __out) :
    ∃ __v : HookOut, __out = .ret_dispatch __v ∧ __kayo_fn_dispatch_fuel __k th key f ss args = .ok __v := by
  rw [dispatch_dispatch] at __h
  cases __r : __kayo_fn_dispatch_fuel __k th key f ss args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem dispatch_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_dispatch (ε := ε) th key f ss args) (runFuel kayo_dispatch_step __k) =
      match __kayo_fn_dispatch_fuel __k th key f ss args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_dispatch KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, dispatch_dispatch]
  cases __kayo_fn_dispatch_fuel __k th key f ss args <;> rfl

theorem dispatch_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_dispatch (ε := Empty) th key f ss args) (runFuel kayo_dispatch_step __k) = __kayo_fn_dispatch_fuel __k th key f ss args := by
  unfold KayoProg.run
  rw [dispatch_request_eval]
  cases __kayo_fn_dispatch_fuel __k th key f ss args <;> rfl


theorem held_arg_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_held_arg_fuel 0 th p = .timeout := rfl

theorem held_arg_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_dispatch_step (__k + 1) (.call_held_arg th p) =
      tagOutcome kayo_dispatchOut.ret_held_arg (KayoProg.run (__kayo_body_held_arg th p) (runFuel kayo_dispatch_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_held_arg th p) (runFuel kayo_dispatch_step __k) kayo_dispatchOut.ret_held_arg

theorem held_arg_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_held_arg_fuel (__k + 1) th p = KayoProg.run (__kayo_body_held_arg th p) (runFuel kayo_dispatch_step __k) := by
  unfold __kayo_fn_held_arg_fuel
  rw [held_arg_raw_succ]
  cases KayoProg.run (__kayo_body_held_arg th p) (runFuel kayo_dispatch_step __k) <;> rfl

theorem held_arg_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_dispatch_step __k (.call_held_arg th p) = tagOutcome kayo_dispatchOut.ret_held_arg (__kayo_fn_held_arg_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [held_arg_raw_succ, held_arg_succ]

theorem held_arg_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_dispatchOut)
    (__h : runFuel kayo_dispatch_step __k (.call_held_arg th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_held_arg __v ∧ __kayo_fn_held_arg_fuel __k th p = .ok __v := by
  rw [held_arg_dispatch] at __h
  cases __r : __kayo_fn_held_arg_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem held_arg_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_held_arg (ε := ε) th p) (runFuel kayo_dispatch_step __k) =
      match __kayo_fn_held_arg_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_held_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, held_arg_dispatch]
  cases __kayo_fn_held_arg_fuel __k th p <;> rfl

theorem held_arg_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_held_arg (ε := Empty) th p) (runFuel kayo_dispatch_step __k) = __kayo_fn_held_arg_fuel __k th p := by
  unfold KayoProg.run
  rw [held_arg_request_eval]
  cases __kayo_fn_held_arg_fuel __k th p <;> rfl


theorem unnamed_here_zero (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) :
    __kayo_fn_unnamed_here_fuel 0 th key f ss args out = .timeout := rfl

theorem unnamed_here_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) :
    runFuel kayo_dispatch_step (__k + 1) (.call_unnamed_here th key f ss args out) =
      tagOutcome kayo_dispatchOut.ret_unnamed_here (KayoProg.run (__kayo_body_unnamed_here th key f ss args out) (runFuel kayo_dispatch_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unnamed_here th key f ss args out) (runFuel kayo_dispatch_step __k) kayo_dispatchOut.ret_unnamed_here

theorem unnamed_here_succ (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) :
    __kayo_fn_unnamed_here_fuel (__k + 1) th key f ss args out = KayoProg.run (__kayo_body_unnamed_here th key f ss args out) (runFuel kayo_dispatch_step __k) := by
  unfold __kayo_fn_unnamed_here_fuel
  rw [unnamed_here_raw_succ]
  cases KayoProg.run (__kayo_body_unnamed_here th key f ss args out) (runFuel kayo_dispatch_step __k) <;> rfl

theorem unnamed_here_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) :
    runFuel kayo_dispatch_step __k (.call_unnamed_here th key f ss args out) = tagOutcome kayo_dispatchOut.ret_unnamed_here (__kayo_fn_unnamed_here_fuel __k th key f ss args out) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unnamed_here_raw_succ, unnamed_here_succ]

theorem unnamed_here_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) (__out : kayo_dispatchOut)
    (__h : runFuel kayo_dispatch_step __k (.call_unnamed_here th key f ss args out) = .ok __out) :
    ∃ __v : HookOut, __out = .ret_unnamed_here __v ∧ __kayo_fn_unnamed_here_fuel __k th key f ss args out = .ok __v := by
  rw [unnamed_here_dispatch] at __h
  cases __r : __kayo_fn_unnamed_here_fuel __k th key f ss args out <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unnamed_here_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) :
    KayoProg.eval (__kayo_req_unnamed_here (ε := ε) th key f ss args out) (runFuel kayo_dispatch_step __k) =
      match __kayo_fn_unnamed_here_fuel __k th key f ss args out with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unnamed_here KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unnamed_here_dispatch]
  cases __kayo_fn_unnamed_here_fuel __k th key f ss args out <;> rfl

theorem unnamed_here_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (out : HookOut) :
    KayoProg.run (__kayo_req_unnamed_here (ε := Empty) th key f ss args out) (runFuel kayo_dispatch_step __k) = __kayo_fn_unnamed_here_fuel __k th key f ss args out := by
  unfold KayoProg.run
  rw [unnamed_here_request_eval]
  cases __kayo_fn_unnamed_here_fuel __k th key f ss args out <;> rfl


theorem byte_count_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_byte_count_fuel 0 th p = .timeout := rfl

theorem byte_count_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_byte_count_step (__k + 1) (.call_byte_count th p) =
      tagOutcome kayo_byte_countOut.ret_byte_count (KayoProg.run (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k) kayo_byte_countOut.ret_byte_count

theorem byte_count_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_byte_count_fuel (__k + 1) th p = KayoProg.run (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k) := by
  unfold __kayo_fn_byte_count_fuel
  rw [byte_count_raw_succ]
  cases KayoProg.run (__kayo_body_byte_count th p) (runFuel kayo_byte_count_step __k) <;> rfl

theorem byte_count_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_byte_count_step __k (.call_byte_count th p) = tagOutcome kayo_byte_countOut.ret_byte_count (__kayo_fn_byte_count_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [byte_count_raw_succ, byte_count_succ]

theorem byte_count_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_byte_countOut)
    (__h : runFuel kayo_byte_count_step __k (.call_byte_count th p) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_byte_count __v ∧ __kayo_fn_byte_count_fuel __k th p = .ok __v := by
  rw [byte_count_dispatch] at __h
  cases __r : __kayo_fn_byte_count_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem byte_count_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_byte_count (ε := ε) th p) (runFuel kayo_byte_count_step __k) =
      match __kayo_fn_byte_count_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_byte_count KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, byte_count_dispatch]
  cases __kayo_fn_byte_count_fuel __k th p <;> rfl

theorem byte_count_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_byte_count (ε := Empty) th p) (runFuel kayo_byte_count_step __k) = __kayo_fn_byte_count_fuel __k th p := by
  unfold KayoProg.run
  rw [byte_count_request_eval]
  cases __kayo_fn_byte_count_fuel __k th p <;> rfl


end KayoSpec
