module
public import Spec.BuiltinsRangemap

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_key_zero (b : Basis) (p : KorePattern) :
    __kayo_fn_holds_key_fuel 0 b p = .timeout := rfl

theorem holds_key_raw_succ (__k : Nat) (b : Basis) (p : KorePattern) :
    runFuel kayo_holds_key_step (__k + 1) (.call_holds_key b p) =
      tagOutcome kayo_holds_keyOut.ret_holds_key (KayoProg.run (__kayo_body_holds_key b p) (runFuel kayo_holds_key_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_key b p) (runFuel kayo_holds_key_step __k) kayo_holds_keyOut.ret_holds_key

theorem holds_key_succ (__k : Nat) (b : Basis) (p : KorePattern) :
    __kayo_fn_holds_key_fuel (__k + 1) b p = KayoProg.run (__kayo_body_holds_key b p) (runFuel kayo_holds_key_step __k) := by
  unfold __kayo_fn_holds_key_fuel
  rw [holds_key_raw_succ]
  cases KayoProg.run (__kayo_body_holds_key b p) (runFuel kayo_holds_key_step __k) <;> rfl

theorem holds_key_dispatch (__k : Nat) (b : Basis) (p : KorePattern) :
    runFuel kayo_holds_key_step __k (.call_holds_key b p) = tagOutcome kayo_holds_keyOut.ret_holds_key (__kayo_fn_holds_key_fuel __k b p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_key_raw_succ, holds_key_succ]

theorem holds_key_return_tag (__k : Nat) (b : Basis) (p : KorePattern) (__out : kayo_holds_keyOut)
    (__h : runFuel kayo_holds_key_step __k (.call_holds_key b p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_key __v ∧ __kayo_fn_holds_key_fuel __k b p = .ok __v := by
  rw [holds_key_dispatch] at __h
  cases __r : __kayo_fn_holds_key_fuel __k b p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_key_request_eval {ε : Type} (__k : Nat) (b : Basis) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_key (ε := ε) b p) (runFuel kayo_holds_key_step __k) =
      match __kayo_fn_holds_key_fuel __k b p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_key KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_key_dispatch]
  cases __kayo_fn_holds_key_fuel __k b p <;> rfl

theorem holds_key_request_run (__k : Nat) (b : Basis) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_key (ε := Empty) b p) (runFuel kayo_holds_key_step __k) = __kayo_fn_holds_key_fuel __k b p := by
  unfold KayoProg.run
  rw [holds_key_request_eval]
  cases __kayo_fn_holds_key_fuel __k b p <;> rfl


theorem range_out_zero (b : Basis) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_range_out_fuel 0 b th key f args = .timeout := rfl

theorem range_out_raw_succ (__k : Nat) (b : Basis) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_range_out_step (__k + 1) (.call_range_out b th key f args) =
      tagOutcome kayo_range_outOut.ret_range_out (KayoProg.run (__kayo_body_range_out b th key f args) (runFuel kayo_range_out_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_range_out b th key f args) (runFuel kayo_range_out_step __k) kayo_range_outOut.ret_range_out

theorem range_out_succ (__k : Nat) (b : Basis) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_range_out_fuel (__k + 1) b th key f args = KayoProg.run (__kayo_body_range_out b th key f args) (runFuel kayo_range_out_step __k) := by
  unfold __kayo_fn_range_out_fuel
  rw [range_out_raw_succ]
  cases KayoProg.run (__kayo_body_range_out b th key f args) (runFuel kayo_range_out_step __k) <;> rfl

theorem range_out_dispatch (__k : Nat) (b : Basis) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_range_out_step __k (.call_range_out b th key f args) = tagOutcome kayo_range_outOut.ret_range_out (__kayo_fn_range_out_fuel __k b th key f args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [range_out_raw_succ, range_out_succ]

theorem range_out_return_tag (__k : Nat) (b : Basis) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) (__out : kayo_range_outOut)
    (__h : runFuel kayo_range_out_step __k (.call_range_out b th key f args) = .ok __out) :
    ∃ __v : RangeOut, __out = .ret_range_out __v ∧ __kayo_fn_range_out_fuel __k b th key f args = .ok __v := by
  rw [range_out_dispatch] at __h
  cases __r : __kayo_fn_range_out_fuel __k b th key f args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem range_out_request_eval {ε : Type} (__k : Nat) (b : Basis) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_range_out (ε := ε) b th key f args) (runFuel kayo_range_out_step __k) =
      match __kayo_fn_range_out_fuel __k b th key f args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_range_out KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, range_out_dispatch]
  cases __kayo_fn_range_out_fuel __k b th key f args <;> rfl

theorem range_out_request_run (__k : Nat) (b : Basis) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_range_out (ε := Empty) b th key f args) (runFuel kayo_range_out_step __k) = __kayo_fn_range_out_fuel __k b th key f args := by
  unfold KayoProg.run
  rw [range_out_request_eval]
  cases __kayo_fn_range_out_fuel __k b th key f args <;> rfl


end KayoSpec
