module
public import Spec.BuiltinsRangemap

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem unpack_zero (b : Basis) (r : Roles) (p : KorePattern) :
    __kayo_fn_unpack_fuel 0 b r p = .timeout := rfl

theorem unpack_raw_succ (__k : Nat) (b : Basis) (r : Roles) (p : KorePattern) :
    runFuel kayo_unpack_step (__k + 1) (.call_unpack b r p) =
      tagOutcome kayo_unpackOut.ret_unpack (KayoProg.run (__kayo_body_unpack b r p) (runFuel kayo_unpack_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_unpack b r p) (runFuel kayo_unpack_step __k) kayo_unpackOut.ret_unpack

theorem unpack_succ (__k : Nat) (b : Basis) (r : Roles) (p : KorePattern) :
    __kayo_fn_unpack_fuel (__k + 1) b r p = KayoProg.run (__kayo_body_unpack b r p) (runFuel kayo_unpack_step __k) := by
  unfold __kayo_fn_unpack_fuel
  rw [unpack_raw_succ]
  cases KayoProg.run (__kayo_body_unpack b r p) (runFuel kayo_unpack_step __k) <;> rfl

theorem unpack_dispatch (__k : Nat) (b : Basis) (r : Roles) (p : KorePattern) :
    runFuel kayo_unpack_step __k (.call_unpack b r p) = tagOutcome kayo_unpackOut.ret_unpack (__kayo_fn_unpack_fuel __k b r p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [unpack_raw_succ, unpack_succ]

theorem unpack_return_tag (__k : Nat) (b : Basis) (r : Roles) (p : KorePattern) (__out : kayo_unpackOut)
    (__h : runFuel kayo_unpack_step __k (.call_unpack b r p) = .ok __out) :
    ∃ __v : (Option Dec), __out = .ret_unpack __v ∧ __kayo_fn_unpack_fuel __k b r p = .ok __v := by
  rw [unpack_dispatch] at __h
  cases __r : __kayo_fn_unpack_fuel __k b r p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem unpack_request_eval {ε : Type} (__k : Nat) (b : Basis) (r : Roles) (p : KorePattern) :
    KayoProg.eval (__kayo_req_unpack (ε := ε) b r p) (runFuel kayo_unpack_step __k) =
      match __kayo_fn_unpack_fuel __k b r p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_unpack KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, unpack_dispatch]
  cases __kayo_fn_unpack_fuel __k b r p <;> rfl

theorem unpack_request_run (__k : Nat) (b : Basis) (r : Roles) (p : KorePattern) :
    KayoProg.run (__kayo_req_unpack (ε := Empty) b r p) (runFuel kayo_unpack_step __k) = __kayo_fn_unpack_fuel __k b r p := by
  unfold KayoProg.run
  rw [unpack_request_eval]
  cases __kayo_fn_unpack_fuel __k b r p <;> rfl


theorem range_hook_zero (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_range_hook_fuel 0 th key f args = .timeout := rfl

theorem range_hook_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_range_hook_step (__k + 1) (.call_range_hook th key f args) =
      tagOutcome kayo_range_hookOut.ret_range_hook (KayoProg.run (__kayo_body_range_hook th key f args) (runFuel kayo_range_hook_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_range_hook th key f args) (runFuel kayo_range_hook_step __k) kayo_range_hookOut.ret_range_hook

theorem range_hook_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_range_hook_fuel (__k + 1) th key f args = KayoProg.run (__kayo_body_range_hook th key f args) (runFuel kayo_range_hook_step __k) := by
  unfold __kayo_fn_range_hook_fuel
  rw [range_hook_raw_succ]
  cases KayoProg.run (__kayo_body_range_hook th key f args) (runFuel kayo_range_hook_step __k) <;> rfl

theorem range_hook_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_range_hook_step __k (.call_range_hook th key f args) = tagOutcome kayo_range_hookOut.ret_range_hook (__kayo_fn_range_hook_fuel __k th key f args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [range_hook_raw_succ, range_hook_succ]

theorem range_hook_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) (__out : kayo_range_hookOut)
    (__h : runFuel kayo_range_hook_step __k (.call_range_hook th key f args) = .ok __out) :
    ∃ __v : RangeOut, __out = .ret_range_hook __v ∧ __kayo_fn_range_hook_fuel __k th key f args = .ok __v := by
  rw [range_hook_dispatch] at __h
  cases __r : __kayo_fn_range_hook_fuel __k th key f args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem range_hook_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_range_hook (ε := ε) th key f args) (runFuel kayo_range_hook_step __k) =
      match __kayo_fn_range_hook_fuel __k th key f args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_range_hook KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, range_hook_dispatch]
  cases __kayo_fn_range_hook_fuel __k th key f args <;> rfl

theorem range_hook_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_range_hook (ε := Empty) th key f args) (runFuel kayo_range_hook_step __k) = __kayo_fn_range_hook_fuel __k th key f args := by
  unfold KayoProg.run
  rw [range_hook_request_eval]
  cases __kayo_fn_range_hook_fuel __k th key f args <;> rfl


theorem descend_zero (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (lo : Int) :
    __kayo_fn_descend_fuel 0 b xs v n lo = .timeout := rfl

theorem descend_raw_succ (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (lo : Int) :
    runFuel kayo_descend_step (__k + 1) (.call_descend b xs v n lo) =
      tagOutcome kayo_descendOut.ret_descend (KayoProg.run (__kayo_body_descend b xs v n lo) (runFuel kayo_descend_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_descend b xs v n lo) (runFuel kayo_descend_step __k) kayo_descendOut.ret_descend

theorem descend_succ (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (lo : Int) :
    __kayo_fn_descend_fuel (__k + 1) b xs v n lo = KayoProg.run (__kayo_body_descend b xs v n lo) (runFuel kayo_descend_step __k) := by
  unfold __kayo_fn_descend_fuel
  rw [descend_raw_succ]
  cases KayoProg.run (__kayo_body_descend b xs v n lo) (runFuel kayo_descend_step __k) <;> rfl

theorem descend_dispatch (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (lo : Int) :
    runFuel kayo_descend_step __k (.call_descend b xs v n lo) = tagOutcome kayo_descendOut.ret_descend (__kayo_fn_descend_fuel __k b xs v n lo) := by
  cases __k with
  | zero => rfl
  | succ k => rw [descend_raw_succ, descend_succ]

theorem descend_return_tag (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (lo : Int) (__out : kayo_descendOut)
    (__h : runFuel kayo_descend_step __k (.call_descend b xs v n lo) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_descend __v ∧ __kayo_fn_descend_fuel __k b xs v n lo = .ok __v := by
  rw [descend_dispatch] at __h
  cases __r : __kayo_fn_descend_fuel __k b xs v n lo <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem descend_request_eval {ε : Type} (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (lo : Int) :
    KayoProg.eval (__kayo_req_descend (ε := ε) b xs v n lo) (runFuel kayo_descend_step __k) =
      match __kayo_fn_descend_fuel __k b xs v n lo with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_descend KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, descend_dispatch]
  cases __kayo_fn_descend_fuel __k b xs v n lo <;> rfl

theorem descend_request_run (__k : Nat) (b : Basis) (xs : (List Seg)) (v : KorePattern) (n : Int) (lo : Int) :
    KayoProg.run (__kayo_req_descend (ε := Empty) b xs v n lo) (runFuel kayo_descend_step __k) = __kayo_fn_descend_fuel __k b xs v n lo := by
  unfold KayoProg.run
  rw [descend_request_eval]
  cases __kayo_fn_descend_fuel __k b xs v n lo <;> rfl


end KayoSpec
