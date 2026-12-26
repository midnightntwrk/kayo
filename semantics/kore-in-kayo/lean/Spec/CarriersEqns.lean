module
public import Spec.Carriers
public import Spec.BuiltinsBytesEqns
public import Spec.BuiltinsCollEqns
public import Spec.BuiltinsFloatEqns
public import Spec.BuiltinsIntEqns
public import Spec.BuiltinsRangemapEqns
public import Spec.BuiltinsScalarEqns
public import Spec.BuiltinsTextEqns
public import Spec.BuiltinsTokenEqns
public import Spec.DomainEqns
public import Spec.FaultsEqns
public import Spec.HelpersEqns
public import Spec.HookViewsEqns
public import Spec.MatchingEqns
public import Spec.MintWidthEqns
public import Spec.NormalizeEqns
public import Spec.OverloadEqns
public import Spec.PremisesEqns
public import Spec.PrettyEqns
public import Spec.SignatureEqns
public import Spec.SymbolicEqns
public import Spec.TheoryEqns
public import Spec.ValidateEqns
public import Spec.ValuesEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem disjuncts_m8carriers_zero (p : KorePattern) :
    __kayo_fn_disjuncts_m8carriers_fuel 0 p = .timeout := rfl

theorem disjuncts_m8carriers_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_disjuncts_m8carriers_step (__k + 1) (.call_disjuncts_m8carriers p) =
      tagOutcome kayo_disjuncts_m8carriersOut.ret_disjuncts_m8carriers (KayoProg.run (__kayo_body_disjuncts_m8carriers p) (runFuel kayo_disjuncts_m8carriers_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_disjuncts_m8carriers p) (runFuel kayo_disjuncts_m8carriers_step __k) kayo_disjuncts_m8carriersOut.ret_disjuncts_m8carriers

theorem disjuncts_m8carriers_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_disjuncts_m8carriers_fuel (__k + 1) p = KayoProg.run (__kayo_body_disjuncts_m8carriers p) (runFuel kayo_disjuncts_m8carriers_step __k) := by
  unfold __kayo_fn_disjuncts_m8carriers_fuel
  rw [disjuncts_m8carriers_raw_succ]
  cases KayoProg.run (__kayo_body_disjuncts_m8carriers p) (runFuel kayo_disjuncts_m8carriers_step __k) <;> rfl

theorem disjuncts_m8carriers_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_disjuncts_m8carriers_step __k (.call_disjuncts_m8carriers p) = tagOutcome kayo_disjuncts_m8carriersOut.ret_disjuncts_m8carriers (__kayo_fn_disjuncts_m8carriers_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [disjuncts_m8carriers_raw_succ, disjuncts_m8carriers_succ]

theorem disjuncts_m8carriers_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_disjuncts_m8carriersOut)
    (__h : runFuel kayo_disjuncts_m8carriers_step __k (.call_disjuncts_m8carriers p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_disjuncts_m8carriers __v ∧ __kayo_fn_disjuncts_m8carriers_fuel __k p = .ok __v := by
  rw [disjuncts_m8carriers_dispatch] at __h
  cases __r : __kayo_fn_disjuncts_m8carriers_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem disjuncts_m8carriers_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_disjuncts_m8carriers (ε := ε) p) (runFuel kayo_disjuncts_m8carriers_step __k) =
      match __kayo_fn_disjuncts_m8carriers_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_disjuncts_m8carriers KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, disjuncts_m8carriers_dispatch]
  cases __kayo_fn_disjuncts_m8carriers_fuel __k p <;> rfl

theorem disjuncts_m8carriers_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_disjuncts_m8carriers (ε := Empty) p) (runFuel kayo_disjuncts_m8carriers_step __k) = __kayo_fn_disjuncts_m8carriers_fuel __k p := by
  unfold KayoProg.run
  rw [disjuncts_m8carriers_request_eval]
  cases __kayo_fn_disjuncts_m8carriers_fuel __k p <;> rfl


theorem elem_vars_zero (p : KorePattern) :
    __kayo_fn_elem_vars_fuel 0 p = .timeout := rfl

theorem elem_vars_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_elem_vars_step (__k + 1) (.call_elem_vars p) =
      tagOutcome kayo_elem_varsOut.ret_elem_vars (KayoProg.run (__kayo_body_elem_vars p) (runFuel kayo_elem_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_elem_vars p) (runFuel kayo_elem_vars_step __k) kayo_elem_varsOut.ret_elem_vars

theorem elem_vars_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_elem_vars_fuel (__k + 1) p = KayoProg.run (__kayo_body_elem_vars p) (runFuel kayo_elem_vars_step __k) := by
  unfold __kayo_fn_elem_vars_fuel
  rw [elem_vars_raw_succ]
  cases KayoProg.run (__kayo_body_elem_vars p) (runFuel kayo_elem_vars_step __k) <;> rfl

theorem elem_vars_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_elem_vars_step __k (.call_elem_vars p) = tagOutcome kayo_elem_varsOut.ret_elem_vars (__kayo_fn_elem_vars_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [elem_vars_raw_succ, elem_vars_succ]

theorem elem_vars_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_elem_varsOut)
    (__h : runFuel kayo_elem_vars_step __k (.call_elem_vars p) = .ok __out) :
    ∃ __v : (List KoreElemVar), __out = .ret_elem_vars __v ∧ __kayo_fn_elem_vars_fuel __k p = .ok __v := by
  rw [elem_vars_dispatch] at __h
  cases __r : __kayo_fn_elem_vars_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem elem_vars_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_elem_vars (ε := ε) p) (runFuel kayo_elem_vars_step __k) =
      match __kayo_fn_elem_vars_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_elem_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, elem_vars_dispatch]
  cases __kayo_fn_elem_vars_fuel __k p <;> rfl

theorem elem_vars_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_elem_vars (ε := Empty) p) (runFuel kayo_elem_vars_step __k) = __kayo_fn_elem_vars_fuel __k p := by
  unfold KayoProg.run
  rw [elem_vars_request_eval]
  cases __kayo_fn_elem_vars_fuel __k p <;> rfl


theorem bare_body_zero (p : KorePattern) :
    __kayo_fn_bare_body_fuel 0 p = .timeout := rfl

theorem bare_body_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_bare_body_step (__k + 1) (.call_bare_body p) =
      tagOutcome kayo_bare_bodyOut.ret_bare_body (KayoProg.run (__kayo_body_bare_body p) (runFuel kayo_bare_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bare_body p) (runFuel kayo_bare_body_step __k) kayo_bare_bodyOut.ret_bare_body

theorem bare_body_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_bare_body_fuel (__k + 1) p = KayoProg.run (__kayo_body_bare_body p) (runFuel kayo_bare_body_step __k) := by
  unfold __kayo_fn_bare_body_fuel
  rw [bare_body_raw_succ]
  cases KayoProg.run (__kayo_body_bare_body p) (runFuel kayo_bare_body_step __k) <;> rfl

theorem bare_body_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_bare_body_step __k (.call_bare_body p) = tagOutcome kayo_bare_bodyOut.ret_bare_body (__kayo_fn_bare_body_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bare_body_raw_succ, bare_body_succ]

theorem bare_body_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_bare_bodyOut)
    (__h : runFuel kayo_bare_body_step __k (.call_bare_body p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_bare_body __v ∧ __kayo_fn_bare_body_fuel __k p = .ok __v := by
  rw [bare_body_dispatch] at __h
  cases __r : __kayo_fn_bare_body_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bare_body_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_bare_body (ε := ε) p) (runFuel kayo_bare_body_step __k) =
      match __kayo_fn_bare_body_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bare_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bare_body_dispatch]
  cases __kayo_fn_bare_body_fuel __k p <;> rfl

theorem bare_body_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_bare_body (ε := Empty) p) (runFuel kayo_bare_body_step __k) = __kayo_fn_bare_body_fuel __k p := by
  unfold KayoProg.run
  rw [bare_body_request_eval]
  cases __kayo_fn_bare_body_fuel __k p <;> rfl


theorem each_value_zero (th : Theory) (r : Rule) :
    __kayo_fn_each_value_fuel 0 th r = .timeout := rfl

theorem each_value_raw_succ (__k : Nat) (th : Theory) (r : Rule) :
    runFuel kayo_each_value_step (__k + 1) (.call_each_value th r) =
      tagOutcome kayo_each_valueOut.ret_each_value (KayoProg.run (__kayo_body_each_value th r) (runFuel kayo_each_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_each_value th r) (runFuel kayo_each_value_step __k) kayo_each_valueOut.ret_each_value

theorem each_value_succ (__k : Nat) (th : Theory) (r : Rule) :
    __kayo_fn_each_value_fuel (__k + 1) th r = KayoProg.run (__kayo_body_each_value th r) (runFuel kayo_each_value_step __k) := by
  unfold __kayo_fn_each_value_fuel
  rw [each_value_raw_succ]
  cases KayoProg.run (__kayo_body_each_value th r) (runFuel kayo_each_value_step __k) <;> rfl

theorem each_value_dispatch (__k : Nat) (th : Theory) (r : Rule) :
    runFuel kayo_each_value_step __k (.call_each_value th r) = tagOutcome kayo_each_valueOut.ret_each_value (__kayo_fn_each_value_fuel __k th r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [each_value_raw_succ, each_value_succ]

theorem each_value_return_tag (__k : Nat) (th : Theory) (r : Rule) (__out : kayo_each_valueOut)
    (__h : runFuel kayo_each_value_step __k (.call_each_value th r) = .ok __out) :
    ∃ __v : (List Rule), __out = .ret_each_value __v ∧ __kayo_fn_each_value_fuel __k th r = .ok __v := by
  rw [each_value_dispatch] at __h
  cases __r : __kayo_fn_each_value_fuel __k th r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem each_value_request_eval {ε : Type} (__k : Nat) (th : Theory) (r : Rule) :
    KayoProg.eval (__kayo_req_each_value (ε := ε) th r) (runFuel kayo_each_value_step __k) =
      match __kayo_fn_each_value_fuel __k th r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_each_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, each_value_dispatch]
  cases __kayo_fn_each_value_fuel __k th r <;> rfl

theorem each_value_request_run (__k : Nat) (th : Theory) (r : Rule) :
    KayoProg.run (__kayo_req_each_value (ε := Empty) th r) (runFuel kayo_each_value_step __k) = __kayo_fn_each_value_fuel __k th r := by
  unfold KayoProg.run
  rw [each_value_request_eval]
  cases __kayo_fn_each_value_fuel __k th r <;> rfl


end KayoSpec
