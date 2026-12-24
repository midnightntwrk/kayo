module
public import Spec.BuiltinsToken
public import Spec.BuiltinsBytesEqns
public import Spec.BuiltinsIntEqns
public import Spec.BuiltinsScalarEqns
public import Spec.BuiltinsTextEqns
public import Spec.DomainEqns
public import Spec.FaultsEqns
public import Spec.HelpersEqns
public import Spec.HookViewsEqns
public import Spec.MintWidthEqns
public import Spec.NormalizeEqns
public import Spec.OverloadEqns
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

theorem code_units_zero (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) :
    __kayo_fn_code_units_fuel 0 order width bs acc = .timeout := rfl

theorem code_units_raw_succ (__k : Nat) (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) :
    runFuel kayo_code_units_step (__k + 1) (.call_code_units order width bs acc) =
      tagOutcome kayo_code_unitsOut.ret_code_units (KayoProg.run (__kayo_body_code_units order width bs acc) (runFuel kayo_code_units_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_code_units order width bs acc) (runFuel kayo_code_units_step __k) kayo_code_unitsOut.ret_code_units

theorem code_units_succ (__k : Nat) (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) :
    __kayo_fn_code_units_fuel (__k + 1) order width bs acc = KayoProg.run (__kayo_body_code_units order width bs acc) (runFuel kayo_code_units_step __k) := by
  unfold __kayo_fn_code_units_fuel
  rw [code_units_raw_succ]
  cases KayoProg.run (__kayo_body_code_units order width bs acc) (runFuel kayo_code_units_step __k) <;> rfl

theorem code_units_dispatch (__k : Nat) (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) :
    runFuel kayo_code_units_step __k (.call_code_units order width bs acc) = tagOutcome kayo_code_unitsOut.ret_code_units (__kayo_fn_code_units_fuel __k order width bs acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [code_units_raw_succ, code_units_succ]

theorem code_units_return_tag (__k : Nat) (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) (__out : kayo_code_unitsOut)
    (__h : runFuel kayo_code_units_step __k (.call_code_units order width bs acc) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_code_units __v ∧ __kayo_fn_code_units_fuel __k order width bs acc = .ok __v := by
  rw [code_units_dispatch] at __h
  cases __r : __kayo_fn_code_units_fuel __k order width bs acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem code_units_request_eval {ε : Type} (__k : Nat) (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_code_units (ε := ε) order width bs acc) (runFuel kayo_code_units_step __k) =
      match __kayo_fn_code_units_fuel __k order width bs acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_code_units KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, code_units_dispatch]
  cases __kayo_fn_code_units_fuel __k order width bs acc <;> rfl

theorem code_units_request_run (__k : Nat) (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) :
    KayoProg.run (__kayo_req_code_units (ε := Empty) order width bs acc) (runFuel kayo_code_units_step __k) = __kayo_fn_code_units_fuel __k order width bs acc := by
  unfold KayoProg.run
  rw [code_units_request_eval]
  cases __kayo_fn_code_units_fuel __k order width bs acc <;> rfl


theorem octet_codes_zero (bs : (List Int)) (acc : (List Int)) :
    __kayo_fn_octet_codes_fuel 0 bs acc = .timeout := rfl

theorem octet_codes_raw_succ (__k : Nat) (bs : (List Int)) (acc : (List Int)) :
    runFuel kayo_octet_codes_step (__k + 1) (.call_octet_codes bs acc) =
      tagOutcome kayo_octet_codesOut.ret_octet_codes (KayoProg.run (__kayo_body_octet_codes bs acc) (runFuel kayo_octet_codes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_octet_codes bs acc) (runFuel kayo_octet_codes_step __k) kayo_octet_codesOut.ret_octet_codes

theorem octet_codes_succ (__k : Nat) (bs : (List Int)) (acc : (List Int)) :
    __kayo_fn_octet_codes_fuel (__k + 1) bs acc = KayoProg.run (__kayo_body_octet_codes bs acc) (runFuel kayo_octet_codes_step __k) := by
  unfold __kayo_fn_octet_codes_fuel
  rw [octet_codes_raw_succ]
  cases KayoProg.run (__kayo_body_octet_codes bs acc) (runFuel kayo_octet_codes_step __k) <;> rfl

theorem octet_codes_dispatch (__k : Nat) (bs : (List Int)) (acc : (List Int)) :
    runFuel kayo_octet_codes_step __k (.call_octet_codes bs acc) = tagOutcome kayo_octet_codesOut.ret_octet_codes (__kayo_fn_octet_codes_fuel __k bs acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [octet_codes_raw_succ, octet_codes_succ]

theorem octet_codes_return_tag (__k : Nat) (bs : (List Int)) (acc : (List Int)) (__out : kayo_octet_codesOut)
    (__h : runFuel kayo_octet_codes_step __k (.call_octet_codes bs acc) = .ok __out) :
    ∃ __v : (Option (List Int)), __out = .ret_octet_codes __v ∧ __kayo_fn_octet_codes_fuel __k bs acc = .ok __v := by
  rw [octet_codes_dispatch] at __h
  cases __r : __kayo_fn_octet_codes_fuel __k bs acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem octet_codes_request_eval {ε : Type} (__k : Nat) (bs : (List Int)) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_octet_codes (ε := ε) bs acc) (runFuel kayo_octet_codes_step __k) =
      match __kayo_fn_octet_codes_fuel __k bs acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_octet_codes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, octet_codes_dispatch]
  cases __kayo_fn_octet_codes_fuel __k bs acc <;> rfl

theorem octet_codes_request_run (__k : Nat) (bs : (List Int)) (acc : (List Int)) :
    KayoProg.run (__kayo_req_octet_codes (ε := Empty) bs acc) (runFuel kayo_octet_codes_step __k) = __kayo_fn_octet_codes_fuel __k bs acc := by
  unfold KayoProg.run
  rw [octet_codes_request_eval]
  cases __kayo_fn_octet_codes_fuel __k bs acc <;> rfl


theorem paired_units_zero (us : (List Int)) (acc : (List Int)) :
    __kayo_fn_paired_units_fuel 0 us acc = .timeout := rfl

theorem paired_units_raw_succ (__k : Nat) (us : (List Int)) (acc : (List Int)) :
    runFuel kayo_paired_units_step (__k + 1) (.call_paired_units us acc) =
      tagOutcome kayo_paired_unitsOut.ret_paired_units (KayoProg.run (__kayo_body_paired_units us acc) (runFuel kayo_paired_units_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_paired_units us acc) (runFuel kayo_paired_units_step __k) kayo_paired_unitsOut.ret_paired_units

theorem paired_units_succ (__k : Nat) (us : (List Int)) (acc : (List Int)) :
    __kayo_fn_paired_units_fuel (__k + 1) us acc = KayoProg.run (__kayo_body_paired_units us acc) (runFuel kayo_paired_units_step __k) := by
  unfold __kayo_fn_paired_units_fuel
  rw [paired_units_raw_succ]
  cases KayoProg.run (__kayo_body_paired_units us acc) (runFuel kayo_paired_units_step __k) <;> rfl

theorem paired_units_dispatch (__k : Nat) (us : (List Int)) (acc : (List Int)) :
    runFuel kayo_paired_units_step __k (.call_paired_units us acc) = tagOutcome kayo_paired_unitsOut.ret_paired_units (__kayo_fn_paired_units_fuel __k us acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [paired_units_raw_succ, paired_units_succ]

theorem paired_units_return_tag (__k : Nat) (us : (List Int)) (acc : (List Int)) (__out : kayo_paired_unitsOut)
    (__h : runFuel kayo_paired_units_step __k (.call_paired_units us acc) = .ok __out) :
    ∃ __v : (Option (List Int)), __out = .ret_paired_units __v ∧ __kayo_fn_paired_units_fuel __k us acc = .ok __v := by
  rw [paired_units_dispatch] at __h
  cases __r : __kayo_fn_paired_units_fuel __k us acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem paired_units_request_eval {ε : Type} (__k : Nat) (us : (List Int)) (acc : (List Int)) :
    KayoProg.eval (__kayo_req_paired_units (ε := ε) us acc) (runFuel kayo_paired_units_step __k) =
      match __kayo_fn_paired_units_fuel __k us acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_paired_units KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, paired_units_dispatch]
  cases __kayo_fn_paired_units_fuel __k us acc <;> rfl

theorem paired_units_request_run (__k : Nat) (us : (List Int)) (acc : (List Int)) :
    KayoProg.run (__kayo_req_paired_units (ε := Empty) us acc) (runFuel kayo_paired_units_step __k) = __kayo_fn_paired_units_fuel __k us acc := by
  unfold KayoProg.run
  rw [paired_units_request_eval]
  cases __kayo_fn_paired_units_fuel __k us acc <;> rfl


end KayoSpec
