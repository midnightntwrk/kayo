module
public import Spec.Premises
public import Spec.BuiltinsFloatEqns
public import Spec.BuiltinsIntEqns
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

theorem right_chain_zero (s : KoreSort) (xs : (List KorePattern)) :
    __kayo_fn_right_chain_fuel 0 s xs = .timeout := rfl

theorem right_chain_raw_succ (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    runFuel kayo_right_chain_step (__k + 1) (.call_right_chain s xs) =
      tagOutcome kayo_right_chainOut.ret_right_chain (KayoProg.run (__kayo_body_right_chain s xs) (runFuel kayo_right_chain_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_right_chain s xs) (runFuel kayo_right_chain_step __k) kayo_right_chainOut.ret_right_chain

theorem right_chain_succ (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    __kayo_fn_right_chain_fuel (__k + 1) s xs = KayoProg.run (__kayo_body_right_chain s xs) (runFuel kayo_right_chain_step __k) := by
  unfold __kayo_fn_right_chain_fuel
  rw [right_chain_raw_succ]
  cases KayoProg.run (__kayo_body_right_chain s xs) (runFuel kayo_right_chain_step __k) <;> rfl

theorem right_chain_dispatch (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    runFuel kayo_right_chain_step __k (.call_right_chain s xs) = tagOutcome kayo_right_chainOut.ret_right_chain (__kayo_fn_right_chain_fuel __k s xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [right_chain_raw_succ, right_chain_succ]

theorem right_chain_return_tag (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) (__out : kayo_right_chainOut)
    (__h : runFuel kayo_right_chain_step __k (.call_right_chain s xs) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_right_chain __v ∧ __kayo_fn_right_chain_fuel __k s xs = .ok __v := by
  rw [right_chain_dispatch] at __h
  cases __r : __kayo_fn_right_chain_fuel __k s xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem right_chain_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_right_chain (ε := ε) s xs) (runFuel kayo_right_chain_step __k) =
      match __kayo_fn_right_chain_fuel __k s xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_right_chain KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, right_chain_dispatch]
  cases __kayo_fn_right_chain_fuel __k s xs <;> rfl

theorem right_chain_request_run (__k : Nat) (s : KoreSort) (xs : (List KorePattern)) :
    KayoProg.run (__kayo_req_right_chain (ε := Empty) s xs) (runFuel kayo_right_chain_step __k) = __kayo_fn_right_chain_fuel __k s xs := by
  unfold KayoProg.run
  rw [right_chain_request_eval]
  cases __kayo_fn_right_chain_fuel __k s xs <;> rfl


end KayoSpec
