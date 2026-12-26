module
public import EarleySpec.Types
public import EarleySpec.Ast

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_fn_bool_to_flag (b : Bool) : Int :=
  (if b then (1 : Int) else (0 : Int))
@[expose] def __kayo_fn_nullable_flag_or (a : Int) (b : Int) : Int :=
  Id.run ((do let __k_if_0 ← (if (decide (a > (0 : Int))) then pure true else (pure (decide (b > (0 : Int))))); if __k_if_0 then (pure (1 : Int)) else (pure (0 : Int))) : Id Int)
@[expose] def __kayo_fn_nullable_step_bool (was_null : Bool) (rhs_null : Bool) : Bool :=
  Id.run ((if was_null then pure true else (pure rhs_null)) : Id Bool)
@[expose] def __kayo_fn_is_nullable_sym (sym : SymKind) (nulls : (KayoSet Int)) : Bool :=
  Id.run ((match sym with | (SymKind.Term _) => (pure false) | (SymKind.NonTerm nt) => (pure (KayoSet.contains nulls nt))) : Id Bool)
@[expose] def __kayo_fn_nullable_flag_and (a : Int) (b : Int) : Int :=
  Id.run ((do let __k_if_0 ← (if (decide (a > (0 : Int))) then (pure (decide (b > (0 : Int)))) else pure false); if __k_if_0 then (pure (1 : Int)) else (pure (0 : Int))) : Id Int)
@[expose] def __kayo_fn_nullable_seq_bool (a : Bool) (b : Bool) : Bool :=
  Id.run ((if a then (pure b) else pure false) : Id Bool)
@[expose] def __kayo_fn_rhs_is_nullable (rhs : (List SymKind)) (nulls : (KayoSet Int)) : KayoRes Bool :=
  (match rhs with | [] => (pure true) | (s :: rest) => (do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_rhs_is_nullable rest nulls)); pure (__kayo_fn_nullable_seq_bool (__kayo_fn_is_nullable_sym s nulls) __k_arg_0)); (let b := __k_lv_1; (pure ((__kayo_fn_nullable_flag_and (__kayo_fn_bool_to_flag b) (1 : Int)) == (1 : Int))))))
@[expose] def __kayo_fn_nullable_step (prods : (List Prod)) (nulls : (KayoSet Int)) : KayoRes (KayoSet Int) :=
  (match prods with | [] => (pure nulls) | (p :: rest) => (do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_rhs_is_nullable (p).rhs nulls)); pure (__kayo_fn_nullable_step_bool (KayoSet.contains nulls (p).lhs) __k_arg_0)); (let keep := __k_lv_1; (do let __k_lv_2 ← (if ((__kayo_fn_nullable_flag_or (__kayo_fn_bool_to_flag keep) (0 : Int)) == (1 : Int)) then (pure (KayoSet.insert nulls (p).lhs)) else (pure nulls)); (let next := __k_lv_2; (KayoLift.kLift (__kayo_fn_nullable_step rest next)))))))
@[expose] section
inductive kayo_nullable_fixpointIn where
  | call_nullable_fixpoint (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64)
inductive kayo_nullable_fixpointOut where
  | ret_nullable_fixpoint : (KayoSet Int) → kayo_nullable_fixpointOut
abbrev __kayo_req_nullable_fixpoint {ε : Type} (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) : KayoBody kayo_nullable_fixpointIn kayo_nullable_fixpointOut ε (KayoSet Int) :=
  KayoBody.bind (KayoBody.request (.call_nullable_fixpoint prods nulls fuel)) fun
    | .ret_nullable_fixpoint v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_nullable_fixpoint (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) : KayoBody kayo_nullable_fixpointIn kayo_nullable_fixpointOut Empty (KayoSet Int) :=
  (if (fuel == (0 : UInt64)) then (pure nulls) else (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_nullable_step prods nulls)); (let next := __k_lv_0; (if (next == nulls) then (pure nulls) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub fuel (1 : UInt64))); (__kayo_req_nullable_fixpoint prods next __k_arg_1))))))
def kayo_nullable_fixpoint_body : kayo_nullable_fixpointIn → KayoBody kayo_nullable_fixpointIn kayo_nullable_fixpointOut Empty kayo_nullable_fixpointOut
  | .call_nullable_fixpoint prods nulls fuel => do let v ← __kayo_body_nullable_fixpoint prods nulls fuel; pure (.ret_nullable_fixpoint v)
def kayo_nullable_fixpoint_step (r : kayo_nullable_fixpointIn → Outcome kayo_nullable_fixpointOut) (s : kayo_nullable_fixpointIn) := (kayo_nullable_fixpoint_body s).run r
theorem kayo_nullable_fixpoint_fuel_mono : FuelMono (runFuel kayo_nullable_fixpoint_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_nullable_fixpoint_body)
def __kayo_fn_nullable_fixpoint_fuel (fuel' : Nat) (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) : Outcome (KayoSet Int) := do
  match ← runFuel kayo_nullable_fixpoint_step fuel' (.call_nullable_fixpoint prods nulls fuel) with
  | .ret_nullable_fixpoint v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_nullable_fixpoint := @__kayo_fn_nullable_fixpoint_fuel
def __kayo_fn_nullable_fixpoint (prods : (List Prod)) (nulls : (KayoSet Int)) (fuel : UInt64) : Outcome (KayoSet Int) := __kayo_fn_nullable_fixpoint_fuel defaultFuel prods nulls fuel
end
@[expose] def __kayo_fn_compute_nullable (prods : (List Prod)) : Outcome (KayoSet Int) :=
  ((do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd (UInt64.ofNat (prods).length) (1 : UInt64))); KayoBody.lift (__kayo_fn_nullable_fixpoint prods (KayoSet.empty : KayoSet Int) __k_arg_0)) : KayoBody Unit Unit Empty (KayoSet Int)).run (fun _ => .timeout)

end KayoSpec.EarleySpec
