module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.EvmSpec
inductive KayoRule (α : Type) where
  | ok : α → KayoRule α
  | propNone : KayoRule α
  | refused : String → KayoRule α
  | timeout : KayoRule α

instance : Monad KayoRule where
  pure := .ok
  bind r k := match r with
    | .ok v => k v
    | .propNone => .propNone
    | .refused c => .refused c
    | .timeout => .timeout

instance : KayoLift KayoRule where
  kLift
    | .ok v => .ok v
    | .refused c => .refused c
  kRefuse := .refused

def KayoRule.lift {α : Type} : Outcome α → KayoRule α
  | .ok v => .ok v
  | .timeout => .timeout
  | .refused c => .refused c

def KayoRule.unwrap {α : Type} : Option α → KayoRule α
  | some v => .ok v
  | none => .propNone

def kayoDispatch {α : Type} (r : KayoRule α) (rest : Unit → KayoRule α) : KayoRule α :=
  match r with
  | .propNone => rest ()
  | other => other

theorem kayoDispatch_ok {α : Type} {r : KayoRule α} {rest : Unit → KayoRule α} {v : α} :
    kayoDispatch r rest = .ok v ↔ r = .ok v ∨ r = .propNone ∧ rest () = .ok v := by
  cases r <;> simp [kayoDispatch]

theorem kayoDispatch_refused {α : Type} {r : KayoRule α} {rest : Unit → KayoRule α} {c : String} :
    kayoDispatch r rest = .refused c ↔ r = .refused c ∨ r = .propNone ∧ rest () = .refused c := by
  cases r <;> simp [kayoDispatch]

theorem kayoDispatch_timeout {α : Type} {r : KayoRule α} {rest : Unit → KayoRule α} :
    kayoDispatch r rest = .timeout ↔ r = .timeout ∨ r = .propNone ∧ rest () = .timeout := by
  cases r <;> simp [kayoDispatch]
structure GroupEvmGas where
  gas : UInt64
  deriving Repr, BEq

class HasEvmGas (S : Type) where
  get : S → GroupEvmGas
  set : S → GroupEvmGas → S

structure GroupEvmStack where
  stack : (List UInt64)
  deriving Repr, BEq

class HasEvmStack (S : Type) where
  get : S → GroupEvmStack
  set : S → GroupEvmStack → S

structure EvmCryptoHooks where
  keccak : UInt64 → UInt64

structure __KayoHooks where
  evmcrypto_keccak : List (UInt64 × UInt64) := []
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}

def __kayo_hook_evmcrypto_keccak (hooks : __KayoHooks) (a0 : UInt64) : KayoRes UInt64 :=
  match hooks.evmcrypto_keccak.find? (fun p => p.1 == a0) with
  | Option.some p => KayoRes.ok p.2
  | Option.none => KayoRes.refused "hook-unbound"


end KayoSpec.EvmSpec
