module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EvmSpec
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
