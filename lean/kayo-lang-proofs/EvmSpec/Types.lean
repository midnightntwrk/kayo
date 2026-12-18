module
public import KayoPrelude
meta import Lean.Elab.Command

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.EvmSpec
inductive EvmEvent where
  | Op : (cost : UInt64) → EvmEvent
def __kayo_canon_EvmEvent (x : EvmEvent) : String :=
  match x with
  | .Op a0 => "ctor_struct(EvmEvent::Op{" ++ String.intercalate ", " [("cost: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon EvmEvent := ⟨__kayo_canon_EvmEvent⟩
instance : Repr EvmEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_EvmEvent (x y : EvmEvent) : Bool :=
  match x, y with
  | .Op a0, .Op b0 => (a0 == b0)
instance : BEq EvmEvent := ⟨__kayo_eq_EvmEvent⟩
inductive EvmOp where
  | Push : UInt64 → EvmOp
  | Add : EvmOp
  | Hash : EvmOp
def __kayo_canon_EvmOp (x : EvmOp) : String :=
  match x with
  | .Push a0 => "ctor(EvmOp::Push(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Add => "ctor(EvmOp::Add" ++ String.intercalate ", " [] ++ ")"
  | .Hash => "ctor(EvmOp::Hash" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon EvmOp := ⟨__kayo_canon_EvmOp⟩
instance : Repr EvmOp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_EvmOp (x y : EvmOp) : Bool :=
  match x, y with
  | .Push a0, .Push b0 => (a0 == b0)
  | .Add, .Add => true
  | .Hash, .Hash => true
  | _, _ => false
instance : BEq EvmOp := ⟨__kayo_eq_EvmOp⟩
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
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
