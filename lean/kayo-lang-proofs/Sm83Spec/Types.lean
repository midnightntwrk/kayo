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

namespace KayoSpec.Sm83Spec
inductive CpuEvent where
  | Tick : (cycles : UInt64) → CpuEvent
def __kayo_canon_CpuEvent (x : CpuEvent) : String :=
  match x with
  | .Tick a0 => "ctor_struct(CpuEvent::Tick{" ++ String.intercalate ", " [("cycles: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CpuEvent := ⟨__kayo_canon_CpuEvent⟩
instance : Repr CpuEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CpuEvent (x y : CpuEvent) : Bool :=
  match x, y with
  | .Tick a0, .Tick b0 => (a0 == b0)
instance : BEq CpuEvent := ⟨__kayo_eq_CpuEvent⟩
inductive Op where
  | Nop : Op
  | Ld : (dst : UInt8) → (src : UInt8) → Op
  | Add : (src : UInt8) → Op
def __kayo_canon_Op (x : Op) : String :=
  match x with
  | .Nop => "ctor(Op::Nop" ++ String.intercalate ", " [] ++ ")"
  | .Ld a0 a1 => "ctor_struct(Op::Ld{" ++ String.intercalate ", " [("dst: " ++ (KayoCanon.kCanon a0)), ("src: " ++ (KayoCanon.kCanon a1))] ++ "})"
  | .Add a0 => "ctor_struct(Op::Add{" ++ String.intercalate ", " [("src: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Op := ⟨__kayo_canon_Op⟩
instance : Repr Op where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Op (x y : Op) : Bool :=
  match x, y with
  | .Nop, .Nop => true
  | .Ld a0 a1, .Ld b0 b1 => (a0 == b0) && (a1 == b1)
  | .Add a0, .Add b0 => (a0 == b0)
  | _, _ => false
instance : BEq Op := ⟨__kayo_eq_Op⟩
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
structure GroupSm83Regs where
  a : UInt8
  b : UInt8
  pc : UInt16
  deriving Repr, BEq

class HasSm83Regs (S : Type) where
  get : S → GroupSm83Regs
  set : S → GroupSm83Regs → S

structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}


end KayoSpec.Sm83Spec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
