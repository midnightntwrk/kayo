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

@[simp] def KayoStepOut.toRule {α ε : Type} : KayoStepOut α ε → KayoRule (α × Option ε)
  | .ok c' ev => .ok (c', ev)
  | .refused code => .refused code
  | .timeout => .timeout

theorem kayoDispatch_toRule {α ε : Type} {r : KayoRule (α × Option ε)}
    {rest : Unit → KayoRule (α × Option ε)} {out : KayoStepOut α ε} :
    kayoDispatch r rest = (KayoStepOut.toRule out) ↔ r = (KayoStepOut.toRule out) ∨ r = .propNone ∧ rest () = (KayoStepOut.toRule out) := by
  cases out <;> cases r <;> simp [kayoDispatch, KayoStepOut.toRule]

theorem kayoRes_bind_ok {α β : Type} (a : α) (f : α → KayoRes β) :
    KayoRes.bind (.ok a) f = f a := rfl

theorem kayoRes_bind_refused {α β : Type} (e : String) (f : α → KayoRes β) :
    KayoRes.bind (.refused e) f = .refused e := rfl

theorem kayoRes_bind_assoc {α β γ : Type} (r : KayoRes α) (f : α → KayoRes β) (g : β → KayoRes γ) :
    KayoRes.bind (KayoRes.bind r f) g = KayoRes.bind r (fun a => KayoRes.bind (f a) g) := by
  cases r <;> rfl

theorem kayoRes_bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : KayoRes α) (f : α → KayoRes β) :
    KayoRes.bind (if c then a else b) f = if c then KayoRes.bind a f else KayoRes.bind b f := by
  split <;> rfl

theorem outcome_bind_ok {α β : Type} (a : α) (f : α → Outcome β) :
    Outcome.bind (.ok a) f = f a := rfl

theorem outcome_bind_refused {α β : Type} (e : String) (f : α → Outcome β) :
    Outcome.bind (.refused e) f = .refused e := rfl

theorem outcome_bind_timeout {α β : Type} (f : α → Outcome β) :
    Outcome.bind .timeout f = .timeout := rfl

theorem outcome_bind_assoc {α β γ : Type} (r : Outcome α) (f : α → Outcome β) (g : β → Outcome γ) :
    Outcome.bind (Outcome.bind r f) g = Outcome.bind r (fun a => Outcome.bind (f a) g) := by
  cases r <;> rfl

theorem outcome_bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : Outcome α) (f : α → Outcome β) :
    Outcome.bind (if c then a else b) f = if c then Outcome.bind a f else Outcome.bind b f := by
  split <;> rfl

theorem kayoRule_bind_ite {α β : Type} (c : Prop) [Decidable c] (a b : KayoRule α) (f : α → KayoRule β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by
  split <;> rfl

theorem kayoLift_kayoRule_ite {α : Type} (c : Prop) [Decidable c] (a b : KayoRes α) :
    (KayoLift.kLift (if c then a else b) : KayoRule α) =
      if c then KayoLift.kLift a else KayoLift.kLift b := by
  split <;> rfl

theorem kayoRes_bind_eq {α β : Type} (r : KayoRes α) (f : α → KayoRes β) :
    KayoRes.bind r f = match r with | .ok a => f a | .refused e => .refused e := by
  cases r <;> rfl

theorem outcome_bind_eq {α β : Type} (r : Outcome α) (f : α → Outcome β) :
    Outcome.bind r f = match r with | .ok a => f a | .refused e => .refused e | .timeout => .timeout := by
  cases r <;> rfl

theorem kayoLift_kayoRule_eq {α : Type} (r : KayoRes α) :
    (KayoLift.kLift r : KayoRule α) = match r with | .ok a => .ok a | .refused e => .refused e := by
  cases r <;> rfl

theorem kayoLift_outcome_eq {α : Type} (r : KayoRes α) :
    (KayoLift.kLift r : Outcome α) = match r with | .ok a => .ok a | .refused e => .refused e := by
  cases r <;> rfl

theorem kayoRule_lift_eq {α : Type} (r : Outcome α) :
    KayoRule.lift r = match r with | .ok v => .ok v | .timeout => .timeout | .refused c => .refused c := by
  cases r <;> rfl

theorem kayoRule_unwrap_eq {α : Type} (r : Option α) :
    KayoRule.unwrap r = match r with | some v => .ok v | none => .propNone := by
  cases r <;> rfl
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
