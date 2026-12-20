module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.MiniKSpec
inductive KAst where
  | Rule : KAst → KAst → KAst
  | Add : KAst → KAst → KAst
  | Lit : Int → KAst
  | Var : String → KAst
mutual
def __kayo_canon_KAst (x : KAst) : String :=
  match x with
  | .Rule a0 a1 => "ctor(KAst::Rule(" ++ String.intercalate ", " [(__kayo_canon_KAst a0), (__kayo_canon_KAst a1)] ++ "))"
  | .Add a0 a1 => "ctor(KAst::Add(" ++ String.intercalate ", " [(__kayo_canon_KAst a0), (__kayo_canon_KAst a1)] ++ "))"
  | .Lit a0 => "ctor(KAst::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Var a0 => "ctor(KAst::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
end
instance : KayoCanon KAst := ⟨__kayo_canon_KAst⟩
instance : Repr KAst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KAst : KAst → Nat
  | .Rule _ _ => 0
  | .Add _ _ => 1
  | .Lit _ => 2
  | .Var _ => 3
mutual
def __kayo_cmp_KAst (x y : KAst) : Ordering :=
  match x with
  | .Rule a0 a1 => match y with | .Rule b0 b1 => (match (__kayo_cmp_KAst a0 b0) with | .eq => (__kayo_cmp_KAst a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KAst y)
  | .Add a0 a1 => match y with | .Add b0 b1 => (match (__kayo_cmp_KAst a0 b0) with | .eq => (__kayo_cmp_KAst a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KAst y)
  | .Lit a0 => match y with | .Lit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KAst y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KAst y)
termination_by structural x
end
instance : KayoCmp KAst := ⟨__kayo_cmp_KAst⟩
instance : BEq KAst := ⟨fun x y => __kayo_cmp_KAst x y == .eq⟩
instance : KayoKeyOrd KAst := ⟨fun x y => __kayo_cmp_KAst x y == .lt⟩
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
structure GroupKCompilerState where
  src_rules : (List (List String))
  kore_out : (List String)
  parsed_rules : (List KAst)
  deriving Repr, BEq

class HasKCompilerState (S : Type) where
  get : S → GroupKCompilerState
  set : S → GroupKCompilerState → S

structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}


end KayoSpec.MiniKSpec
