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
mutual
def __kayo_eq_KAst (x y : KAst) : Bool :=
  match x, y with
  | .Rule a0 a1, .Rule b0 b1 => (__kayo_eq_KAst a0 b0) && (__kayo_eq_KAst a1 b1)
  | .Add a0 a1, .Add b0 b1 => (__kayo_eq_KAst a0 b0) && (__kayo_eq_KAst a1 b1)
  | .Lit a0, .Lit b0 => (a0 == b0)
  | .Var a0, .Var b0 => (a0 == b0)
  | _, _ => false
termination_by structural x
end
instance : BEq KAst := ⟨__kayo_eq_KAst⟩
inductive KEvent where
  | Compiled : (kore : String) → KEvent
  | Rewrote : (term : KAst) → KEvent
def __kayo_canon_KEvent (x : KEvent) : String :=
  match x with
  | .Compiled a0 => "ctor_struct(KEvent::Compiled{" ++ String.intercalate ", " [("kore: " ++ (KayoCanon.kCanon a0))] ++ "})"
  | .Rewrote a0 => "ctor_struct(KEvent::Rewrote{" ++ String.intercalate ", " [("term: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon KEvent := ⟨__kayo_canon_KEvent⟩
instance : Repr KEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KEvent (x y : KEvent) : Bool :=
  match x, y with
  | .Compiled a0, .Compiled b0 => (a0 == b0)
  | .Rewrote a0, .Rewrote b0 => (a0 == b0)
  | _, _ => false
instance : BEq KEvent := ⟨__kayo_eq_KEvent⟩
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
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
