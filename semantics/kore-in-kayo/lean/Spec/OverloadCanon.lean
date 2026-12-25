module
public import Spec.OverloadDecls
public import Spec.AstCanon
public import Spec.SignatureCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Anywhere (x : Anywhere) : String :=
  match x with
  | .mk a0 a1 => "struct(Anywhere{" ++ String.intercalate ", " [("apart: " ++ (KayoCanon.kCanon a0)), ("fixed: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon Anywhere := ⟨__kayo_canon_Anywhere⟩
instance : Repr Anywhere where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Inverse (x : Inverse) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Inverse{" ++ String.intercalate ", " [("factor: " ++ (KayoCanon.kCanon a2)), ("generated: " ++ (KayoCanon.kCanon a3)), ("lower: " ++ (KayoCanon.kCanon a0)), ("upper: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon Inverse := ⟨__kayo_canon_Inverse⟩
instance : Repr Inverse where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Overloads (x : Overloads) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => "struct(Overloads{" ++ String.intercalate ", " [("clean: " ++ (KayoCanon.kCanon a7)), ("closed: " ++ (KayoCanon.kCanon a5)), ("commuting: " ++ (KayoCanon.kCanon a9)), ("fn_heads: " ++ (KayoCanon.kCanon a10)), ("inverse: " ++ (KayoCanon.kCanon a11)), ("lawful: " ++ (KayoCanon.kCanon a8)), ("links: " ++ (KayoCanon.kCanon a3)), ("marked: " ++ (KayoCanon.kCanon a12)), ("members: " ++ (KayoCanon.kCanon a2)), ("named: " ++ (KayoCanon.kCanon a1)), ("on: " ++ (KayoCanon.kCanon a0)), ("open: " ++ (KayoCanon.kCanon a6)), ("parents: " ++ (KayoCanon.kCanon a4))] ++ "})"
instance : KayoCanon Overloads := ⟨__kayo_canon_Overloads⟩
instance : Repr Overloads where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Link (x : Link) : String :=
  match x with
  | .Family a0 a1 => "ctor(Link::Family(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Function a0 a1 => "ctor(Link::Function(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Unlinked => "ctor(Link::Unlinked" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Link := ⟨__kayo_canon_Link⟩
instance : Repr Link where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
