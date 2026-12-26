module
public import Spec.FamiliesDecls
public import Spec.AnywhereCanon
public import Spec.AstCanon
public import Spec.BuiltinsIntCanon
public import Spec.HookViewsCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
public import Spec.SignatureCanon
public import Spec.TheoryCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Meet (x : Meet) : String :=
  match x with
  | .At a0 => "ctor(Meet::At(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Apart => "ctor(Meet::Apart" ++ String.intercalate ", " [] ++ ")"
  | .Unknown => "ctor(Meet::Unknown" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Meet := ⟨__kayo_canon_Meet⟩
instance : Repr Meet where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Naming (x : Naming) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(Naming{" ++ String.intercalate ", " [("ctors: " ++ (KayoCanon.kCanon a4)), ("edges: " ++ (KayoCanon.kCanon a6)), ("funcs: " ++ (KayoCanon.kCanon a1)), ("hooks: " ++ (KayoCanon.kCanon a2)), ("named: " ++ (KayoCanon.kCanon a3)), ("syms: " ++ (KayoCanon.kCanon a0)), ("valued: " ++ (KayoCanon.kCanon a5))] ++ "})"
instance : KayoCanon Naming := ⟨__kayo_canon_Naming⟩
instance : Repr Naming where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Spot (x : Spot) : String :=
  match x with
  | .Sort a0 => "ctor(Spot::Sort(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Anywhere => "ctor(Spot::Anywhere" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Spot := ⟨__kayo_canon_Spot⟩
instance : Repr Spot where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Written (x : Written) : String :=
  match x with
  | .mk a0 a1 => "struct(Written{" ++ String.intercalate ", " [("names: " ++ (KayoCanon.kCanon a0)), ("spots: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon Written := ⟨__kayo_canon_Written⟩
instance : Repr Written where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
