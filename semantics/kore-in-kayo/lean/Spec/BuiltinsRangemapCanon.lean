module
public import Spec.BuiltinsRangemapDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsScalarCanon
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
def __kayo_canon_Basis (x : Basis) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(Basis{" ++ String.intercalate ", " [("casts: " ++ (KayoCanon.kCanon a4)), ("heads: " ++ (KayoCanon.kCanon a5)), ("injections: " ++ (KayoCanon.kCanon a3)), ("sorts: " ++ (KayoCanon.kCanon a2)), ("source: " ++ (KayoCanon.kCanon a1)), ("th: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Basis := ⟨__kayo_canon_Basis⟩
instance : Repr Basis where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Bound (x : Bound) : String :=
  match x with
  | .Num a0 => "ctor(Bound::Num(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Alien => "ctor(Bound::Alien" ++ String.intercalate ", " [] ++ ")"
  | .Odd => "ctor(Bound::Odd" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Bound := ⟨__kayo_canon_Bound⟩
instance : Repr Bound where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Cut (x : Cut) : String :=
  match x with
  | .Pair a0 a1 => "ctor(Cut::Pair(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Foreign => "ctor(Cut::Foreign" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Cut := ⟨__kayo_canon_Cut⟩
instance : Repr Cut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Seg (x : Seg) : String :=
  match x with
  | .Seg a0 a1 a2 => "ctor(Seg::Seg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon Seg := ⟨__kayo_canon_Seg⟩
instance : Repr Seg where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Dec (x : Dec) : String :=
  match x with
  | .Gone => "ctor(Dec::Gone" ++ String.intercalate ", " [] ++ ")"
  | .Segs a0 => "ctor(Dec::Segs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Dec := ⟨__kayo_canon_Dec⟩
instance : Repr Dec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RangeOut (x : RangeOut) : String :=
  match x with
  | .Val a0 => "ctor(RangeOut::Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoVal => "ctor(RangeOut::NoVal" ++ String.intercalate ", " [] ++ ")"
  | .Stuck => "ctor(RangeOut::Stuck" ++ String.intercalate ", " [] ++ ")"
  | .Halt a0 => "ctor(RangeOut::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon RangeOut := ⟨__kayo_canon_RangeOut⟩
instance : Repr RangeOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Roles (x : Roles) : String :=
  match x with
  | .Roles a0 a1 a2 a3 => "ctor(Roles::Roles(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon Roles := ⟨__kayo_canon_Roles⟩
instance : Repr Roles where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
