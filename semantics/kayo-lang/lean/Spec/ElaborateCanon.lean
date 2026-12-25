module
public import Spec.ElaborateDecls
public import Spec.AstCanon
public import Spec.HelpersCanon
public import Spec.TyformsCanon
public import Spec.UsefulnessCanon
public import Spec.VerifyCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_BoundUse (x : BoundUse) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(BoundUse{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("callee: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon BoundUse := ⟨__kayo_canon_BoundUse⟩
instance : Repr BoundUse where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Due (x : Due) : String :=
  match x with
  | .Literal a0 a1 => "ctor(Due::Literal(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Fixed a0 => "ctor(Due::Fixed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Bits a0 a1 => "ctor(Due::Bits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Measure a0 => "ctor(Due::Measure(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Covered a0 => "ctor(Due::Covered(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Due := ⟨__kayo_canon_Due⟩
instance : Repr Due where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NatFloor (x : NatFloor) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(NatFloor{" ++ String.intercalate ", " [("actual: " ++ (KayoCanon.kCanon a0)), ("bounds: " ++ (KayoCanon.kCanon a2)), ("min: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon NatFloor := ⟨__kayo_canon_NatFloor⟩
instance : Repr NatFloor where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_VarKind (x : VarKind) : String :=
  match x with
  | .Any => "ctor(VarKind::Any" ++ String.intercalate ", " [] ++ ")"
  | .Nat => "ctor(VarKind::Nat" ++ String.intercalate ", " [] ++ ")"
  | .Integer => "ctor(VarKind::Integer" ++ String.intercalate ", " [] ++ ")"
  | .Float => "ctor(VarKind::Float" ++ String.intercalate ", " [] ++ ")"
  | .Scalar => "ctor(VarKind::Scalar" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon VarKind := ⟨__kayo_canon_VarKind⟩
instance : Repr VarKind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Elab (x : Elab) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => "struct(Elab{" ++ String.intercalate ", " [("bounds: " ++ (KayoCanon.kCanon a7)), ("calls: " ++ (KayoCanon.kCanon a10)), ("dues: " ++ (KayoCanon.kCanon a9)), ("exact: " ++ (KayoCanon.kCanon a11)), ("floors: " ++ (KayoCanon.kCanon a5)), ("inits: " ++ (KayoCanon.kCanon a3)), ("invariant: " ++ (KayoCanon.kCanon a13)), ("kinds: " ++ (KayoCanon.kCanon a1)), ("machines: " ++ (KayoCanon.kCanon a12)), ("next: " ++ (KayoCanon.kCanon a0)), ("open: " ++ (KayoCanon.kCanon a14)), ("pending: " ++ (KayoCanon.kCanon a4)), ("solved: " ++ (KayoCanon.kCanon a2)), ("tries: " ++ (KayoCanon.kCanon a6)), ("uses: " ++ (KayoCanon.kCanon a8))] ++ "})"
instance : KayoCanon Elab := ⟨__kayo_canon_Elab⟩
instance : Repr Elab where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ElabCall (x : ElabCall) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(ElabCall{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("callee: " ++ (KayoCanon.kCanon a1)), ("decl: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon ElabCall := ⟨__kayo_canon_ElabCall⟩
instance : Repr ElabCall where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Elaboration (x : Elaboration) : String :=
  match x with
  | .mk a0 a1 => "struct(Elaboration{" ++ String.intercalate ", " [("entries: " ++ (KayoCanon.kCanon a1)), ("prog: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Elaboration := ⟨__kayo_canon_Elaboration⟩
instance : Repr Elaboration where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
