module
public import Spec.UsefulnessDecls
public import Spec.AstCanon
public import Spec.HelpersCanon
public import Spec.TyformsCanon
public import Spec.VerifyCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
mutual
def __kayo_canon_MPat (x : MPat) : String :=
  match x with
  | .Wild => "ctor(MPat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Ctor a0 a1 => "ctor(MPat::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_MPat_nested0 a1) ++ "])" )] ++ "))"
  | .Rec a0 a1 => "ctor(MPat::Rec(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_MPat_nested1 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_MPat_nested0 (x : (List MPat)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_MPat a) :: __kayo_canon_MPat_nested0 xs
termination_by structural x
def __kayo_canon_MPat_nested1 (x : (List (String × MPat))) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_MPat_nested2 a) :: __kayo_canon_MPat_nested1 xs
termination_by structural x
def __kayo_canon_MPat_nested2 (x : (String × MPat)) : String :=
  match x with
  | (a,c) => "tuple(" ++ (KayoCanon.kCanon a) ++ ", " ++ (__kayo_canon_MPat c) ++ ")"
termination_by structural x
end
instance : KayoCanon MPat := ⟨__kayo_canon_MPat⟩
instance : Repr MPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
