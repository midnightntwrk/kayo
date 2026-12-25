module
public import RegexSpec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec
mutual
def __kayo_canon_Re (x : Re) : String :=
  match x with
  | .Empty => "ctor(Re::Empty" ++ String.intercalate ", " [] ++ ")"
  | .Eps => "ctor(Re::Eps" ++ String.intercalate ", " [] ++ ")"
  | .Byte a0 => "ctor(Re::Byte(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Class a0 a1 => "ctor(Re::Class(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Utf8Mb => "ctor(Re::Utf8Mb" ++ String.intercalate ", " [] ++ ")"
  | .Utf8MbExcept a0 => "ctor(Re::Utf8MbExcept(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Utf8Ws a0 => "ctor(Re::Utf8Ws(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Utf8Tail a0 a1 a2 => "ctor(Re::Utf8Tail(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Utf8TailExcept a0 a1 a2 a3 => "ctor(Re::Utf8TailExcept(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .StartAnchor => "ctor(Re::StartAnchor" ++ String.intercalate ", " [] ++ ")"
  | .EndAnchor => "ctor(Re::EndAnchor" ++ String.intercalate ", " [] ++ ")"
  | .WordBoundary a0 => "ctor(Re::WordBoundary(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Seq a0 a1 => "ctor(Re::Seq(" ++ String.intercalate ", " [(__kayo_canon_Re a0), (__kayo_canon_Re a1)] ++ "))"
  | .Alt a0 a1 => "ctor(Re::Alt(" ++ String.intercalate ", " [(__kayo_canon_Re a0), (__kayo_canon_Re a1)] ++ "))"
  | .Star a0 => "ctor(Re::Star(" ++ String.intercalate ", " [(__kayo_canon_Re a0)] ++ "))"
  | .Plus a0 => "ctor(Re::Plus(" ++ String.intercalate ", " [(__kayo_canon_Re a0)] ++ "))"
  | .Rep a0 a1 a2 => "ctor(Re::Rep(" ++ String.intercalate ", " [(__kayo_canon_Re a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
termination_by structural x
end
instance : KayoCanon Re := ⟨__kayo_canon_Re⟩
instance : Repr Re where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RegexStmt (x : RegexStmt) : String :=
  match x with
  | .Check a0 a1 => "ctor(RegexStmt::Check(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Prefix a0 a1 => "ctor(RegexStmt::Prefix(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Valid a0 => "ctor(RegexStmt::Valid(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Exact a0 a1 => "ctor(RegexStmt::Exact(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon RegexStmt := ⟨__kayo_canon_RegexStmt⟩
instance : Repr RegexStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RegexDoc (x : RegexDoc) : String :=
  match x with
  | .Doc a0 => "ctor(RegexDoc::Doc(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon RegexDoc := ⟨__kayo_canon_RegexDoc⟩
instance : Repr RegexDoc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.RegexSpec
