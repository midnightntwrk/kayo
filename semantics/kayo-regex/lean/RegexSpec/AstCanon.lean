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
def __kayo_canon_Re.build (x : Re) : KayoCanon.Builder :=
  match x with
  | .Empty => kayoChunk "ctor(Re::Empty)"
  | .Eps => kayoChunk "ctor(Re::Eps)"
  | .Byte a0 => kayoChunk "ctor(Re::Byte(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Class a0 a1 => kayoChunk "ctor(Re::Class(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Utf8Mb => kayoChunk "ctor(Re::Utf8Mb)"
  | .Utf8MbExcept a0 => kayoChunk "ctor(Re::Utf8MbExcept(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Utf8Ws a0 => kayoChunk "ctor(Re::Utf8Ws(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Utf8Tail a0 a1 a2 => kayoChunk "ctor(Re::Utf8Tail(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .Utf8TailExcept a0 a1 a2 a3 => kayoChunk "ctor(Re::Utf8TailExcept(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .StartAnchor => kayoChunk "ctor(Re::StartAnchor)"
  | .EndAnchor => kayoChunk "ctor(Re::EndAnchor)"
  | .WordBoundary a0 => kayoChunk "ctor(Re::WordBoundary(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Seq a0 a1 => kayoChunk "ctor(Re::Seq(" ++ (__kayo_canon_Re.build a0) ++ kayoChunk ", " ++ (__kayo_canon_Re.build a1) ++ kayoChunk "))"
  | .Alt a0 a1 => kayoChunk "ctor(Re::Alt(" ++ (__kayo_canon_Re.build a0) ++ kayoChunk ", " ++ (__kayo_canon_Re.build a1) ++ kayoChunk "))"
  | .Star a0 => kayoChunk "ctor(Re::Star(" ++ (__kayo_canon_Re.build a0) ++ kayoChunk "))"
  | .Plus a0 => kayoChunk "ctor(Re::Plus(" ++ (__kayo_canon_Re.build a0) ++ kayoChunk "))"
  | .Rep a0 a1 a2 => kayoChunk "ctor(Re::Rep(" ++ (__kayo_canon_Re.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_Re (x : Re) : String := (__kayo_canon_Re.build x).render
instance : KayoCanon Re := ⟨__kayo_canon_Re⟩
instance : Repr Re where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RegexStmt (x : RegexStmt) : String :=
  match x with
  | .Check a0 a1 => "ctor(RegexStmt::Check(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Prefix a0 a1 => "ctor(RegexStmt::Prefix(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Valid a0 => "ctor(RegexStmt::Valid(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Exact a0 a1 => "ctor(RegexStmt::Exact(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon RegexStmt := ⟨__kayo_canon_RegexStmt⟩
instance : Repr RegexStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RegexDoc (x : RegexDoc) : String :=
  match x with
  | .Doc a0 => "ctor(RegexDoc::Doc(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon RegexDoc := ⟨__kayo_canon_RegexDoc⟩
instance : Repr RegexDoc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.RegexSpec
