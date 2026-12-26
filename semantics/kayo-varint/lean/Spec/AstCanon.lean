module
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_VarintStmt (x : VarintStmt) : String :=
  match x with
  | .Decode a0 => "ctor(VarintStmt::Decode(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Prefix a0 => "ctor(VarintStmt::Prefix(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Encode a0 => "ctor(VarintStmt::Encode(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Roundtrip a0 => "ctor(VarintStmt::Roundtrip(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon VarintStmt := ⟨__kayo_canon_VarintStmt⟩
instance : Repr VarintStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_VarintDoc (x : VarintDoc) : String :=
  match x with
  | .Doc a0 => "ctor(VarintDoc::Doc(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon VarintDoc := ⟨__kayo_canon_VarintDoc⟩
instance : Repr VarintDoc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
