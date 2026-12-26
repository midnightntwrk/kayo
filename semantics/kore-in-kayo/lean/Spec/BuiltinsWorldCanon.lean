module
public import Spec.BuiltinsWorldDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsRangemapCanon
public import Spec.BuiltinsScalarCanon
public import Spec.HookViewsCanon
public import Spec.MatchingCanon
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
def __kayo_canon_SAns (x : SAns) : String :=
  match x with
  | .Term a0 => "ctor(SAns::Term(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Capture => "ctor(SAns::Capture" ++ String.intercalate ", " [] ++ ")"
  | .Uncovered => "ctor(SAns::Uncovered" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon SAns := ⟨__kayo_canon_SAns⟩
instance : Repr SAns where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SEntry (x : SEntry) : String :=
  match x with
  | .Entry a0 a1 a2 => "ctor(SEntry::Entry(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon SEntry := ⟨__kayo_canon_SEntry⟩
instance : Repr SEntry where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
