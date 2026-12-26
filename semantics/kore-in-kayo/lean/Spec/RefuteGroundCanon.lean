module
public import Spec.RefuteGroundDecls
public import Spec.AnywhereCanon
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsRangemapCanon
public import Spec.BuiltinsScalarCanon
public import Spec.BuiltinsWorldCanon
public import Spec.EvalCanon
public import Spec.FamiliesCanon
public import Spec.HookViewsCanon
public import Spec.HooksCanon
public import Spec.LooseCanon
public import Spec.MatchingCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
public import Spec.RefuteCanon
public import Spec.RefuteHooksCanon
public import Spec.SignatureCanon
public import Spec.TheoryCanon
public import Spec.UnwrittenCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_GkCover (x : GkCover) : String :=
  match x with
  | .mk a0 a1 => "struct(GkCover{" ++ String.intercalate ", " [("gens: " ++ (KayoCanon.kCanon a1)), ("sort: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon GkCover := ⟨__kayo_canon_GkCover⟩
instance : Repr GkCover where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GkLaw (x : GkLaw) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(GkLaw{" ++ String.intercalate ", " [("body: " ++ (KayoCanon.kCanon a1)), ("least: " ++ (KayoCanon.kCanon a2)), ("source: " ++ (KayoCanon.kCanon a4)), ("spread: " ++ (KayoCanon.kCanon a3)), ("vars: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon GkLaw := ⟨__kayo_canon_GkLaw⟩
instance : Repr GkLaw where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GkCx (x : GkCx) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => "struct(GkCx{" ++ String.intercalate ", " [("closed: " ++ (KayoCanon.kCanon a11)), ("covered: " ++ (KayoCanon.kCanon a8)), ("covers: " ++ (KayoCanon.kCanon a3)), ("kb: " ++ (KayoCanon.kCanon a1)), ("kin: " ++ (KayoCanon.kCanon a9)), ("laws: " ++ (KayoCanon.kCanon a4)), ("off: " ++ (KayoCanon.kCanon a2)), ("seeds: " ++ (KayoCanon.kCanon a5)), ("small: " ++ (KayoCanon.kCanon a7)), ("th: " ++ (KayoCanon.kCanon a0)), ("ways: " ++ (KayoCanon.kCanon a10)), ("wits: " ++ (KayoCanon.kCanon a6))] ++ "})"
instance : KayoCanon GkCx := ⟨__kayo_canon_GkCx⟩
instance : Repr GkCx where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GkSt (x : GkSt) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(GkSt{" ++ String.intercalate ", " [("bad: " ++ (KayoCanon.kCanon a5)), ("held: " ++ (KayoCanon.kCanon a3)), ("live: " ++ (KayoCanon.kCanon a1)), ("neq: " ++ (KayoCanon.kCanon a2)), ("parts: " ++ (KayoCanon.kCanon a4)), ("rules: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon GkSt := ⟨__kayo_canon_GkSt⟩
instance : Repr GkSt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
