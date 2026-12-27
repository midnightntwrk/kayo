module
public import Spec.ValidateDecls
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Admitted (x : Admitted) : String :=
  match x with
  | .Admitted a0 a1 a2 => "ctor(Admitted::Admitted(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon Admitted := ⟨__kayo_canon_Admitted⟩
instance : Repr Admitted where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_InferFrame (x : InferFrame) : String :=
  match x with
  | .Visit a0 a1 => "ctor(InferFrame::Visit(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Build a0 a1 a2 => "ctor(InferFrame::Build(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon InferFrame := ⟨__kayo_canon_InferFrame⟩
instance : Repr InferFrame where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_P1Outcome (x : P1Outcome) : String :=
  match x with
  | .Accept a0 => "ctor(P1Outcome::Accept(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Refuse a0 => "ctor(P1Outcome::Refuse(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unsupported a0 => "ctor(P1Outcome::Unsupported(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon P1Outcome := ⟨__kayo_canon_P1Outcome⟩
instance : Repr P1Outcome where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_PSort (x : PSort) : String :=
  match x with
  | .Invalid => "ctor(PSort::Invalid)"
  | .Unknown => "ctor(PSort::Unknown)"
  | .Known a0 => "ctor(PSort::Known(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon PSort := ⟨__kayo_canon_PSort⟩
instance : Repr PSort where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
