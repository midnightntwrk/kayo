module
public import Spec.RefuteGroundDecls
public import Spec.RefuteCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_GkCover (x : GkCover) : String :=
  match x with
  | .mk a0 a1 => "struct(GkCover{gens: " ++ (KayoCanon.kCanon a1) ++ ", sort: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon GkCover := ⟨__kayo_canon_GkCover⟩
instance : Repr GkCover where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GkLaw (x : GkLaw) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(GkLaw{body: " ++ (KayoCanon.kCanon a1) ++ ", least: " ++ (KayoCanon.kCanon a2) ++ ", source: " ++ (KayoCanon.kCanon a4) ++ ", spread: " ++ (KayoCanon.kCanon a3) ++ ", vars: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon GkLaw := ⟨__kayo_canon_GkLaw⟩
instance : Repr GkLaw where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GkCx (x : GkCx) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => "struct(GkCx{closed: " ++ (KayoCanon.kCanon a12) ++ ", covered: " ++ (KayoCanon.kCanon a9) ++ ", covers: " ++ (KayoCanon.kCanon a4) ++ ", has_hooks: " ++ (KayoCanon.kCanon a13) ++ ", has_json: " ++ (KayoCanon.kCanon a14) ++ ", kb: " ++ (KayoCanon.kCanon a1) ++ ", kin: " ++ (KayoCanon.kCanon a10) ++ ", laws: " ++ (KayoCanon.kCanon a5) ++ ", off: " ++ (KayoCanon.kCanon a3) ++ ", pol: " ++ (KayoCanon.kCanon a2) ++ ", seeds: " ++ (KayoCanon.kCanon a6) ++ ", small: " ++ (KayoCanon.kCanon a8) ++ ", th: " ++ (KayoCanon.kCanon a0) ++ ", ways: " ++ (KayoCanon.kCanon a11) ++ ", wits: " ++ (KayoCanon.kCanon a7) ++ "})"
instance : KayoCanon GkCx := ⟨__kayo_canon_GkCx⟩
instance : Repr GkCx where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GkSt (x : GkSt) : String :=
  match x with
  | .mk a0 a1 => "struct(GkSt{eg: " ++ (KayoCanon.kCanon a0) ++ ", held: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon GkSt := ⟨__kayo_canon_GkSt⟩
instance : Repr GkSt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
