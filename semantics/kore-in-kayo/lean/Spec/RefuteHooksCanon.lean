module
public import Spec.RefuteHooksDecls
public import Spec.EvalCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_HkHv (x : HkHv) : String :=
  match x with
  | .Val a0 => "ctor(HkHv::Val(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NoVal => "ctor(HkHv::NoVal)"
  | .Unknown => "ctor(HkHv::Unknown)"
instance : KayoCanon HkHv := ⟨__kayo_canon_HkHv⟩
instance : Repr HkHv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_HkMarks (x : HkMarks) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(HkMarks{apps: " ++ (KayoCanon.kCanon a4) ++ ", claim: " ++ (KayoCanon.kCanon a2) ++ ", hooked_total: " ++ (KayoCanon.kCanon a3) ++ ", one_value: " ++ (KayoCanon.kCanon a1) ++ ", total_fn: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon HkMarks := ⟨__kayo_canon_HkMarks⟩
instance : Repr HkMarks where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_HkPaint (x : HkPaint) : String :=
  match x with
  | .HkPaint a0 a1 a2 => "ctor(HkPaint::HkPaint(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon HkPaint := ⟨__kayo_canon_HkPaint⟩
instance : Repr HkPaint where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
