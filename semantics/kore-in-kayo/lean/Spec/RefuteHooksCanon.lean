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
def __kayo_canon_HkDecl (x : HkDecl) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(HkDecl{args: " ++ (KayoCanon.kCanon a2) ++ ", attrs: " ++ (KayoCanon.kCanon a5) ++ ", hooked: " ++ (KayoCanon.kCanon a4) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a1) ++ ", result: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon HkDecl := ⟨__kayo_canon_HkDecl⟩
instance : Repr HkDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_HkFp (x : HkFp) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => "struct(HkFp{base: " ++ (KayoCanon.kCanon a14) ++ ", count: " ++ (KayoCanon.kCanon a16) ++ ", direct: " ++ (KayoCanon.kCanon a6) ++ ", elements: " ++ (KayoCanon.kCanon a12) ++ ", flag: " ++ (KayoCanon.kCanon a4) ++ ", inner: " ++ (KayoCanon.kCanon a9) ++ ", key: " ++ (KayoCanon.kCanon a11) ++ ", list: " ++ (KayoCanon.kCanon a2) ++ ", literal: " ++ (KayoCanon.kCanon a17) ++ ", make: " ++ (KayoCanon.kCanon a10) ++ ", mid: " ++ (KayoCanon.kCanon a1) ++ ", num: " ++ (KayoCanon.kCanon a3) ++ ", outer: " ++ (KayoCanon.kCanon a8) ++ ", second: " ++ (KayoCanon.kCanon a15) ++ ", sibling: " ++ (KayoCanon.kCanon a7) ++ ", sizes: " ++ (KayoCanon.kCanon a13) ++ ", start: " ++ (KayoCanon.kCanon a5) ++ ", state: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon HkFp := ⟨__kayo_canon_HkFp⟩
instance : Repr HkFp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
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
