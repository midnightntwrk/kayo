module
public import Spec.NormalizeDecls
public import Spec.PrettyCanon
public import Spec.SignatureCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_AlphaEnv (x : AlphaEnv) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(AlphaEnv{elems: " ++ (KayoCanon.kCanon a1) ++ ", next_e: " ++ (KayoCanon.kCanon a4) ++ ", next_s: " ++ (KayoCanon.kCanon a3) ++ ", next_v: " ++ (KayoCanon.kCanon a5) ++ ", sets: " ++ (KayoCanon.kCanon a2) ++ ", sorts: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon AlphaEnv := ⟨__kayo_canon_AlphaEnv⟩
instance : Repr AlphaEnv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_AlphaFrame (x : AlphaFrame) : String :=
  match x with
  | .Visit a0 => "ctor(AlphaFrame::Visit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Build a0 a1 => "ctor(AlphaFrame::Build(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .RestoreElem a0 a1 => "ctor(AlphaFrame::RestoreElem(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .RestoreSet a0 a1 => "ctor(AlphaFrame::RestoreSet(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon AlphaFrame := ⟨__kayo_canon_AlphaFrame⟩
instance : Repr AlphaFrame where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NormFrame (x : NormFrame) : String :=
  match x with
  | .Visit a0 => "ctor(NormFrame::Visit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Build a0 a1 => "ctor(NormFrame::Build(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon NormFrame := ⟨__kayo_canon_NormFrame⟩
instance : Repr NormFrame where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
