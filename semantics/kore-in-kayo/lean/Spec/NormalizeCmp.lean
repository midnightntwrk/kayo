module
public import Spec.NormalizeDecls
public import Spec.PrettyCmp
public import Spec.SignatureCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_AlphaEnv (x y : AlphaEnv) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp AlphaEnv := ⟨__kayo_cmp_AlphaEnv⟩
instance : BEq AlphaEnv := ⟨fun x y => __kayo_cmp_AlphaEnv x y == .eq⟩
instance : KayoKeyOrd AlphaEnv := ⟨fun x y => __kayo_cmp_AlphaEnv x y == .lt⟩
def __kayo_tag_AlphaFrame : AlphaFrame → Nat
  | .Visit _ => 0
  | .Build _ _ => 1
  | .RestoreElem _ _ => 2
  | .RestoreSet _ _ => 3
def __kayo_cmp_AlphaFrame (x y : AlphaFrame) : Ordering :=
  match x with
  | .Visit a0 => match y with | .Visit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_AlphaFrame y)
  | .Build a0 a1 => match y with | .Build b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_AlphaFrame y)
  | .RestoreElem a0 a1 => match y with | .RestoreElem b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_AlphaFrame y)
  | .RestoreSet a0 a1 => match y with | .RestoreSet b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_AlphaFrame y)
instance : KayoCmp AlphaFrame := ⟨__kayo_cmp_AlphaFrame⟩
instance : BEq AlphaFrame := ⟨fun x y => __kayo_cmp_AlphaFrame x y == .eq⟩
instance : KayoKeyOrd AlphaFrame := ⟨fun x y => __kayo_cmp_AlphaFrame x y == .lt⟩
def __kayo_tag_NormFrame : NormFrame → Nat
  | .Visit _ => 0
  | .Build _ _ => 1
def __kayo_cmp_NormFrame (x y : NormFrame) : Ordering :=
  match x with
  | .Visit a0 => match y with | .Visit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_NormFrame y)
  | .Build a0 a1 => match y with | .Build b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_NormFrame y)
instance : KayoCmp NormFrame := ⟨__kayo_cmp_NormFrame⟩
instance : BEq NormFrame := ⟨fun x y => __kayo_cmp_NormFrame x y == .eq⟩
instance : KayoKeyOrd NormFrame := ⟨fun x y => __kayo_cmp_NormFrame x y == .lt⟩

end KayoSpec
