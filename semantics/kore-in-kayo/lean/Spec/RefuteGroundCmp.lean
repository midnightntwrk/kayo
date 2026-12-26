module
public import Spec.RefuteGroundDecls
public import Spec.AnywhereCmp
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
public import Spec.EvalCmp
public import Spec.FamiliesCmp
public import Spec.HookViewsCmp
public import Spec.HooksCmp
public import Spec.LooseCmp
public import Spec.MatchingCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
public import Spec.RefuteCmp
public import Spec.RefuteHooksCmp
public import Spec.SignatureCmp
public import Spec.TheoryCmp
public import Spec.UnwrittenCmp
public import Spec.ValidateCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_GkCover (x y : GkCover) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp GkCover := ⟨__kayo_cmp_GkCover⟩
instance : BEq GkCover := ⟨fun x y => __kayo_cmp_GkCover x y == .eq⟩
instance : KayoKeyOrd GkCover := ⟨fun x y => __kayo_cmp_GkCover x y == .lt⟩
def __kayo_cmp_GkLaw (x y : GkLaw) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp GkLaw := ⟨__kayo_cmp_GkLaw⟩
instance : BEq GkLaw := ⟨fun x y => __kayo_cmp_GkLaw x y == .eq⟩
instance : KayoKeyOrd GkLaw := ⟨fun x y => __kayo_cmp_GkLaw x y == .lt⟩
def __kayo_cmp_GkCx (x y : GkCx) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (KayoCmp.kCmp a11 b11) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp GkCx := ⟨__kayo_cmp_GkCx⟩
instance : BEq GkCx := ⟨fun x y => __kayo_cmp_GkCx x y == .eq⟩
instance : KayoKeyOrd GkCx := ⟨fun x y => __kayo_cmp_GkCx x y == .lt⟩
def __kayo_cmp_GkSt (x y : GkSt) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp GkSt := ⟨__kayo_cmp_GkSt⟩
instance : BEq GkSt := ⟨fun x y => __kayo_cmp_GkSt x y == .eq⟩
instance : KayoKeyOrd GkSt := ⟨fun x y => __kayo_cmp_GkSt x y == .lt⟩

end KayoSpec
