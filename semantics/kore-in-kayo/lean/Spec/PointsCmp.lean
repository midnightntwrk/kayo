module
public import Spec.PointsDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
public import Spec.ConditionalCmp
public import Spec.EvalCmp
public import Spec.FactsCmp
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
def __kayo_cmp_Hooked (x y : Hooked) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Hooked := ⟨__kayo_cmp_Hooked⟩
instance : BEq Hooked := ⟨fun x y => __kayo_cmp_Hooked x y == .eq⟩
instance : KayoKeyOrd Hooked := ⟨fun x y => __kayo_cmp_Hooked x y == .lt⟩
def __kayo_cmp_Text (x y : Text) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Text := ⟨__kayo_cmp_Text⟩
instance : BEq Text := ⟨fun x y => __kayo_cmp_Text x y == .eq⟩
instance : KayoKeyOrd Text := ⟨fun x y => __kayo_cmp_Text x y == .lt⟩

end KayoSpec
