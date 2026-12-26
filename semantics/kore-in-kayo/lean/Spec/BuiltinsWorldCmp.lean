module
public import Spec.BuiltinsWorldDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.HookViewsCmp
public import Spec.MatchingCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
public import Spec.SignatureCmp
public import Spec.TheoryCmp
public import Spec.ValidateCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_SAns : SAns → Nat
  | .Term _ => 0
  | .Capture => 1
  | .Uncovered => 2
def __kayo_cmp_SAns (x y : SAns) : Ordering :=
  match x with
  | .Term a0 => match y with | .Term b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_SAns y)
  | .Capture => match y with | .Capture => Ordering.eq | _ => compare 1 (__kayo_tag_SAns y)
  | .Uncovered => match y with | .Uncovered => Ordering.eq | _ => compare 2 (__kayo_tag_SAns y)
instance : KayoCmp SAns := ⟨__kayo_cmp_SAns⟩
instance : BEq SAns := ⟨fun x y => __kayo_cmp_SAns x y == .eq⟩
instance : KayoKeyOrd SAns := ⟨fun x y => __kayo_cmp_SAns x y == .lt⟩
def __kayo_cmp_SEntry (x y : SEntry) : Ordering :=
  match x with
  | .Entry a0 a1 a2 => match y with | .Entry b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp SEntry := ⟨__kayo_cmp_SEntry⟩
instance : BEq SEntry := ⟨fun x y => __kayo_cmp_SEntry x y == .eq⟩
instance : KayoKeyOrd SEntry := ⟨fun x y => __kayo_cmp_SEntry x y == .lt⟩

end KayoSpec
