module
public import Spec.HooksDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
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
def __kayo_tag_HookOut : HookOut → Nat
  | .Value _ => 0
  | .Raw => 1
  | .Itself => 2
  | .Undefined => 3
  | .Unknown => 4
  | .Stop _ => 5
def __kayo_cmp_HookOut (x y : HookOut) : Ordering :=
  match x with
  | .Value a0 => match y with | .Value b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_HookOut y)
  | .Raw => match y with | .Raw => Ordering.eq | _ => compare 1 (__kayo_tag_HookOut y)
  | .Itself => match y with | .Itself => Ordering.eq | _ => compare 2 (__kayo_tag_HookOut y)
  | .Undefined => match y with | .Undefined => Ordering.eq | _ => compare 3 (__kayo_tag_HookOut y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 4 (__kayo_tag_HookOut y)
  | .Stop a0 => match y with | .Stop b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_HookOut y)
instance : KayoCmp HookOut := ⟨__kayo_cmp_HookOut⟩
instance : BEq HookOut := ⟨fun x y => __kayo_cmp_HookOut x y == .eq⟩
instance : KayoKeyOrd HookOut := ⟨fun x y => __kayo_cmp_HookOut x y == .lt⟩

end KayoSpec
