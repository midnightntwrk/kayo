module
public import Spec.BuiltinsJsonDecls
public import Spec.AstCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsScalarCmp
public import Spec.HookViewsCmp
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
def __kayo_tag_JwOut : JwOut → Nat
  | .Val _ => 0
  | .Itself _ => 1
  | .NoVal => 2
  | .Unknown => 3
  | .Halt _ => 4
def __kayo_cmp_JwOut (x y : JwOut) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_JwOut y)
  | .Itself a0 => match y with | .Itself b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_JwOut y)
  | .NoVal => match y with | .NoVal => Ordering.eq | _ => compare 2 (__kayo_tag_JwOut y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 3 (__kayo_tag_JwOut y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_JwOut y)
instance : KayoCmp JwOut := ⟨__kayo_cmp_JwOut⟩
instance : BEq JwOut := ⟨fun x y => __kayo_cmp_JwOut x y == .eq⟩
instance : KayoKeyOrd JwOut := ⟨fun x y => __kayo_cmp_JwOut x y == .lt⟩
def __kayo_tag_Ruled : Ruled → Nat
  | .Value => 0
  | .Nothing => 1
  | .Silent => 2
def __kayo_cmp_Ruled (x y : Ruled) : Ordering :=
  compare (__kayo_tag_Ruled x) (__kayo_tag_Ruled y)
instance : KayoCmp Ruled := ⟨__kayo_cmp_Ruled⟩
instance : BEq Ruled := ⟨fun x y => __kayo_cmp_Ruled x y == .eq⟩
instance : KayoKeyOrd Ruled := ⟨fun x y => __kayo_cmp_Ruled x y == .lt⟩
def __kayo_tag_Scan : Scan → Nat
  | .Rest _ => 0
  | .Reject => 1
  | .Exhausted => 2
def __kayo_cmp_Scan (x y : Scan) : Ordering :=
  match x with
  | .Rest a0 => match y with | .Rest b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Scan y)
  | .Reject => match y with | .Reject => Ordering.eq | _ => compare 1 (__kayo_tag_Scan y)
  | .Exhausted => match y with | .Exhausted => Ordering.eq | _ => compare 2 (__kayo_tag_Scan y)
instance : KayoCmp Scan := ⟨__kayo_cmp_Scan⟩
instance : BEq Scan := ⟨fun x y => __kayo_cmp_Scan x y == .eq⟩
instance : KayoKeyOrd Scan := ⟨fun x y => __kayo_cmp_Scan x y == .lt⟩

end KayoSpec
