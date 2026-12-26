module
public import Spec.BuiltinsCollDecls
public import Spec.AstCmp
public import Spec.BuiltinsFloatCmp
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
def __kayo_tag_CollOut : CollOut → Nat
  | .Val _ => 0
  | .NoVal => 1
  | .Stuck => 2
  | .Halt _ => 3
def __kayo_cmp_CollOut (x y : CollOut) : Ordering :=
  match x with
  | .Val a0 => match y with | .Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CollOut y)
  | .NoVal => match y with | .NoVal => Ordering.eq | _ => compare 1 (__kayo_tag_CollOut y)
  | .Stuck => match y with | .Stuck => Ordering.eq | _ => compare 2 (__kayo_tag_CollOut y)
  | .Halt a0 => match y with | .Halt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_CollOut y)
instance : KayoCmp CollOut := ⟨__kayo_cmp_CollOut⟩
instance : BEq CollOut := ⟨fun x y => __kayo_cmp_CollOut x y == .eq⟩
instance : KayoKeyOrd CollOut := ⟨fun x y => __kayo_cmp_CollOut x y == .lt⟩
def __kayo_tag_Seek : Seek → Nat
  | .Hit _ => 0
  | .Miss => 1
  | .Unsure => 2
def __kayo_cmp_Seek (x y : Seek) : Ordering :=
  match x with
  | .Hit a0 => match y with | .Hit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Seek y)
  | .Miss => match y with | .Miss => Ordering.eq | _ => compare 1 (__kayo_tag_Seek y)
  | .Unsure => match y with | .Unsure => Ordering.eq | _ => compare 2 (__kayo_tag_Seek y)
instance : KayoCmp Seek := ⟨__kayo_cmp_Seek⟩
instance : BEq Seek := ⟨fun x y => __kayo_cmp_Seek x y == .eq⟩
instance : KayoKeyOrd Seek := ⟨fun x y => __kayo_cmp_Seek x y == .lt⟩

end KayoSpec
