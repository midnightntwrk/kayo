module
public import Spec.BuiltinsScalarDecls
public import Spec.AstCmp
public import Spec.BuiltinsIntCmp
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
def __kayo_tag_Arg : Arg → Nat
  | .Read _ => 0
  | .Held => 1
  | .NoDv => 2
def __kayo_cmp_Arg (x y : Arg) : Ordering :=
  match x with
  | .Read a0 => match y with | .Read b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Arg y)
  | .Held => match y with | .Held => Ordering.eq | _ => compare 1 (__kayo_tag_Arg y)
  | .NoDv => match y with | .NoDv => Ordering.eq | _ => compare 2 (__kayo_tag_Arg y)
instance : KayoCmp Arg := ⟨__kayo_cmp_Arg⟩
instance : BEq Arg := ⟨fun x y => __kayo_cmp_Arg x y == .eq⟩
instance : KayoKeyOrd Arg := ⟨fun x y => __kayo_cmp_Arg x y == .lt⟩
def __kayo_tag_HookResult : HookResult → Nat
  | .Value _ => 0
  | .Undefined => 1
  | .Held => 2
  | .Past => 3
  | .Unsupported _ => 4
  | .Unimplemented => 5
def __kayo_cmp_HookResult (x y : HookResult) : Ordering :=
  match x with
  | .Value a0 => match y with | .Value b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_HookResult y)
  | .Undefined => match y with | .Undefined => Ordering.eq | _ => compare 1 (__kayo_tag_HookResult y)
  | .Held => match y with | .Held => Ordering.eq | _ => compare 2 (__kayo_tag_HookResult y)
  | .Past => match y with | .Past => Ordering.eq | _ => compare 3 (__kayo_tag_HookResult y)
  | .Unsupported a0 => match y with | .Unsupported b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_HookResult y)
  | .Unimplemented => match y with | .Unimplemented => Ordering.eq | _ => compare 5 (__kayo_tag_HookResult y)
instance : KayoCmp HookResult := ⟨__kayo_cmp_HookResult⟩
instance : BEq HookResult := ⟨fun x y => __kayo_cmp_HookResult x y == .eq⟩
instance : KayoKeyOrd HookResult := ⟨fun x y => __kayo_cmp_HookResult x y == .lt⟩

end KayoSpec
