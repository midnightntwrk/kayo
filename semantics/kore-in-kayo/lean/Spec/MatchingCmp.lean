module
public import Spec.MatchingDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsRangemapCmp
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
def __kayo_cmp_Env (x y : Env) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Env := ⟨__kayo_cmp_Env⟩
instance : BEq Env := ⟨fun x y => __kayo_cmp_Env x y == .eq⟩
instance : KayoKeyOrd Env := ⟨fun x y => __kayo_cmp_Env x y == .lt⟩
def __kayo_tag_Matches : Matches → Nat
  | .Envs _ => 0
  | .Maybe => 1
  | .Unsure => 2
def __kayo_cmp_Matches (x y : Matches) : Ordering :=
  match x with
  | .Envs a0 => match y with | .Envs b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Matches y)
  | .Maybe => match y with | .Maybe => Ordering.eq | _ => compare 1 (__kayo_tag_Matches y)
  | .Unsure => match y with | .Unsure => Ordering.eq | _ => compare 2 (__kayo_tag_Matches y)
instance : KayoCmp Matches := ⟨__kayo_cmp_Matches⟩
instance : BEq Matches := ⟨fun x y => __kayo_cmp_Matches x y == .eq⟩
instance : KayoKeyOrd Matches := ⟨fun x y => __kayo_cmp_Matches x y == .lt⟩

end KayoSpec
