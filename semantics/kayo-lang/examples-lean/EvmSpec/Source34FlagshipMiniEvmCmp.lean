module
public import EvmSpec.Source34FlagshipMiniEvmDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EvmSpec
def __kayo_cmp_EvmEvent (x y : EvmEvent) : Ordering :=
  match x with
  | .Op a0 => match y with | .Op b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp EvmEvent := ⟨__kayo_cmp_EvmEvent⟩
instance : BEq EvmEvent := ⟨fun x y => __kayo_cmp_EvmEvent x y == .eq⟩
instance : KayoKeyOrd EvmEvent := ⟨fun x y => __kayo_cmp_EvmEvent x y == .lt⟩
def __kayo_tag_EvmOp : EvmOp → Nat
  | .Push _ => 0
  | .Add => 1
  | .Hash => 2
def __kayo_cmp_EvmOp (x y : EvmOp) : Ordering :=
  match x with
  | .Push a0 => match y with | .Push b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_EvmOp y)
  | .Add => match y with | .Add => Ordering.eq | _ => compare 1 (__kayo_tag_EvmOp y)
  | .Hash => match y with | .Hash => Ordering.eq | _ => compare 2 (__kayo_tag_EvmOp y)
instance : KayoCmp EvmOp := ⟨__kayo_cmp_EvmOp⟩
instance : BEq EvmOp := ⟨fun x y => __kayo_cmp_EvmOp x y == .eq⟩
instance : KayoKeyOrd EvmOp := ⟨fun x y => __kayo_cmp_EvmOp x y == .lt⟩

end KayoSpec.EvmSpec
