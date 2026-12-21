module
public import MiniKSpec.KInKayoDecls
public import MiniKSpec.TypesCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
def __kayo_tag_KEvent : KEvent → Nat
  | .Compiled _ => 0
  | .Rewrote _ => 1
def __kayo_cmp_KEvent (x y : KEvent) : Ordering :=
  match x with
  | .Compiled a0 => match y with | .Compiled b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KEvent y)
  | .Rewrote a0 => match y with | .Rewrote b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KEvent y)
instance : KayoCmp KEvent := ⟨__kayo_cmp_KEvent⟩
instance : BEq KEvent := ⟨fun x y => __kayo_cmp_KEvent x y == .eq⟩
instance : KayoKeyOrd KEvent := ⟨fun x y => __kayo_cmp_KEvent x y == .lt⟩

end KayoSpec.MiniKSpec
