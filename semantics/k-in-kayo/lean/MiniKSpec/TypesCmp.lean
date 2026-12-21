module
public import MiniKSpec.TypesDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
def __kayo_tag_KAst : KAst → Nat
  | .Rule _ _ => 0
  | .Add _ _ => 1
  | .Lit _ => 2
  | .Var _ => 3
mutual
def __kayo_cmp_KAst (x y : KAst) : Ordering :=
  match x with
  | .Rule a0 a1 => match y with | .Rule b0 b1 => (match (__kayo_cmp_KAst a0 b0) with | .eq => (__kayo_cmp_KAst a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KAst y)
  | .Add a0 a1 => match y with | .Add b0 b1 => (match (__kayo_cmp_KAst a0 b0) with | .eq => (__kayo_cmp_KAst a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KAst y)
  | .Lit a0 => match y with | .Lit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KAst y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KAst y)
termination_by structural x
end
instance : KayoCmp KAst := ⟨__kayo_cmp_KAst⟩
instance : BEq KAst := ⟨fun x y => __kayo_cmp_KAst x y == .eq⟩
instance : KayoKeyOrd KAst := ⟨fun x y => __kayo_cmp_KAst x y == .lt⟩

end KayoSpec.MiniKSpec
