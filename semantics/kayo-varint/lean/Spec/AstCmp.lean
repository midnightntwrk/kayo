module
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_VarintStmt : VarintStmt → Nat
  | .Decode _ => 0
  | .Prefix _ => 1
  | .Encode _ => 2
  | .Roundtrip _ => 3
def __kayo_cmp_VarintStmt (x y : VarintStmt) : Ordering :=
  match x with
  | .Decode a0 => match y with | .Decode b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_VarintStmt y)
  | .Prefix a0 => match y with | .Prefix b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_VarintStmt y)
  | .Encode a0 => match y with | .Encode b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_VarintStmt y)
  | .Roundtrip a0 => match y with | .Roundtrip b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_VarintStmt y)
instance : KayoCmp VarintStmt := ⟨__kayo_cmp_VarintStmt⟩
instance : BEq VarintStmt := ⟨fun x y => __kayo_cmp_VarintStmt x y == .eq⟩
instance : KayoKeyOrd VarintStmt := ⟨fun x y => __kayo_cmp_VarintStmt x y == .lt⟩
def __kayo_cmp_VarintDoc (x y : VarintDoc) : Ordering :=
  match x with
  | .Doc a0 => match y with | .Doc b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp VarintDoc := ⟨__kayo_cmp_VarintDoc⟩
instance : BEq VarintDoc := ⟨fun x y => __kayo_cmp_VarintDoc x y == .eq⟩
instance : KayoKeyOrd VarintDoc := ⟨fun x y => __kayo_cmp_VarintDoc x y == .lt⟩

end KayoSpec
