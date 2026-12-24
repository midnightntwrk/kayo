module
public import Spec.SignatureDecls
public import Spec.AstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_SymInfo (x y : SymInfo) : Ordering :=
  match x with
  | .Sym a0 a1 a2 => match y with | .Sym b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp SymInfo := ⟨__kayo_cmp_SymInfo⟩
instance : BEq SymInfo := ⟨fun x y => __kayo_cmp_SymInfo x y == .eq⟩
instance : KayoKeyOrd SymInfo := ⟨fun x y => __kayo_cmp_SymInfo x y == .lt⟩
def __kayo_cmp_SortInfo (x y : SortInfo) : Ordering :=
  match x with
  | .Sort a0 a1 a2 => match y with | .Sort b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp SortInfo := ⟨__kayo_cmp_SortInfo⟩
instance : BEq SortInfo := ⟨fun x y => __kayo_cmp_SortInfo x y == .eq⟩
instance : KayoKeyOrd SortInfo := ⟨fun x y => __kayo_cmp_SortInfo x y == .lt⟩
def __kayo_cmp_Sig (x y : Sig) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Sig := ⟨__kayo_cmp_Sig⟩
instance : BEq Sig := ⟨fun x y => __kayo_cmp_Sig x y == .eq⟩
instance : KayoKeyOrd Sig := ⟨fun x y => __kayo_cmp_Sig x y == .lt⟩

end KayoSpec
