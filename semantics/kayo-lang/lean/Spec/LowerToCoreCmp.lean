module
public import Spec.LowerToCoreDecls
public import Spec.AstCmp
public import Spec.CheckCmp
public import Spec.ElaborateCmp
public import Spec.EvalBaseCmp
public import Spec.HelpersCmp
public import IrSpec.CoreAstCmp
public import RegexSpec.AstCmp
public import RegexSpec.RegexCmp
public import Spec.TyformsCmp
public import Spec.VerifyCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec
def __kayo_cmp_LowerCtx (x y : LowerCtx) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp LowerCtx := ⟨__kayo_cmp_LowerCtx⟩
instance : BEq LowerCtx := ⟨fun x y => __kayo_cmp_LowerCtx x y == .eq⟩
instance : KayoKeyOrd LowerCtx := ⟨fun x y => __kayo_cmp_LowerCtx x y == .lt⟩
def __kayo_cmp_PatScope (x y : PatScope) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp PatScope := ⟨__kayo_cmp_PatScope⟩
instance : BEq PatScope := ⟨fun x y => __kayo_cmp_PatScope x y == .eq⟩
instance : KayoKeyOrd PatScope := ⟨fun x y => __kayo_cmp_PatScope x y == .lt⟩

end KayoSpec
