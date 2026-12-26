module
public import EarleySpec.MainDecls
public import EarleySpec.AstCmp
public import EarleySpec.DisambigCmp
public import EarleySpec.EarleyCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_cmp_AttrAcc (x y : AttrAcc) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp AttrAcc := ⟨__kayo_cmp_AttrAcc⟩
instance : BEq AttrAcc := ⟨fun x y => __kayo_cmp_AttrAcc x y == .eq⟩
instance : KayoKeyOrd AttrAcc := ⟨fun x y => __kayo_cmp_AttrAcc x y == .lt⟩
def __kayo_cmp_CaseState (x y : CaseState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CaseState := ⟨__kayo_cmp_CaseState⟩
instance : BEq CaseState := ⟨fun x y => __kayo_cmp_CaseState x y == .eq⟩
instance : KayoKeyOrd CaseState := ⟨fun x y => __kayo_cmp_CaseState x y == .lt⟩

end KayoSpec.EarleySpec
