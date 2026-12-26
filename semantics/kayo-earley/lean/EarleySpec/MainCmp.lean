module
public import EarleySpec.MainDecls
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
def __kayo_cmp_AttrAcc.beq (x y : AttrAcc) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3 a4, .mk b0 b1 b2 b3 b4 => a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4
theorem __kayo_cmp_AttrAcc.beq_eq (x y : AttrAcc) : __kayo_cmp_AttrAcc.beq x y = (__kayo_cmp_AttrAcc x y == .eq) := by
  cases x with | mk a0 a1 a2 a3 a4 =>
  cases y with | mk b0 b1 b2 b3 b4 =>
  simp only [__kayo_cmp_AttrAcc.beq, __kayo_cmp_AttrAcc, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> try rfl
  cases compare a2 b2 <;> try rfl
  cases compare a3 b3 <;> rfl
instance : BEq AttrAcc := ⟨__kayo_cmp_AttrAcc.beq⟩
instance : KayoKeyOrd AttrAcc := ⟨fun x y => __kayo_cmp_AttrAcc x y == .lt⟩
def __kayo_cmp_CaseState (x y : CaseState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CaseState := ⟨__kayo_cmp_CaseState⟩
instance : BEq CaseState := ⟨fun x y => __kayo_cmp_CaseState x y == .eq⟩
instance : KayoKeyOrd CaseState := ⟨fun x y => __kayo_cmp_CaseState x y == .lt⟩

end KayoSpec.EarleySpec
