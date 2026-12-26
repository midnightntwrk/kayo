module
public import Spec.LimitsDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_Limits (x y : Limits) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Limits := ⟨__kayo_cmp_Limits⟩
def __kayo_cmp_Limits.beq (x y : Limits) : Bool :=
  match x, y with
  | .mk a0 a1 a2, .mk b0 b1 b2 => a0 == b0 && a1 == b1 && a2 == b2
theorem __kayo_cmp_Limits.beq_eq (x y : Limits) : __kayo_cmp_Limits.beq x y = (__kayo_cmp_Limits x y == .eq) := by
  cases x with | mk a0 a1 a2 =>
  cases y with | mk b0 b1 b2 =>
  simp only [__kayo_cmp_Limits.beq, __kayo_cmp_Limits, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> rfl
instance : BEq Limits := ⟨__kayo_cmp_Limits.beq⟩
instance : KayoKeyOrd Limits := ⟨fun x y => __kayo_cmp_Limits x y == .lt⟩

end KayoSpec
