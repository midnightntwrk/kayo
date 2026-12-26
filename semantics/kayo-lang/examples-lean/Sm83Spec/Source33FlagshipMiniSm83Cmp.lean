module
public import Sm83Spec.Source33FlagshipMiniSm83Decls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.Sm83Spec
def __kayo_cmp_CpuEvent (x y : CpuEvent) : Ordering :=
  match x with
  | .Tick a0 => match y with | .Tick b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp CpuEvent := ⟨__kayo_cmp_CpuEvent⟩
def __kayo_cmp_CpuEvent.beq (x y : CpuEvent) : Bool :=
  match x, y with
  | .Tick a0, .Tick b0 => a0 == b0
theorem __kayo_cmp_CpuEvent.beq_eq (x y : CpuEvent) : __kayo_cmp_CpuEvent.beq x y = (__kayo_cmp_CpuEvent x y == .eq) := by
  cases x with | Tick a0 =>
  cases y with | Tick b0 =>
  simp only [__kayo_cmp_CpuEvent.beq, __kayo_cmp_CpuEvent, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
instance : BEq CpuEvent := ⟨__kayo_cmp_CpuEvent.beq⟩
instance : KayoKeyOrd CpuEvent := ⟨fun x y => __kayo_cmp_CpuEvent x y == .lt⟩
def __kayo_tag_Op : Op → Nat
  | .Nop => 0
  | .Ld _ _ => 1
  | .Add _ => 2
def __kayo_cmp_Op (x y : Op) : Ordering :=
  match x with
  | .Nop => match y with | .Nop => Ordering.eq | _ => compare 0 (__kayo_tag_Op y)
  | .Ld a0 a1 => match y with | .Ld b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_Op y)
  | .Add a0 => match y with | .Add b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Op y)
instance : KayoCmp Op := ⟨__kayo_cmp_Op⟩
instance : BEq Op := ⟨fun x y => __kayo_cmp_Op x y == .eq⟩
instance : KayoKeyOrd Op := ⟨fun x y => __kayo_cmp_Op x y == .lt⟩

end KayoSpec.Sm83Spec
