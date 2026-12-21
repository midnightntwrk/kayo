module
public import IrSpec.EvalFullDecls
public import IrSpec.CoreAstCmp
public import IrSpec.EvalCoreCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_tag_FireOutcome : FireOutcome → Nat
  | .Fired _ => 0
  | .NotEnabled => 1
  | .Refused _ => 2
def __kayo_cmp_FireOutcome (x y : FireOutcome) : Ordering :=
  match x with
  | .Fired a0 => match y with | .Fired b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_FireOutcome y)
  | .NotEnabled => match y with | .NotEnabled => Ordering.eq | _ => compare 1 (__kayo_tag_FireOutcome y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_FireOutcome y)
instance : KayoCmp FireOutcome := ⟨__kayo_cmp_FireOutcome⟩
instance : BEq FireOutcome := ⟨fun x y => __kayo_cmp_FireOutcome x y == .eq⟩
instance : KayoKeyOrd FireOutcome := ⟨fun x y => __kayo_cmp_FireOutcome x y == .lt⟩
def __kayo_tag_StepValue : StepValue → Nat
  | .Done _ => 0
  | .Skip => 1
  | .Fail _ => 2
def __kayo_cmp_StepValue (x y : StepValue) : Ordering :=
  match x with
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_StepValue y)
  | .Skip => match y with | .Skip => Ordering.eq | _ => compare 1 (__kayo_tag_StepValue y)
  | .Fail a0 => match y with | .Fail b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_StepValue y)
instance : KayoCmp StepValue := ⟨__kayo_cmp_StepValue⟩
instance : BEq StepValue := ⟨fun x y => __kayo_cmp_StepValue x y == .eq⟩
instance : KayoKeyOrd StepValue := ⟨fun x y => __kayo_cmp_StepValue x y == .lt⟩
def __kayo_tag_WhereStep : WhereStep → Nat
  | .Matched _ _ => 0
  | .Rollback => 1
  | .Refused _ => 2
def __kayo_cmp_WhereStep (x y : WhereStep) : Ordering :=
  match x with
  | .Matched a0 a1 => match y with | .Matched b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_WhereStep y)
  | .Rollback => match y with | .Rollback => Ordering.eq | _ => compare 1 (__kayo_tag_WhereStep y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_WhereStep y)
instance : KayoCmp WhereStep := ⟨__kayo_cmp_WhereStep⟩
instance : BEq WhereStep := ⟨fun x y => __kayo_cmp_WhereStep x y == .eq⟩
instance : KayoKeyOrd WhereStep := ⟨fun x y => __kayo_cmp_WhereStep x y == .lt⟩

end KayoSpec.IrSpec
