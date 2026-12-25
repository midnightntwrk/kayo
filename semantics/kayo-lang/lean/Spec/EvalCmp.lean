module
public import Spec.EvalDecls
public import Spec.AstCmp
public import Spec.CheckCmp
public import Spec.ElaborateCmp
public import Spec.EvalBaseCmp
public import Spec.HelpersCmp
public import RegexSpec.AstCmp
public import RegexSpec.RegexCmp
public import Spec.LimitsCmp
public import Spec.TyformsCmp
public import Spec.UsefulnessCmp
public import Spec.VerifyCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
def __kayo_tag_EvalFlow : EvalFlow → Nat
  | .Ok _ => 0
  | .PropNone => 1
  | .PropErr _ => 2
  | .SelfTail _ => 3
  | .Refused _ => 4
  | .Incomplete _ => 5
def __kayo_cmp_EvalFlow (x y : EvalFlow) : Ordering :=
  match x with
  | .Ok a0 => match y with | .Ok b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_EvalFlow y)
  | .PropNone => match y with | .PropNone => Ordering.eq | _ => compare 1 (__kayo_tag_EvalFlow y)
  | .PropErr a0 => match y with | .PropErr b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_EvalFlow y)
  | .SelfTail a0 => match y with | .SelfTail b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_EvalFlow y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_EvalFlow y)
  | .Incomplete a0 => match y with | .Incomplete b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_EvalFlow y)
instance : KayoCmp EvalFlow := ⟨__kayo_cmp_EvalFlow⟩
instance : BEq EvalFlow := ⟨fun x y => __kayo_cmp_EvalFlow x y == .eq⟩
instance : KayoKeyOrd EvalFlow := ⟨fun x y => __kayo_cmp_EvalFlow x y == .lt⟩
def __kayo_cmp_FnMeasure (x y : FnMeasure) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp FnMeasure := ⟨__kayo_cmp_FnMeasure⟩
instance : BEq FnMeasure := ⟨fun x y => __kayo_cmp_FnMeasure x y == .eq⟩
instance : KayoKeyOrd FnMeasure := ⟨fun x y => __kayo_cmp_FnMeasure x y == .lt⟩
def __kayo_cmp_HookEntry (x y : HookEntry) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp HookEntry := ⟨__kayo_cmp_HookEntry⟩
instance : BEq HookEntry := ⟨fun x y => __kayo_cmp_HookEntry x y == .eq⟩
instance : KayoKeyOrd HookEntry := ⟨fun x y => __kayo_cmp_HookEntry x y == .lt⟩
def __kayo_cmp_SealedFn (x y : SealedFn) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp SealedFn := ⟨__kayo_cmp_SealedFn⟩
instance : BEq SealedFn := ⟨fun x y => __kayo_cmp_SealedFn x y == .eq⟩
instance : KayoKeyOrd SealedFn := ⟨fun x y => __kayo_cmp_SealedFn x y == .lt⟩
def __kayo_cmp_SealedRule (x y : SealedRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp SealedRule := ⟨__kayo_cmp_SealedRule⟩
instance : BEq SealedRule := ⟨fun x y => __kayo_cmp_SealedRule x y == .eq⟩
instance : KayoKeyOrd SealedRule := ⟨fun x y => __kayo_cmp_SealedRule x y == .lt⟩
def __kayo_cmp_SealedMachine (x y : SealedMachine) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp SealedMachine := ⟨__kayo_cmp_SealedMachine⟩
instance : BEq SealedMachine := ⟨fun x y => __kayo_cmp_SealedMachine x y == .eq⟩
instance : KayoKeyOrd SealedMachine := ⟨fun x y => __kayo_cmp_SealedMachine x y == .lt⟩
def __kayo_cmp_SealedMapping (x y : SealedMapping) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp SealedMapping := ⟨__kayo_cmp_SealedMapping⟩
instance : BEq SealedMapping := ⟨fun x y => __kayo_cmp_SealedMapping x y == .eq⟩
instance : KayoKeyOrd SealedMapping := ⟨fun x y => __kayo_cmp_SealedMapping x y == .lt⟩
def __kayo_cmp_EvalWorld (x y : EvalWorld) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (KayoCmp.kCmp a19 b19) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp EvalWorld := ⟨__kayo_cmp_EvalWorld⟩
instance : BEq EvalWorld := ⟨fun x y => __kayo_cmp_EvalWorld x y == .eq⟩
instance : KayoKeyOrd EvalWorld := ⟨fun x y => __kayo_cmp_EvalWorld x y == .lt⟩
def __kayo_cmp_GuardMemo (x y : GuardMemo) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp GuardMemo := ⟨__kayo_cmp_GuardMemo⟩
instance : BEq GuardMemo := ⟨fun x y => __kayo_cmp_GuardMemo x y == .eq⟩
instance : KayoKeyOrd GuardMemo := ⟨fun x y => __kayo_cmp_GuardMemo x y == .lt⟩
def __kayo_tag_RuleFireResult : RuleFireResult → Nat
  | .Fired _ _ => 0
  | .NotEnabled => 1
  | .Refused _ => 2
  | .Incomplete _ => 3
def __kayo_cmp_RuleFireResult (x y : RuleFireResult) : Ordering :=
  match x with
  | .Fired a0 a1 => match y with | .Fired b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_RuleFireResult y)
  | .NotEnabled => match y with | .NotEnabled => Ordering.eq | _ => compare 1 (__kayo_tag_RuleFireResult y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_RuleFireResult y)
  | .Incomplete a0 => match y with | .Incomplete b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_RuleFireResult y)
instance : KayoCmp RuleFireResult := ⟨__kayo_cmp_RuleFireResult⟩
instance : BEq RuleFireResult := ⟨fun x y => __kayo_cmp_RuleFireResult x y == .eq⟩
instance : KayoKeyOrd RuleFireResult := ⟨fun x y => __kayo_cmp_RuleFireResult x y == .lt⟩
def __kayo_tag_WhereOutcome : WhereOutcome → Nat
  | .Matched _ _ _ => 0
  | .Rollback => 1
  | .Refused _ => 2
  | .Incomplete _ => 3
def __kayo_cmp_WhereOutcome (x y : WhereOutcome) : Ordering :=
  match x with
  | .Matched a0 a1 a2 => match y with | .Matched b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_WhereOutcome y)
  | .Rollback => match y with | .Rollback => Ordering.eq | _ => compare 1 (__kayo_tag_WhereOutcome y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_WhereOutcome y)
  | .Incomplete a0 => match y with | .Incomplete b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_WhereOutcome y)
instance : KayoCmp WhereOutcome := ⟨__kayo_cmp_WhereOutcome⟩
instance : BEq WhereOutcome := ⟨fun x y => __kayo_cmp_WhereOutcome x y == .eq⟩
instance : KayoKeyOrd WhereOutcome := ⟨fun x y => __kayo_cmp_WhereOutcome x y == .lt⟩

end KayoSpec
