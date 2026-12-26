module
public import Spec.ConditionalDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
public import Spec.EvalCmp
public import Spec.FactsCmp
public import Spec.HookViewsCmp
public import Spec.HooksCmp
public import Spec.LooseCmp
public import Spec.MatchingCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
public import Spec.RefuteCmp
public import Spec.RefuteHooksCmp
public import Spec.SignatureCmp
public import Spec.TheoryCmp
public import Spec.UnwrittenCmp
public import Spec.ValidateCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_CnOpen : CnOpen → Nat
  | .Side _ => 0
  | .Req _ => 1
  | .Told _ => 2
def __kayo_cmp_CnOpen (x y : CnOpen) : Ordering :=
  match x with
  | .Side a0 => match y with | .Side b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CnOpen y)
  | .Req a0 => match y with | .Req b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CnOpen y)
  | .Told a0 => match y with | .Told b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CnOpen y)
instance : KayoCmp CnOpen := ⟨__kayo_cmp_CnOpen⟩
instance : BEq CnOpen := ⟨fun x y => __kayo_cmp_CnOpen x y == .eq⟩
instance : KayoKeyOrd CnOpen := ⟨fun x y => __kayo_cmp_CnOpen x y == .lt⟩
def __kayo_cmp_CnState (x y : CnState) : Ordering :=
  match x with
  | .At a0 a1 a2 => match y with | .At b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CnState := ⟨__kayo_cmp_CnState⟩
instance : BEq CnState := ⟨fun x y => __kayo_cmp_CnState x y == .eq⟩
instance : KayoKeyOrd CnState := ⟨fun x y => __kayo_cmp_CnState x y == .lt⟩
def __kayo_tag_CnVerdict : CnVerdict → Nat
  | .Taken => 0
  | .Held _ => 1
  | .Cut => 2
  | .Fires => 3
  | .Unknown => 4
  | .Bail => 5
def __kayo_cmp_CnVerdict (x y : CnVerdict) : Ordering :=
  match x with
  | .Taken => match y with | .Taken => Ordering.eq | _ => compare 0 (__kayo_tag_CnVerdict y)
  | .Held a0 => match y with | .Held b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CnVerdict y)
  | .Cut => match y with | .Cut => Ordering.eq | _ => compare 2 (__kayo_tag_CnVerdict y)
  | .Fires => match y with | .Fires => Ordering.eq | _ => compare 3 (__kayo_tag_CnVerdict y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 4 (__kayo_tag_CnVerdict y)
  | .Bail => match y with | .Bail => Ordering.eq | _ => compare 5 (__kayo_tag_CnVerdict y)
instance : KayoCmp CnVerdict := ⟨__kayo_cmp_CnVerdict⟩
instance : BEq CnVerdict := ⟨fun x y => __kayo_cmp_CnVerdict x y == .eq⟩
instance : KayoKeyOrd CnVerdict := ⟨fun x y => __kayo_cmp_CnVerdict x y == .lt⟩
def __kayo_tag_CnVisit : CnVisit → Nat
  | .Final _ => 0
  | .Next _ _ => 1
  | .Stop => 2
def __kayo_cmp_CnVisit (x y : CnVisit) : Ordering :=
  match x with
  | .Final a0 => match y with | .Final b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CnVisit y)
  | .Next a0 a1 => match y with | .Next b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CnVisit y)
  | .Stop => match y with | .Stop => Ordering.eq | _ => compare 2 (__kayo_tag_CnVisit y)
instance : KayoCmp CnVisit := ⟨__kayo_cmp_CnVisit⟩
instance : BEq CnVisit := ⟨fun x y => __kayo_cmp_CnVisit x y == .eq⟩
instance : KayoKeyOrd CnVisit := ⟨fun x y => __kayo_cmp_CnVisit x y == .lt⟩
def __kayo_tag_CnWalk : CnWalk → Nat
  | .Walked _ _ _ => 0
  | .Halted => 1
def __kayo_cmp_CnWalk (x y : CnWalk) : Ordering :=
  match x with
  | .Walked a0 a1 a2 => match y with | .Walked b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_CnWalk y)
  | .Halted => match y with | .Halted => Ordering.eq | _ => compare 1 (__kayo_tag_CnWalk y)
instance : KayoCmp CnWalk := ⟨__kayo_cmp_CnWalk⟩
instance : BEq CnWalk := ⟨fun x y => __kayo_cmp_CnWalk x y == .eq⟩
instance : KayoKeyOrd CnWalk := ⟨fun x y => __kayo_cmp_CnWalk x y == .lt⟩
def __kayo_cmp_Fired (x y : Fired) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Fired := ⟨__kayo_cmp_Fired⟩
instance : BEq Fired := ⟨fun x y => __kayo_cmp_Fired x y == .eq⟩
instance : KayoKeyOrd Fired := ⟨fun x y => __kayo_cmp_Fired x y == .lt⟩
def __kayo_tag_Varied : Varied → Nat
  | .Same => 0
  | .Parts => 1
  | .Unsettled => 2
def __kayo_cmp_Varied (x y : Varied) : Ordering :=
  compare (__kayo_tag_Varied x) (__kayo_tag_Varied y)
instance : KayoCmp Varied := ⟨__kayo_cmp_Varied⟩
instance : BEq Varied := ⟨fun x y => __kayo_cmp_Varied x y == .eq⟩
instance : KayoKeyOrd Varied := ⟨fun x y => __kayo_cmp_Varied x y == .lt⟩

end KayoSpec
