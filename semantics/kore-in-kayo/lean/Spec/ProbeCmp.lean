module
public import Spec.ProbeDecls
public import Spec.AnywhereCmp
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
public import Spec.ConditionalCmp
public import Spec.EvalCmp
public import Spec.FactsCmp
public import Spec.FamiliesCmp
public import Spec.HookViewsCmp
public import Spec.HooksCmp
public import Spec.LooseCmp
public import Spec.MatchingCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
public import Spec.PointsCmp
public import Spec.RefuteCmp
public import Spec.RefuteGroundCmp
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
def __kayo_cmp_Ask (x y : Ask) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Ask := ⟨__kayo_cmp_Ask⟩
instance : BEq Ask := ⟨fun x y => __kayo_cmp_Ask x y == .eq⟩
instance : KayoKeyOrd Ask := ⟨fun x y => __kayo_cmp_Ask x y == .lt⟩
def __kayo_cmp_Loose (x y : Loose) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Loose := ⟨__kayo_cmp_Loose⟩
instance : BEq Loose := ⟨fun x y => __kayo_cmp_Loose x y == .eq⟩
instance : KayoKeyOrd Loose := ⟨fun x y => __kayo_cmp_Loose x y == .lt⟩
def __kayo_cmp_Named (x y : Named) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Named := ⟨__kayo_cmp_Named⟩
instance : BEq Named := ⟨fun x y => __kayo_cmp_Named x y == .eq⟩
instance : KayoKeyOrd Named := ⟨fun x y => __kayo_cmp_Named x y == .lt⟩
def __kayo_cmp_Point (x y : Point) : Ordering :=
  match x with
  | .Point a0 a1 a2 a3 => match y with | .Point b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Point := ⟨__kayo_cmp_Point⟩
instance : BEq Point := ⟨fun x y => __kayo_cmp_Point x y == .eq⟩
instance : KayoKeyOrd Point := ⟨fun x y => __kayo_cmp_Point x y == .lt⟩
def __kayo_tag_Probe : Probe → Nat
  | .Settled _ => 0
  | .Refused => 1
  | .Unknown => 2
def __kayo_cmp_Probe (x y : Probe) : Ordering :=
  match x with
  | .Settled a0 => match y with | .Settled b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Probe y)
  | .Refused => match y with | .Refused => Ordering.eq | _ => compare 1 (__kayo_tag_Probe y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 2 (__kayo_tag_Probe y)
instance : KayoCmp Probe := ⟨__kayo_cmp_Probe⟩
instance : BEq Probe := ⟨fun x y => __kayo_cmp_Probe x y == .eq⟩
instance : KayoKeyOrd Probe := ⟨fun x y => __kayo_cmp_Probe x y == .lt⟩
def __kayo_cmp_Seen (x y : Seen) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Seen := ⟨__kayo_cmp_Seen⟩
instance : BEq Seen := ⟨fun x y => __kayo_cmp_Seen x y == .eq⟩
instance : KayoKeyOrd Seen := ⟨fun x y => __kayo_cmp_Seen x y == .lt⟩
def __kayo_cmp_Traits (x y : Traits) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (KayoCmp.kCmp a12 b12) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Traits := ⟨__kayo_cmp_Traits⟩
instance : BEq Traits := ⟨fun x y => __kayo_cmp_Traits x y == .eq⟩
instance : KayoKeyOrd Traits := ⟨fun x y => __kayo_cmp_Traits x y == .lt⟩

end KayoSpec
