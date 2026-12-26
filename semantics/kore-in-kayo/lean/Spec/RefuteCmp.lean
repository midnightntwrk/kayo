module
public import Spec.RefuteDecls
public import Spec.AstCmp
public import Spec.BuiltinsCollCmp
public import Spec.BuiltinsFloatCmp
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsJsonCmp
public import Spec.BuiltinsRangemapCmp
public import Spec.BuiltinsScalarCmp
public import Spec.BuiltinsWorldCmp
public import Spec.EvalCmp
public import Spec.HookViewsCmp
public import Spec.HooksCmp
public import Spec.LooseCmp
public import Spec.MatchingCmp
public import Spec.MintWidthCmp
public import Spec.NormalizeCmp
public import Spec.OverloadCmp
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
def __kayo_cmp_RfKb (x y : RfKb) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (match (KayoCmp.kCmp a21 b21) with | .eq => (match (KayoCmp.kCmp a22 b22) with | .eq => (match (KayoCmp.kCmp a23 b23) with | .eq => (match (KayoCmp.kCmp a24 b24) with | .eq => (match (KayoCmp.kCmp a25 b25) with | .eq => (match (KayoCmp.kCmp a26 b26) with | .eq => (KayoCmp.kCmp a27 b27) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp RfKb := ⟨__kayo_cmp_RfKb⟩
instance : BEq RfKb := ⟨fun x y => __kayo_cmp_RfKb x y == .eq⟩
instance : KayoKeyOrd RfKb := ⟨fun x y => __kayo_cmp_RfKb x y == .lt⟩
def __kayo_tag_RfEqv : RfEqv → Nat
  | .Fixed _ => 0
  | .Unsure => 1
def __kayo_cmp_RfEqv (x y : RfEqv) : Ordering :=
  match x with
  | .Fixed a0 => match y with | .Fixed b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_RfEqv y)
  | .Unsure => match y with | .Unsure => Ordering.eq | _ => compare 1 (__kayo_tag_RfEqv y)
instance : KayoCmp RfEqv := ⟨__kayo_cmp_RfEqv⟩
instance : BEq RfEqv := ⟨fun x y => __kayo_cmp_RfEqv x y == .eq⟩
instance : KayoKeyOrd RfEqv := ⟨fun x y => __kayo_cmp_RfEqv x y == .lt⟩
def __kayo_tag_RfFinding : RfFinding → Nat
  | .Clash _ _ _ => 0
  | .Many _ _ => 1
def __kayo_cmp_RfFinding (x y : RfFinding) : Ordering :=
  match x with
  | .Clash a0 a1 a2 => match y with | .Clash b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_RfFinding y)
  | .Many a0 a1 => match y with | .Many b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_RfFinding y)
instance : KayoCmp RfFinding := ⟨__kayo_cmp_RfFinding⟩
instance : BEq RfFinding := ⟨fun x y => __kayo_cmp_RfFinding x y == .eq⟩
instance : KayoKeyOrd RfFinding := ⟨fun x y => __kayo_cmp_RfFinding x y == .lt⟩
def __kayo_cmp_RfGd (x y : RfGd) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp RfGd := ⟨__kayo_cmp_RfGd⟩
instance : BEq RfGd := ⟨fun x y => __kayo_cmp_RfGd x y == .eq⟩
instance : KayoKeyOrd RfGd := ⟨fun x y => __kayo_cmp_RfGd x y == .lt⟩
def __kayo_tag_RfHit : RfHit → Nat
  | .Applies _ => 0
  | .Off => 1
  | .Unknown => 2
def __kayo_cmp_RfHit (x y : RfHit) : Ordering :=
  match x with
  | .Applies a0 => match y with | .Applies b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_RfHit y)
  | .Off => match y with | .Off => Ordering.eq | _ => compare 1 (__kayo_tag_RfHit y)
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 2 (__kayo_tag_RfHit y)
instance : KayoCmp RfHit := ⟨__kayo_cmp_RfHit⟩
instance : BEq RfHit := ⟨fun x y => __kayo_cmp_RfHit x y == .eq⟩
instance : KayoKeyOrd RfHit := ⟨fun x y => __kayo_cmp_RfHit x y == .lt⟩
def __kayo_cmp_RfLapse (x y : RfLapse) : Ordering :=
  match x with
  | .Lapse a0 a1 => match y with | .Lapse b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp RfLapse := ⟨__kayo_cmp_RfLapse⟩
instance : BEq RfLapse := ⟨fun x y => __kayo_cmp_RfLapse x y == .eq⟩
instance : KayoKeyOrd RfLapse := ⟨fun x y => __kayo_cmp_RfLapse x y == .lt⟩
def __kayo_cmp_RfRoute (x y : RfRoute) : Ordering :=
  match x with
  | .RfRoute a0 a1 => match y with | .RfRoute b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp RfRoute := ⟨__kayo_cmp_RfRoute⟩
instance : BEq RfRoute := ⟨fun x y => __kayo_cmp_RfRoute x y == .eq⟩
instance : KayoKeyOrd RfRoute := ⟨fun x y => __kayo_cmp_RfRoute x y == .lt⟩

end KayoSpec
