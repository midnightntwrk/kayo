module
public import Spec.ProbeDecls
public import Spec.ConditionalCmp
public import Spec.FamiliesCmp
public import Spec.RefuteGroundCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_Diff : Diff → Nat
  | .Same => 0
  | .NamingOnly => 1
  | .Parts => 2
  | .Unsure _ => 3
def __kayo_cmp_Diff (x y : Diff) : Ordering :=
  match x with
  | .Same => match y with | .Same => Ordering.eq | _ => compare 0 (__kayo_tag_Diff y)
  | .NamingOnly => match y with | .NamingOnly => Ordering.eq | _ => compare 1 (__kayo_tag_Diff y)
  | .Parts => match y with | .Parts => Ordering.eq | _ => compare 2 (__kayo_tag_Diff y)
  | .Unsure a0 => match y with | .Unsure b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_Diff y)
instance : KayoCmp Diff := ⟨__kayo_cmp_Diff⟩
instance : BEq Diff := ⟨fun x y => __kayo_cmp_Diff x y == .eq⟩
instance : KayoKeyOrd Diff := ⟨fun x y => __kayo_cmp_Diff x y == .lt⟩
def __kayo_tag_PatKind : PatKind → Nat
  | .HasHook => 0
  | .WritesInf => 1
  | .CeilOrLoose => 2
  | .BoolDv => 3
  | .AnyLoose => 4
  | .LooseNonNameless => 5
  | .CeilLoose => 6
  | .TokenDv => 7
  | .MayLackVal => 8
  | .CastsToIo => 9
def __kayo_cmp_PatKind (x y : PatKind) : Ordering :=
  compare (__kayo_tag_PatKind x) (__kayo_tag_PatKind y)
instance : KayoCmp PatKind := ⟨__kayo_cmp_PatKind⟩
def __kayo_cmp_PatKind.beq (x y : PatKind) : Bool := __kayo_tag_PatKind x == __kayo_tag_PatKind y
theorem __kayo_cmp_PatKind.beq_eq (x y : PatKind) : __kayo_cmp_PatKind.beq x y = (__kayo_cmp_PatKind x y == .eq) := Std.compare_beq_eq_beq.symm
instance : BEq PatKind := ⟨__kayo_cmp_PatKind.beq⟩
instance : KayoKeyOrd PatKind := ⟨fun x y => __kayo_cmp_PatKind x y == .lt⟩
def __kayo_cmp_Ready (x y : Ready) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Ready := ⟨__kayo_cmp_Ready⟩
instance : BEq Ready := ⟨fun x y => __kayo_cmp_Ready x y == .eq⟩
instance : KayoKeyOrd Ready := ⟨fun x y => __kayo_cmp_Ready x y == .lt⟩
def __kayo_cmp_Prepared (x y : Prepared) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Prepared := ⟨__kayo_cmp_Prepared⟩
instance : BEq Prepared := ⟨fun x y => __kayo_cmp_Prepared x y == .eq⟩
instance : KayoKeyOrd Prepared := ⟨fun x y => __kayo_cmp_Prepared x y == .lt⟩
def __kayo_tag_Probe : Probe → Nat
  | .Settled _ => 0
  | .Refused => 1
  | .Unknown _ => 2
def __kayo_cmp_Probe (x y : Probe) : Ordering :=
  match x with
  | .Settled a0 => match y with | .Settled b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Probe y)
  | .Refused => match y with | .Refused => Ordering.eq | _ => compare 1 (__kayo_tag_Probe y)
  | .Unknown a0 => match y with | .Unknown b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Probe y)
instance : KayoCmp Probe := ⟨__kayo_cmp_Probe⟩
instance : BEq Probe := ⟨fun x y => __kayo_cmp_Probe x y == .eq⟩
instance : KayoKeyOrd Probe := ⟨fun x y => __kayo_cmp_Probe x y == .lt⟩
def __kayo_cmp_SweepState (x y : SweepState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp SweepState := ⟨__kayo_cmp_SweepState⟩
instance : BEq SweepState := ⟨fun x y => __kayo_cmp_SweepState x y == .eq⟩
instance : KayoKeyOrd SweepState := ⟨fun x y => __kayo_cmp_SweepState x y == .lt⟩
def __kayo_cmp_Traits (x y : Traits) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (match (KayoCmp.kCmp a21 b21) with | .eq => (match (KayoCmp.kCmp a22 b22) with | .eq => (match (KayoCmp.kCmp a23 b23) with | .eq => (match (KayoCmp.kCmp a24 b24) with | .eq => (match (KayoCmp.kCmp a25 b25) with | .eq => (match (KayoCmp.kCmp a26 b26) with | .eq => (match (KayoCmp.kCmp a27 b27) with | .eq => (match (KayoCmp.kCmp a28 b28) with | .eq => (match (KayoCmp.kCmp a29 b29) with | .eq => (match (KayoCmp.kCmp a30 b30) with | .eq => (match (KayoCmp.kCmp a31 b31) with | .eq => (match (KayoCmp.kCmp a32 b32) with | .eq => (match (KayoCmp.kCmp a33 b33) with | .eq => (match (KayoCmp.kCmp a34 b34) with | .eq => (match (KayoCmp.kCmp a35 b35) with | .eq => (match (KayoCmp.kCmp a36 b36) with | .eq => (match (KayoCmp.kCmp a37 b37) with | .eq => (match (KayoCmp.kCmp a38 b38) with | .eq => (match (KayoCmp.kCmp a39 b39) with | .eq => (match (KayoCmp.kCmp a40 b40) with | .eq => (KayoCmp.kCmp a41 b41) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Traits := ⟨__kayo_cmp_Traits⟩
instance : BEq Traits := ⟨fun x y => __kayo_cmp_Traits x y == .eq⟩
instance : KayoKeyOrd Traits := ⟨fun x y => __kayo_cmp_Traits x y == .lt⟩

end KayoSpec
