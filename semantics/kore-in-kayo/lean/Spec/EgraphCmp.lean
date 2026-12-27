module
public import Spec.EgraphDecls
public import Spec.TheoryCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_ENode : ENode → Nat
  | .App _ _ _ => 0
  | .Dv _ _ => 1
  | .Var _ _ => 2
  | .Bottom _ => 3
  | .Top _ => 4
  | .Opaque _ => 5
def __kayo_cmp_ENode (x y : ENode) : Ordering :=
  match x with
  | .App a0 a1 a2 => match y with | .App b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_ENode y)
  | .Dv a0 a1 => match y with | .Dv b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_ENode y)
  | .Var a0 a1 => match y with | .Var b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_ENode y)
  | .Bottom a0 => match y with | .Bottom b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_ENode y)
  | .Top a0 => match y with | .Top b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_ENode y)
  | .Opaque a0 => match y with | .Opaque b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_ENode y)
instance : KayoCmp ENode := ⟨__kayo_cmp_ENode⟩
instance : BEq ENode := ⟨fun x y => __kayo_cmp_ENode x y == .eq⟩
instance : KayoKeyOrd ENode := ⟨fun x y => __kayo_cmp_ENode x y == .lt⟩
def __kayo_cmp_EgEntry (x y : EgEntry) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp EgEntry := ⟨__kayo_cmp_EgEntry⟩
instance : BEq EgEntry := ⟨fun x y => __kayo_cmp_EgEntry x y == .eq⟩
instance : KayoKeyOrd EgEntry := ⟨fun x y => __kayo_cmp_EgEntry x y == .lt⟩
def __kayo_cmp_ClassInfo (x y : ClassInfo) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ClassInfo := ⟨__kayo_cmp_ClassInfo⟩
instance : BEq ClassInfo := ⟨fun x y => __kayo_cmp_ClassInfo x y == .eq⟩
instance : KayoKeyOrd ClassInfo := ⟨fun x y => __kayo_cmp_ClassInfo x y == .lt⟩
def __kayo_cmp_EGraph (x y : EGraph) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (KayoCmp.kCmp a11 b11) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp EGraph := ⟨__kayo_cmp_EGraph⟩
instance : BEq EGraph := ⟨fun x y => __kayo_cmp_EGraph x y == .eq⟩
instance : KayoKeyOrd EGraph := ⟨fun x y => __kayo_cmp_EGraph x y == .lt⟩
def __kayo_tag_EgMode : EgMode → Nat
  | .CcOnly => 0
  | .Facts => 1
  | .Ground => 2
def __kayo_cmp_EgMode (x y : EgMode) : Ordering :=
  compare (__kayo_tag_EgMode x) (__kayo_tag_EgMode y)
instance : KayoCmp EgMode := ⟨__kayo_cmp_EgMode⟩
def __kayo_cmp_EgMode.beq (x y : EgMode) : Bool := __kayo_tag_EgMode x == __kayo_tag_EgMode y
theorem __kayo_cmp_EgMode.beq_eq (x y : EgMode) : __kayo_cmp_EgMode.beq x y = (__kayo_cmp_EgMode x y == .eq) := Std.compare_beq_eq_beq.symm
instance : BEq EgMode := ⟨__kayo_cmp_EgMode.beq⟩
instance : KayoKeyOrd EgMode := ⟨fun x y => __kayo_cmp_EgMode x y == .lt⟩
def __kayo_cmp_SemPolicy (x y : SemPolicy) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (KayoCmp.kCmp a21 b21) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp SemPolicy := ⟨__kayo_cmp_SemPolicy⟩
instance : BEq SemPolicy := ⟨fun x y => __kayo_cmp_SemPolicy x y == .eq⟩
instance : KayoKeyOrd SemPolicy := ⟨fun x y => __kayo_cmp_SemPolicy x y == .lt⟩
def __kayo_tag_InternFrame : InternFrame → Nat
  | .Visit _ => 0
  | .BuildApp _ _ _ _ => 1
def __kayo_cmp_InternFrame (x y : InternFrame) : Ordering :=
  match x with
  | .Visit a0 => match y with | .Visit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_InternFrame y)
  | .BuildApp a0 a1 a2 a3 => match y with | .BuildApp b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_InternFrame y)
instance : KayoCmp InternFrame := ⟨__kayo_cmp_InternFrame⟩
instance : BEq InternFrame := ⟨fun x y => __kayo_cmp_InternFrame x y == .eq⟩
instance : KayoKeyOrd InternFrame := ⟨fun x y => __kayo_cmp_InternFrame x y == .lt⟩

end KayoSpec
