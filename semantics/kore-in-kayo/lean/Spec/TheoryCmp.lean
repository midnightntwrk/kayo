module
public import Spec.TheoryDecls
public import Spec.OverloadCmp
public import Spec.ValidateCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_AliasDef (x y : AliasDef) : Ordering :=
  match x with
  | .Alias a0 a1 a2 => match y with | .Alias b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp AliasDef := ⟨__kayo_cmp_AliasDef⟩
instance : BEq AliasDef := ⟨fun x y => __kayo_cmp_AliasDef x y == .eq⟩
instance : KayoKeyOrd AliasDef := ⟨fun x y => __kayo_cmp_AliasDef x y == .lt⟩
def __kayo_cmp_Coll (x y : Coll) : Ordering :=
  match x with
  | .Coll a0 a1 a2 a3 => match y with | .Coll b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Coll := ⟨__kayo_cmp_Coll⟩
def __kayo_cmp_Coll.beq (x y : Coll) : Bool :=
  match x, y with
  | .Coll a0 a1 a2 a3, .Coll b0 b1 b2 b3 => a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3
theorem __kayo_cmp_Coll.beq_eq (x y : Coll) : __kayo_cmp_Coll.beq x y = (__kayo_cmp_Coll x y == .eq) := by
  cases x with | Coll a0 a1 a2 a3 =>
  cases y with | Coll b0 b1 b2 b3 =>
  simp only [__kayo_cmp_Coll.beq, __kayo_cmp_Coll, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> try rfl
  cases compare a2 b2 <;> rfl
instance : BEq Coll := ⟨__kayo_cmp_Coll.beq⟩
instance : KayoKeyOrd Coll := ⟨fun x y => __kayo_cmp_Coll x y == .lt⟩
def __kayo_cmp_BaseTheory (x y : BaseTheory) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (match (KayoCmp.kCmp a21 b21) with | .eq => (match (KayoCmp.kCmp a22 b22) with | .eq => (match (KayoCmp.kCmp a23 b23) with | .eq => (match (KayoCmp.kCmp a24 b24) with | .eq => (match (KayoCmp.kCmp a25 b25) with | .eq => (match (KayoCmp.kCmp a26 b26) with | .eq => (KayoCmp.kCmp a27 b27) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp BaseTheory := ⟨__kayo_cmp_BaseTheory⟩
instance : BEq BaseTheory := ⟨fun x y => __kayo_cmp_BaseTheory x y == .eq⟩
instance : KayoKeyOrd BaseTheory := ⟨fun x y => __kayo_cmp_BaseTheory x y == .lt⟩
def __kayo_tag_Prio : Prio → Nat
  | .Known _ => 0
  | .Unknown _ => 1
def __kayo_cmp_Prio (x y : Prio) : Ordering :=
  match x with
  | .Known a0 => match y with | .Known b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Prio y)
  | .Unknown a0 => match y with | .Unknown b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Prio y)
instance : KayoCmp Prio := ⟨__kayo_cmp_Prio⟩
instance : BEq Prio := ⟨fun x y => __kayo_cmp_Prio x y == .eq⟩
instance : KayoKeyOrd Prio := ⟨fun x y => __kayo_cmp_Prio x y == .lt⟩
def __kayo_cmp_Eqn (x y : Eqn) : Ordering :=
  match x with
  | .Eqn a0 a1 a2 a3 a4 => match y with | .Eqn b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Eqn := ⟨__kayo_cmp_Eqn⟩
instance : BEq Eqn := ⟨fun x y => __kayo_cmp_Eqn x y == .eq⟩
instance : KayoKeyOrd Eqn := ⟨fun x y => __kayo_cmp_Eqn x y == .lt⟩
def __kayo_cmp_Rule (x y : Rule) : Ordering :=
  match x with
  | .Rule a0 a1 a2 a3 a4 a5 => match y with | .Rule b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Rule := ⟨__kayo_cmp_Rule⟩
instance : BEq Rule := ⟨fun x y => __kayo_cmp_Rule x y == .eq⟩
instance : KayoKeyOrd Rule := ⟨fun x y => __kayo_cmp_Rule x y == .lt⟩
def __kayo_cmp_Theory (x y : Theory) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (match (KayoCmp.kCmp a15 b15) with | .eq => (match (KayoCmp.kCmp a16 b16) with | .eq => (match (KayoCmp.kCmp a17 b17) with | .eq => (match (KayoCmp.kCmp a18 b18) with | .eq => (match (KayoCmp.kCmp a19 b19) with | .eq => (match (KayoCmp.kCmp a20 b20) with | .eq => (match (KayoCmp.kCmp a21 b21) with | .eq => (match (KayoCmp.kCmp a22 b22) with | .eq => (match (KayoCmp.kCmp a23 b23) with | .eq => (match (KayoCmp.kCmp a24 b24) with | .eq => (match (KayoCmp.kCmp a25 b25) with | .eq => (match (KayoCmp.kCmp a26 b26) with | .eq => (match (KayoCmp.kCmp a27 b27) with | .eq => (match (KayoCmp.kCmp a28 b28) with | .eq => (match (KayoCmp.kCmp a29 b29) with | .eq => (match (KayoCmp.kCmp a30 b30) with | .eq => (match (KayoCmp.kCmp a31 b31) with | .eq => (match (KayoCmp.kCmp a32 b32) with | .eq => (match (KayoCmp.kCmp a33 b33) with | .eq => (match (KayoCmp.kCmp a34 b34) with | .eq => (match (KayoCmp.kCmp a35 b35) with | .eq => (match (KayoCmp.kCmp a36 b36) with | .eq => (match (KayoCmp.kCmp a37 b37) with | .eq => (match (KayoCmp.kCmp a38 b38) with | .eq => (match (KayoCmp.kCmp a39 b39) with | .eq => (match (KayoCmp.kCmp a40 b40) with | .eq => (match (KayoCmp.kCmp a41 b41) with | .eq => (match (KayoCmp.kCmp a42 b42) with | .eq => (match (KayoCmp.kCmp a43 b43) with | .eq => (match (KayoCmp.kCmp a44 b44) with | .eq => (match (KayoCmp.kCmp a45 b45) with | .eq => (match (KayoCmp.kCmp a46 b46) with | .eq => (match (KayoCmp.kCmp a47 b47) with | .eq => (match (KayoCmp.kCmp a48 b48) with | .eq => (match (KayoCmp.kCmp a49 b49) with | .eq => (match (KayoCmp.kCmp a50 b50) with | .eq => (match (KayoCmp.kCmp a51 b51) with | .eq => (match (KayoCmp.kCmp a52 b52) with | .eq => (match (KayoCmp.kCmp a53 b53) with | .eq => (match (KayoCmp.kCmp a54 b54) with | .eq => (match (KayoCmp.kCmp a55 b55) with | .eq => (KayoCmp.kCmp a56 b56) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Theory := ⟨__kayo_cmp_Theory⟩
instance : BEq Theory := ⟨fun x y => __kayo_cmp_Theory x y == .eq⟩
instance : KayoKeyOrd Theory := ⟨fun x y => __kayo_cmp_Theory x y == .lt⟩
def __kayo_tag_Built : Built → Nat
  | .Ready _ _ => 0
  | .Stop _ => 1
def __kayo_cmp_Built (x y : Built) : Ordering :=
  match x with
  | .Ready a0 a1 => match y with | .Ready b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_Built y)
  | .Stop a0 => match y with | .Stop b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Built y)
instance : KayoCmp Built := ⟨__kayo_cmp_Built⟩
instance : BEq Built := ⟨fun x y => __kayo_cmp_Built x y == .eq⟩
instance : KayoKeyOrd Built := ⟨fun x y => __kayo_cmp_Built x y == .lt⟩
def __kayo_cmp_Collected (x y : Collected) : Ordering :=
  match x with
  | .Collected a0 a1 a2 a3 a4 a5 => match y with | .Collected b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Collected := ⟨__kayo_cmp_Collected⟩
instance : BEq Collected := ⟨fun x y => __kayo_cmp_Collected x y == .eq⟩
instance : KayoKeyOrd Collected := ⟨fun x y => __kayo_cmp_Collected x y == .lt⟩
def __kayo_cmp_Reader (x y : Reader) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (KayoCmp.kCmp a12 b12) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Reader := ⟨__kayo_cmp_Reader⟩
instance : BEq Reader := ⟨fun x y => __kayo_cmp_Reader x y == .eq⟩
instance : KayoKeyOrd Reader := ⟨fun x y => __kayo_cmp_Reader x y == .lt⟩
def __kayo_tag_Shape : Shape → Nat
  | .RuleShape _ => 0
  | .EqnShape _ _ => 1
  | .Known _ => 2
  | .Contradiction => 3
  | .Unread _ => 4
def __kayo_cmp_Shape (x y : Shape) : Ordering :=
  match x with
  | .RuleShape a0 => match y with | .RuleShape b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Shape y)
  | .EqnShape a0 a1 => match y with | .EqnShape b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_Shape y)
  | .Known a0 => match y with | .Known b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Shape y)
  | .Contradiction => match y with | .Contradiction => Ordering.eq | _ => compare 3 (__kayo_tag_Shape y)
  | .Unread a0 => match y with | .Unread b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_Shape y)
instance : KayoCmp Shape := ⟨__kayo_cmp_Shape⟩
instance : BEq Shape := ⟨fun x y => __kayo_cmp_Shape x y == .eq⟩
instance : KayoKeyOrd Shape := ⟨fun x y => __kayo_cmp_Shape x y == .lt⟩

end KayoSpec
