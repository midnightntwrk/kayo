module
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_KoreSort : KoreSort → Nat
  | .Var _ => 0
  | .App _ _ => 1
mutual
def __kayo_cmp_KoreSort (x y : KoreSort) : Ordering :=
  match x with
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KoreSort y)
  | .App a0 a1 => match y with | .App b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KoreSort_nested0 a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KoreSort y)
termination_by structural x
def __kayo_cmp_KoreSort_nested0 (x y : (List KoreSort)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KoreSort a b) with | .eq => __kayo_cmp_KoreSort_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp KoreSort := ⟨__kayo_cmp_KoreSort⟩
instance : BEq KoreSort := ⟨fun x y => __kayo_cmp_KoreSort x y == .eq⟩
instance : KayoKeyOrd KoreSort := ⟨fun x y => __kayo_cmp_KoreSort x y == .lt⟩
def __kayo_cmp_KoreElemVar (x y : KoreElemVar) : Ordering :=
  match x with
  | .ElemVar a0 a1 => match y with | .ElemVar b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KoreElemVar := ⟨__kayo_cmp_KoreElemVar⟩
instance : BEq KoreElemVar := ⟨fun x y => __kayo_cmp_KoreElemVar x y == .eq⟩
instance : KayoKeyOrd KoreElemVar := ⟨fun x y => __kayo_cmp_KoreElemVar x y == .lt⟩
def __kayo_cmp_KoreSetVar (x y : KoreSetVar) : Ordering :=
  match x with
  | .SetVar a0 a1 => match y with | .SetVar b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KoreSetVar := ⟨__kayo_cmp_KoreSetVar⟩
instance : BEq KoreSetVar := ⟨fun x y => __kayo_cmp_KoreSetVar x y == .eq⟩
instance : KayoKeyOrd KoreSetVar := ⟨fun x y => __kayo_cmp_KoreSetVar x y == .lt⟩
def __kayo_tag_KorePattern : KorePattern → Nat
  | .ElemVar _ => 0
  | .SetVar _ => 1
  | .App _ => 2
  | .StrLit _ => 3
  | .Top _ => 4
  | .Bottom _ => 5
  | .Not _ _ => 6
  | .And _ _ => 7
  | .Or _ _ => 8
  | .Implies _ _ _ => 9
  | .Iff _ _ _ => 10
  | .Exists _ _ _ => 11
  | .Forall _ _ _ => 12
  | .Mu _ _ => 13
  | .Nu _ _ => 14
  | .Ceil _ _ _ => 15
  | .Floor _ _ _ => 16
  | .Equals _ _ _ _ => 17
  | .In _ _ _ _ => 18
  | .Next _ _ => 19
  | .Rewrites _ _ _ => 20
  | .Dv _ _ => 21
  | .LeftAssoc _ => 22
  | .RightAssoc _ => 23
mutual
def __kayo_cmp_KoreApp (x y : KoreApp) : Ordering :=
  match x with
  | .App a0 a1 a2 => match y with | .App b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KoreApp_nested0 a2 b2) | o => o) | o => o)
termination_by structural x
def __kayo_cmp_KorePattern (x y : KorePattern) : Ordering :=
  match x with
  | .ElemVar a0 => match y with | .ElemVar b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KorePattern y)
  | .SetVar a0 => match y with | .SetVar b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KorePattern y)
  | .App a0 => match y with | .App b0 => (__kayo_cmp_KoreApp a0 b0) | _ => compare 2 (__kayo_tag_KorePattern y)
  | .StrLit a0 => match y with | .StrLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KorePattern y)
  | .Top a0 => match y with | .Top b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_KorePattern y)
  | .Bottom a0 => match y with | .Bottom b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_KorePattern y)
  | .Not a0 a1 => match y with | .Not b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KorePattern a1 b1) | o => o) | _ => compare 6 (__kayo_tag_KorePattern y)
  | .And a0 a1 => match y with | .And b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KoreApp_nested0 a1 b1) | o => o) | _ => compare 7 (__kayo_tag_KorePattern y)
  | .Or a0 a1 => match y with | .Or b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KoreApp_nested0 a1 b1) | o => o) | _ => compare 8 (__kayo_tag_KorePattern y)
  | .Implies a0 a1 a2 => match y with | .Implies b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KorePattern a1 b1) with | .eq => (__kayo_cmp_KorePattern a2 b2) | o => o) | o => o) | _ => compare 9 (__kayo_tag_KorePattern y)
  | .Iff a0 a1 a2 => match y with | .Iff b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KorePattern a1 b1) with | .eq => (__kayo_cmp_KorePattern a2 b2) | o => o) | o => o) | _ => compare 10 (__kayo_tag_KorePattern y)
  | .Exists a0 a1 a2 => match y with | .Exists b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KorePattern a2 b2) | o => o) | o => o) | _ => compare 11 (__kayo_tag_KorePattern y)
  | .Forall a0 a1 a2 => match y with | .Forall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KorePattern a2 b2) | o => o) | o => o) | _ => compare 12 (__kayo_tag_KorePattern y)
  | .Mu a0 a1 => match y with | .Mu b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KorePattern a1 b1) | o => o) | _ => compare 13 (__kayo_tag_KorePattern y)
  | .Nu a0 a1 => match y with | .Nu b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KorePattern a1 b1) | o => o) | _ => compare 14 (__kayo_tag_KorePattern y)
  | .Ceil a0 a1 a2 => match y with | .Ceil b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KorePattern a2 b2) | o => o) | o => o) | _ => compare 15 (__kayo_tag_KorePattern y)
  | .Floor a0 a1 a2 => match y with | .Floor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KorePattern a2 b2) | o => o) | o => o) | _ => compare 16 (__kayo_tag_KorePattern y)
  | .Equals a0 a1 a2 a3 => match y with | .Equals b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_KorePattern a2 b2) with | .eq => (__kayo_cmp_KorePattern a3 b3) | o => o) | o => o) | o => o) | _ => compare 17 (__kayo_tag_KorePattern y)
  | .In a0 a1 a2 a3 => match y with | .In b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_KorePattern a2 b2) with | .eq => (__kayo_cmp_KorePattern a3 b3) | o => o) | o => o) | o => o) | _ => compare 18 (__kayo_tag_KorePattern y)
  | .Next a0 a1 => match y with | .Next b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KorePattern a1 b1) | o => o) | _ => compare 19 (__kayo_tag_KorePattern y)
  | .Rewrites a0 a1 a2 => match y with | .Rewrites b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KorePattern a1 b1) with | .eq => (__kayo_cmp_KorePattern a2 b2) | o => o) | o => o) | _ => compare 20 (__kayo_tag_KorePattern y)
  | .Dv a0 a1 => match y with | .Dv b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 21 (__kayo_tag_KorePattern y)
  | .LeftAssoc a0 => match y with | .LeftAssoc b0 => (__kayo_cmp_KoreApp a0 b0) | _ => compare 22 (__kayo_tag_KorePattern y)
  | .RightAssoc a0 => match y with | .RightAssoc b0 => (__kayo_cmp_KoreApp a0 b0) | _ => compare 23 (__kayo_tag_KorePattern y)
termination_by structural x
def __kayo_cmp_KoreApp_nested0 (x y : (List KorePattern)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KorePattern a b) with | .eq => __kayo_cmp_KoreApp_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp KoreApp := ⟨__kayo_cmp_KoreApp⟩
instance : BEq KoreApp := ⟨fun x y => __kayo_cmp_KoreApp x y == .eq⟩
instance : KayoKeyOrd KoreApp := ⟨fun x y => __kayo_cmp_KoreApp x y == .lt⟩
instance : KayoCmp KorePattern := ⟨__kayo_cmp_KorePattern⟩
instance : BEq KorePattern := ⟨fun x y => __kayo_cmp_KorePattern x y == .eq⟩
instance : KayoKeyOrd KorePattern := ⟨fun x y => __kayo_cmp_KorePattern x y == .lt⟩
def __kayo_cmp_KoreHead (x y : KoreHead) : Ordering :=
  match x with
  | .Head a0 a1 => match y with | .Head b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KoreHead := ⟨__kayo_cmp_KoreHead⟩
instance : BEq KoreHead := ⟨fun x y => __kayo_cmp_KoreHead x y == .eq⟩
instance : KayoKeyOrd KoreHead := ⟨fun x y => __kayo_cmp_KoreHead x y == .lt⟩
def __kayo_tag_KoreSentence : KoreSentence → Nat
  | .Import _ _ => 0
  | .SortDecl _ _ _ => 1
  | .HookedSortDecl _ _ _ => 2
  | .SymbolDecl _ _ _ _ => 3
  | .HookedSymbolDecl _ _ _ _ => 4
  | .AliasDecl _ _ _ _ _ _ => 5
  | .Axiom _ _ _ => 6
  | .Claim _ _ _ => 7
def __kayo_cmp_KoreSentence (x y : KoreSentence) : Ordering :=
  match x with
  | .Import a0 a1 => match y with | .Import b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KoreSentence y)
  | .SortDecl a0 a1 a2 => match y with | .SortDecl b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KoreSentence y)
  | .HookedSortDecl a0 a1 a2 => match y with | .HookedSortDecl b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KoreSentence y)
  | .SymbolDecl a0 a1 a2 a3 => match y with | .SymbolDecl b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KoreSentence y)
  | .HookedSymbolDecl a0 a1 a2 a3 => match y with | .HookedSymbolDecl b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KoreSentence y)
  | .AliasDecl a0 a1 a2 a3 a4 a5 => match y with | .AliasDecl b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o) | _ => compare 5 (__kayo_tag_KoreSentence y)
  | .Axiom a0 a1 a2 => match y with | .Axiom b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 6 (__kayo_tag_KoreSentence y)
  | .Claim a0 a1 a2 => match y with | .Claim b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 7 (__kayo_tag_KoreSentence y)
instance : KayoCmp KoreSentence := ⟨__kayo_cmp_KoreSentence⟩
instance : BEq KoreSentence := ⟨fun x y => __kayo_cmp_KoreSentence x y == .eq⟩
instance : KayoKeyOrd KoreSentence := ⟨fun x y => __kayo_cmp_KoreSentence x y == .lt⟩
def __kayo_cmp_KoreModule (x y : KoreModule) : Ordering :=
  match x with
  | .Module a0 a1 a2 => match y with | .Module b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp KoreModule := ⟨__kayo_cmp_KoreModule⟩
instance : BEq KoreModule := ⟨fun x y => __kayo_cmp_KoreModule x y == .eq⟩
instance : KayoKeyOrd KoreModule := ⟨fun x y => __kayo_cmp_KoreModule x y == .lt⟩
def __kayo_cmp_KoreReading (x y : KoreReading) : Ordering :=
  match x with
  | .Reading a0 a1 => match y with | .Reading b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KoreReading := ⟨__kayo_cmp_KoreReading⟩
def __kayo_cmp_KoreReading.beq (x y : KoreReading) : Bool :=
  match x, y with
  | .Reading a0 a1, .Reading b0 b1 => a0 == b0 && a1 == b1
theorem __kayo_cmp_KoreReading.beq_eq (x y : KoreReading) : __kayo_cmp_KoreReading.beq x y = (__kayo_cmp_KoreReading x y == .eq) := by
  cases x with | Reading a0 a1 =>
  cases y with | Reading b0 b1 =>
  simp only [__kayo_cmp_KoreReading.beq, __kayo_cmp_KoreReading, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> rfl
instance : BEq KoreReading := ⟨__kayo_cmp_KoreReading.beq⟩
instance : KayoKeyOrd KoreReading := ⟨fun x y => __kayo_cmp_KoreReading x y == .lt⟩
def __kayo_tag_KoreEnd : KoreEnd → Nat
  | .Finals _ => 0
  | .NoModel _ => 1
  | .Open _ => 2
  | .Undetermined _ => 3
  | .Unwritable _ _ => 4
  | .Refused _ => 5
  | .Unsupported _ => 6
def __kayo_cmp_KoreEnd (x y : KoreEnd) : Ordering :=
  match x with
  | .Finals a0 => match y with | .Finals b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KoreEnd y)
  | .NoModel a0 => match y with | .NoModel b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KoreEnd y)
  | .Open a0 => match y with | .Open b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KoreEnd y)
  | .Undetermined a0 => match y with | .Undetermined b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KoreEnd y)
  | .Unwritable a0 a1 => match y with | .Unwritable b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_KoreEnd y)
  | .Refused a0 => match y with | .Refused b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_KoreEnd y)
  | .Unsupported a0 => match y with | .Unsupported b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_KoreEnd y)
instance : KayoCmp KoreEnd := ⟨__kayo_cmp_KoreEnd⟩
instance : BEq KoreEnd := ⟨fun x y => __kayo_cmp_KoreEnd x y == .eq⟩
instance : KayoKeyOrd KoreEnd := ⟨fun x y => __kayo_cmp_KoreEnd x y == .lt⟩
def __kayo_tag_KoreDecision : KoreDecision → Nat
  | .Fixed _ => 0
  | .Policy _ _ => 1
def __kayo_cmp_KoreDecision (x y : KoreDecision) : Ordering :=
  match x with
  | .Fixed a0 => match y with | .Fixed b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KoreDecision y)
  | .Policy a0 a1 => match y with | .Policy b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KoreDecision y)
instance : KayoCmp KoreDecision := ⟨__kayo_cmp_KoreDecision⟩
instance : BEq KoreDecision := ⟨fun x y => __kayo_cmp_KoreDecision x y == .eq⟩
instance : KayoKeyOrd KoreDecision := ⟨fun x y => __kayo_cmp_KoreDecision x y == .lt⟩
def __kayo_tag_KoreMode : KoreMode → Nat
  | .Default => 0
  | .Explicit => 1
def __kayo_cmp_KoreMode (x y : KoreMode) : Ordering :=
  compare (__kayo_tag_KoreMode x) (__kayo_tag_KoreMode y)
instance : KayoCmp KoreMode := ⟨__kayo_cmp_KoreMode⟩
def __kayo_cmp_KoreMode.beq (x y : KoreMode) : Bool := __kayo_tag_KoreMode x == __kayo_tag_KoreMode y
theorem __kayo_cmp_KoreMode.beq_eq (x y : KoreMode) : __kayo_cmp_KoreMode.beq x y = (__kayo_cmp_KoreMode x y == .eq) := Std.compare_beq_eq_beq.symm
instance : BEq KoreMode := ⟨__kayo_cmp_KoreMode.beq⟩
instance : KayoKeyOrd KoreMode := ⟨fun x y => __kayo_cmp_KoreMode x y == .lt⟩
def __kayo_tag_KoreDoc : KoreDoc → Nat
  | .Def _ _ => 0
  | .Request _ _ _ _ _ _ => 1
def __kayo_cmp_KoreDoc (x y : KoreDoc) : Ordering :=
  match x with
  | .Def a0 a1 => match y with | .Def b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KoreDoc y)
  | .Request a0 a1 a2 a3 a4 a5 => match y with | .Request b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KoreDoc y)
instance : KayoCmp KoreDoc := ⟨__kayo_cmp_KoreDoc⟩
instance : BEq KoreDoc := ⟨fun x y => __kayo_cmp_KoreDoc x y == .eq⟩
instance : KayoKeyOrd KoreDoc := ⟨fun x y => __kayo_cmp_KoreDoc x y == .lt⟩
def __kayo_cmp_KoreParam (x y : KoreParam) : Ordering :=
  match x with
  | .Param a0 a1 a2 a3 a4 => match y with | .Param b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp KoreParam := ⟨__kayo_cmp_KoreParam⟩
instance : BEq KoreParam := ⟨fun x y => __kayo_cmp_KoreParam x y == .eq⟩
instance : KayoKeyOrd KoreParam := ⟨fun x y => __kayo_cmp_KoreParam x y == .lt⟩

end KayoSpec
