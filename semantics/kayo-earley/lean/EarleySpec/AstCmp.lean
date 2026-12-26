module
public import EarleySpec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_tag_ParseTree : ParseTree → Nat
  | .Leaf _ _ => 0
  | .Node _ _ _ _ => 1
mutual
def __kayo_cmp_ParseTree (x y : ParseTree) : Ordering :=
  match x with
  | .Leaf a0 a1 => match y with | .Leaf b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_ParseTree y)
  | .Node a0 a1 a2 a3 => match y with | .Node b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (__kayo_cmp_ParseTree_nested0 a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_ParseTree y)
termination_by structural x
def __kayo_cmp_ParseTree_nested0 (x y : (List ParseTree)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_ParseTree a b) with | .eq => __kayo_cmp_ParseTree_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp ParseTree := ⟨__kayo_cmp_ParseTree⟩
instance : BEq ParseTree := ⟨fun x y => __kayo_cmp_ParseTree x y == .eq⟩
instance : KayoKeyOrd ParseTree := ⟨fun x y => __kayo_cmp_ParseTree x y == .lt⟩
def __kayo_tag_SymKind : SymKind → Nat
  | .Term _ => 0
  | .NonTerm _ => 1
def __kayo_cmp_SymKind (x y : SymKind) : Ordering :=
  match x with
  | .Term a0 => match y with | .Term b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_SymKind y)
  | .NonTerm a0 => match y with | .NonTerm b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_SymKind y)
instance : KayoCmp SymKind := ⟨__kayo_cmp_SymKind⟩
instance : BEq SymKind := ⟨fun x y => __kayo_cmp_SymKind x y == .eq⟩
instance : KayoKeyOrd SymKind := ⟨fun x y => __kayo_cmp_SymKind x y == .lt⟩
def __kayo_cmp_Prod (x y : Prod) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Prod := ⟨__kayo_cmp_Prod⟩
instance : BEq Prod := ⟨fun x y => __kayo_cmp_Prod x y == .eq⟩
instance : KayoKeyOrd Prod := ⟨fun x y => __kayo_cmp_Prod x y == .lt⟩
def __kayo_cmp_Packed (x y : Packed) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Packed := ⟨__kayo_cmp_Packed⟩
instance : BEq Packed := ⟨fun x y => __kayo_cmp_Packed x y == .eq⟩
instance : KayoKeyOrd Packed := ⟨fun x y => __kayo_cmp_Packed x y == .lt⟩
def __kayo_cmp_Pair (x y : Pair) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp Pair := ⟨__kayo_cmp_Pair⟩
def __kayo_cmp_Pair.beq (x y : Pair) : Bool :=
  match x, y with
  | .mk a0 a1 a2, .mk b0 b1 b2 => a0 == b0 && a1 == b1 && a2 == b2
theorem __kayo_cmp_Pair.beq_eq (x y : Pair) : __kayo_cmp_Pair.beq x y = (__kayo_cmp_Pair x y == .eq) := by
  cases x with | mk a0 a1 a2 =>
  cases y with | mk b0 b1 b2 =>
  simp only [__kayo_cmp_Pair.beq, __kayo_cmp_Pair, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> rfl
instance : BEq Pair := ⟨__kayo_cmp_Pair.beq⟩
instance : KayoKeyOrd Pair := ⟨fun x y => __kayo_cmp_Pair x y == .lt⟩
def __kayo_tag_ForestNode : ForestNode → Nat
  | .Tok _ _ => 0
  | .Sym _ _ _ _ => 1
  | .Inter _ _ _ _ _ => 2
def __kayo_cmp_ForestNode (x y : ForestNode) : Ordering :=
  match x with
  | .Tok a0 a1 => match y with | .Tok b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_ForestNode y)
  | .Sym a0 a1 a2 a3 => match y with | .Sym b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_ForestNode y)
  | .Inter a0 a1 a2 a3 a4 => match y with | .Inter b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 2 (__kayo_tag_ForestNode y)
instance : KayoCmp ForestNode := ⟨__kayo_cmp_ForestNode⟩
instance : BEq ForestNode := ⟨fun x y => __kayo_cmp_ForestNode x y == .eq⟩
instance : KayoKeyOrd ForestNode := ⟨fun x y => __kayo_cmp_ForestNode x y == .lt⟩
def __kayo_tag_DisambigResult : DisambigResult → Nat
  | .Unique _ => 0
  | .Ambiguous _ => 1
  | .NoParse _ => 2
def __kayo_cmp_DisambigResult (x y : DisambigResult) : Ordering :=
  match x with
  | .Unique a0 => match y with | .Unique b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_DisambigResult y)
  | .Ambiguous a0 => match y with | .Ambiguous b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_DisambigResult y)
  | .NoParse a0 => match y with | .NoParse b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_DisambigResult y)
instance : KayoCmp DisambigResult := ⟨__kayo_cmp_DisambigResult⟩
instance : BEq DisambigResult := ⟨fun x y => __kayo_cmp_DisambigResult x y == .eq⟩
instance : KayoKeyOrd DisambigResult := ⟨fun x y => __kayo_cmp_DisambigResult x y == .lt⟩
def __kayo_tag_ProdAttr : ProdAttr → Nat
  | .Left => 0
  | .Right => 1
  | .NonAssoc => 2
  | .Prefer => 3
  | .Avoid => 4
  | .Bracket => 5
  | .Cost _ => 6
def __kayo_cmp_ProdAttr (x y : ProdAttr) : Ordering :=
  match x with
  | .Left => match y with | .Left => Ordering.eq | _ => compare 0 (__kayo_tag_ProdAttr y)
  | .Right => match y with | .Right => Ordering.eq | _ => compare 1 (__kayo_tag_ProdAttr y)
  | .NonAssoc => match y with | .NonAssoc => Ordering.eq | _ => compare 2 (__kayo_tag_ProdAttr y)
  | .Prefer => match y with | .Prefer => Ordering.eq | _ => compare 3 (__kayo_tag_ProdAttr y)
  | .Avoid => match y with | .Avoid => Ordering.eq | _ => compare 4 (__kayo_tag_ProdAttr y)
  | .Bracket => match y with | .Bracket => Ordering.eq | _ => compare 5 (__kayo_tag_ProdAttr y)
  | .Cost a0 => match y with | .Cost b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_ProdAttr y)
instance : KayoCmp ProdAttr := ⟨__kayo_cmp_ProdAttr⟩
instance : BEq ProdAttr := ⟨fun x y => __kayo_cmp_ProdAttr x y == .eq⟩
instance : KayoKeyOrd ProdAttr := ⟨fun x y => __kayo_cmp_ProdAttr x y == .lt⟩
def __kayo_tag_SymSpec : SymSpec → Nat
  | .Term _ => 0
  | .NonTerm _ => 1
def __kayo_cmp_SymSpec (x y : SymSpec) : Ordering :=
  match x with
  | .Term a0 => match y with | .Term b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_SymSpec y)
  | .NonTerm a0 => match y with | .NonTerm b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_SymSpec y)
instance : KayoCmp SymSpec := ⟨__kayo_cmp_SymSpec⟩
instance : BEq SymSpec := ⟨fun x y => __kayo_cmp_SymSpec x y == .eq⟩
instance : KayoKeyOrd SymSpec := ⟨fun x y => __kayo_cmp_SymSpec x y == .lt⟩
def __kayo_tag_RhsSpec : RhsSpec → Nat
  | .Eps => 0
  | .Syms _ => 1
def __kayo_cmp_RhsSpec (x y : RhsSpec) : Ordering :=
  match x with
  | .Eps => match y with | .Eps => Ordering.eq | _ => compare 0 (__kayo_tag_RhsSpec y)
  | .Syms a0 => match y with | .Syms b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_RhsSpec y)
instance : KayoCmp RhsSpec := ⟨__kayo_cmp_RhsSpec⟩
instance : BEq RhsSpec := ⟨fun x y => __kayo_cmp_RhsSpec x y == .eq⟩
instance : KayoKeyOrd RhsSpec := ⟨fun x y => __kayo_cmp_RhsSpec x y == .lt⟩
def __kayo_tag_EarleyStmt : EarleyStmt → Nat
  | .Start _ => 0
  | .ProdDecl _ _ _ _ => 1
  | .Prio _ _ => 2
  | .LeftRej _ _ => 3
  | .RightRej _ _ => 4
  | .Nullable => 5
  | .Parse _ => 6
  | .Sppf _ => 7
def __kayo_cmp_EarleyStmt (x y : EarleyStmt) : Ordering :=
  match x with
  | .Start a0 => match y with | .Start b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_EarleyStmt y)
  | .ProdDecl a0 a1 a2 a3 => match y with | .ProdDecl b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_EarleyStmt y)
  | .Prio a0 a1 => match y with | .Prio b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_EarleyStmt y)
  | .LeftRej a0 a1 => match y with | .LeftRej b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_EarleyStmt y)
  | .RightRej a0 a1 => match y with | .RightRej b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_EarleyStmt y)
  | .Nullable => match y with | .Nullable => Ordering.eq | _ => compare 5 (__kayo_tag_EarleyStmt y)
  | .Parse a0 => match y with | .Parse b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_EarleyStmt y)
  | .Sppf a0 => match y with | .Sppf b0 => (KayoCmp.kCmp a0 b0) | _ => compare 7 (__kayo_tag_EarleyStmt y)
instance : KayoCmp EarleyStmt := ⟨__kayo_cmp_EarleyStmt⟩
instance : BEq EarleyStmt := ⟨fun x y => __kayo_cmp_EarleyStmt x y == .eq⟩
instance : KayoKeyOrd EarleyStmt := ⟨fun x y => __kayo_cmp_EarleyStmt x y == .lt⟩
def __kayo_cmp_EarleyDoc (x y : EarleyDoc) : Ordering :=
  match x with
  | .Doc a0 => match y with | .Doc b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp EarleyDoc := ⟨__kayo_cmp_EarleyDoc⟩
instance : BEq EarleyDoc := ⟨fun x y => __kayo_cmp_EarleyDoc x y == .eq⟩
instance : KayoKeyOrd EarleyDoc := ⟨fun x y => __kayo_cmp_EarleyDoc x y == .lt⟩
def __kayo_cmp_Grammar (x y : Grammar) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp Grammar := ⟨__kayo_cmp_Grammar⟩
instance : BEq Grammar := ⟨fun x y => __kayo_cmp_Grammar x y == .eq⟩
instance : KayoKeyOrd Grammar := ⟨fun x y => __kayo_cmp_Grammar x y == .lt⟩
def __kayo_cmp_ParseForest (x y : ParseForest) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp ParseForest := ⟨__kayo_cmp_ParseForest⟩
instance : BEq ParseForest := ⟨fun x y => __kayo_cmp_ParseForest x y == .eq⟩
instance : KayoKeyOrd ParseForest := ⟨fun x y => __kayo_cmp_ParseForest x y == .lt⟩
def __kayo_cmp_Token (x y : Token) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp Token := ⟨__kayo_cmp_Token⟩
def __kayo_cmp_Token.beq (x y : Token) : Bool :=
  match x, y with
  | .mk a0 a1 a2 a3, .mk b0 b1 b2 b3 => a0 == b0 && a1 == b1 && a2 == b2 && a3 == b3
theorem __kayo_cmp_Token.beq_eq (x y : Token) : __kayo_cmp_Token.beq x y = (__kayo_cmp_Token x y == .eq) := by
  cases x with | mk a0 a1 a2 a3 =>
  cases y with | mk b0 b1 b2 b3 =>
  simp only [__kayo_cmp_Token.beq, __kayo_cmp_Token, KayoCmp.kCmp, ← Std.compare_beq_eq_beq]
  cases compare a0 b0 <;> try rfl
  cases compare a1 b1 <;> try rfl
  cases compare a2 b2 <;> rfl
instance : BEq Token := ⟨__kayo_cmp_Token.beq⟩
instance : KayoKeyOrd Token := ⟨fun x y => __kayo_cmp_Token x y == .lt⟩

end KayoSpec.EarleySpec
