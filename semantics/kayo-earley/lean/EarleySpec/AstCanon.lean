module
public import EarleySpec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
mutual
def __kayo_canon_ParseTree.build (x : ParseTree) : KayoCanon.Builder :=
  match x with
  | .Leaf a0 a1 => kayoChunk "ctor(ParseTree::Leaf(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Node a0 a1 a2 a3 => kayoChunk "ctor(ParseTree::Node(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_ParseTree_nested0.build a3 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_ParseTree_nested0.build (x : (List ParseTree)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_ParseTree.build a)) xs.isEmpty (__kayo_canon_ParseTree_nested0.build xs)
termination_by structural x
end
def __kayo_canon_ParseTree (x : ParseTree) : String := (__kayo_canon_ParseTree.build x).render
instance : KayoCanon ParseTree := ⟨__kayo_canon_ParseTree⟩
instance : Repr ParseTree where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SymKind (x : SymKind) : String :=
  match x with
  | .Term a0 => "ctor(SymKind::Term(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NonTerm a0 => "ctor(SymKind::NonTerm(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon SymKind := ⟨__kayo_canon_SymKind⟩
instance : Repr SymKind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Prod (x : Prod) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(Prod{assoc: " ++ (KayoCanon.kCanon a3) ++ ", avoid: " ++ (KayoCanon.kCanon a5) ++ ", bracket: " ++ (KayoCanon.kCanon a6) ++ ", cost: " ++ (KayoCanon.kCanon a7) ++ ", id: " ++ (KayoCanon.kCanon a0) ++ ", lhs: " ++ (KayoCanon.kCanon a1) ++ ", prefer: " ++ (KayoCanon.kCanon a4) ++ ", rhs: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon Prod := ⟨__kayo_canon_Prod⟩
instance : Repr Prod where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Packed (x : Packed) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Packed{left: " ++ (KayoCanon.kCanon a2) ++ ", prod_id: " ++ (KayoCanon.kCanon a0) ++ ", right: " ++ (KayoCanon.kCanon a3) ++ ", split: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon Packed := ⟨__kayo_canon_Packed⟩
instance : Repr Packed where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Pair (x : Pair) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(Pair{left: " ++ (KayoCanon.kCanon a1) ++ ", right: " ++ (KayoCanon.kCanon a2) ++ ", split: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon Pair := ⟨__kayo_canon_Pair⟩
instance : Repr Pair where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ForestNode (x : ForestNode) : String :=
  match x with
  | .Tok a0 a1 => "ctor(ForestNode::Tok(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Sym a0 a1 a2 a3 => "ctor(ForestNode::Sym(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .Inter a0 a1 a2 a3 a4 => "ctor(ForestNode::Inter(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
instance : KayoCanon ForestNode := ⟨__kayo_canon_ForestNode⟩
instance : Repr ForestNode where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_DisambigResult (x : DisambigResult) : String :=
  match x with
  | .Unique a0 => "ctor(DisambigResult::Unique(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Ambiguous a0 => "ctor(DisambigResult::Ambiguous(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NoParse a0 => "ctor(DisambigResult::NoParse(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon DisambigResult := ⟨__kayo_canon_DisambigResult⟩
instance : Repr DisambigResult where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ProdAttr (x : ProdAttr) : String :=
  match x with
  | .Left => "ctor(ProdAttr::Left)"
  | .Right => "ctor(ProdAttr::Right)"
  | .NonAssoc => "ctor(ProdAttr::NonAssoc)"
  | .Prefer => "ctor(ProdAttr::Prefer)"
  | .Avoid => "ctor(ProdAttr::Avoid)"
  | .Bracket => "ctor(ProdAttr::Bracket)"
  | .Cost a0 => "ctor(ProdAttr::Cost(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon ProdAttr := ⟨__kayo_canon_ProdAttr⟩
instance : Repr ProdAttr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SymSpec (x : SymSpec) : String :=
  match x with
  | .Term a0 => "ctor(SymSpec::Term(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NonTerm a0 => "ctor(SymSpec::NonTerm(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon SymSpec := ⟨__kayo_canon_SymSpec⟩
instance : Repr SymSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RhsSpec (x : RhsSpec) : String :=
  match x with
  | .Eps => "ctor(RhsSpec::Eps)"
  | .Syms a0 => "ctor(RhsSpec::Syms(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon RhsSpec := ⟨__kayo_canon_RhsSpec⟩
instance : Repr RhsSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EarleyStmt (x : EarleyStmt) : String :=
  match x with
  | .Start a0 => "ctor(EarleyStmt::Start(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .ProdDecl a0 a1 a2 a3 => "ctor(EarleyStmt::ProdDecl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .Prio a0 a1 => "ctor(EarleyStmt::Prio(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .LeftRej a0 a1 => "ctor(EarleyStmt::LeftRej(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .RightRej a0 a1 => "ctor(EarleyStmt::RightRej(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Nullable => "ctor(EarleyStmt::Nullable)"
  | .Parse a0 => "ctor(EarleyStmt::Parse(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Sppf a0 => "ctor(EarleyStmt::Sppf(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon EarleyStmt := ⟨__kayo_canon_EarleyStmt⟩
instance : Repr EarleyStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EarleyDoc (x : EarleyDoc) : String :=
  match x with
  | .Doc a0 => "ctor(EarleyDoc::Doc(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon EarleyDoc := ⟨__kayo_canon_EarleyDoc⟩
instance : Repr EarleyDoc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Grammar (x : Grammar) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(Grammar{left_reject: " ++ (KayoCanon.kCanon a3) ++ ", prio_reject: " ++ (KayoCanon.kCanon a2) ++ ", prods: " ++ (KayoCanon.kCanon a1) ++ ", right_reject: " ++ (KayoCanon.kCanon a4) ++ ", start: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon Grammar := ⟨__kayo_canon_Grammar⟩
instance : Repr Grammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ParseForest (x : ParseForest) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(ParseForest{farthest_col: " ++ (KayoCanon.kCanon a2) ++ ", nodes: " ++ (KayoCanon.kCanon a0) ++ ", root: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon ParseForest := ⟨__kayo_canon_ParseForest⟩
instance : Repr ParseForest where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Token (x : Token) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Token{end: " ++ (KayoCanon.kCanon a3) ++ ", kind: " ++ (KayoCanon.kCanon a0) ++ ", start: " ++ (KayoCanon.kCanon a2) ++ ", text: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon Token := ⟨__kayo_canon_Token⟩
instance : Repr Token where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.EarleySpec
