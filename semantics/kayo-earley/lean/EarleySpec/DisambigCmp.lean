module
public import EarleySpec.DisambigDecls
public import EarleySpec.AstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_cmp_AltEval (x y : AltEval) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp AltEval := ⟨__kayo_cmp_AltEval⟩
instance : BEq AltEval := ⟨fun x y => __kayo_cmp_AltEval x y == .eq⟩
instance : KayoKeyOrd AltEval := ⟨fun x y => __kayo_cmp_AltEval x y == .lt⟩
def __kayo_cmp_NodeEval (x y : NodeEval) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp NodeEval := ⟨__kayo_cmp_NodeEval⟩
instance : BEq NodeEval := ⟨fun x y => __kayo_cmp_NodeEval x y == .eq⟩
instance : KayoKeyOrd NodeEval := ⟨fun x y => __kayo_cmp_NodeEval x y == .lt⟩
def __kayo_cmp_ChildrenAcc (x y : ChildrenAcc) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ChildrenAcc := ⟨__kayo_cmp_ChildrenAcc⟩
instance : BEq ChildrenAcc := ⟨fun x y => __kayo_cmp_ChildrenAcc x y == .eq⟩
instance : KayoKeyOrd ChildrenAcc := ⟨fun x y => __kayo_cmp_ChildrenAcc x y == .lt⟩
def __kayo_cmp_DisambigCtx (x y : DisambigCtx) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp DisambigCtx := ⟨__kayo_cmp_DisambigCtx⟩
instance : BEq DisambigCtx := ⟨fun x y => __kayo_cmp_DisambigCtx x y == .eq⟩
instance : KayoKeyOrd DisambigCtx := ⟨fun x y => __kayo_cmp_DisambigCtx x y == .lt⟩
def __kayo_cmp_PackedLoopAcc (x y : PackedLoopAcc) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp PackedLoopAcc := ⟨__kayo_cmp_PackedLoopAcc⟩
instance : BEq PackedLoopAcc := ⟨fun x y => __kayo_cmp_PackedLoopAcc x y == .eq⟩
instance : KayoKeyOrd PackedLoopAcc := ⟨fun x y => __kayo_cmp_PackedLoopAcc x y == .lt⟩

end KayoSpec.EarleySpec
