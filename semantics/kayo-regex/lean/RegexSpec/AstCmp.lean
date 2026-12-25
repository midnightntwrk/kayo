module
public import RegexSpec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec
def __kayo_tag_Re : Re → Nat
  | .Empty => 0
  | .Eps => 1
  | .Byte _ => 2
  | .Class _ _ => 3
  | .Utf8Mb => 4
  | .Utf8MbExcept _ => 5
  | .Utf8Ws _ => 6
  | .Utf8Tail _ _ _ => 7
  | .Utf8TailExcept _ _ _ _ => 8
  | .StartAnchor => 9
  | .EndAnchor => 10
  | .WordBoundary _ => 11
  | .Seq _ _ => 12
  | .Alt _ _ => 13
  | .Star _ => 14
  | .Plus _ => 15
  | .Rep _ _ _ => 16
mutual
def __kayo_cmp_Re (x y : Re) : Ordering :=
  match x with
  | .Empty => match y with | .Empty => Ordering.eq | _ => compare 0 (__kayo_tag_Re y)
  | .Eps => match y with | .Eps => Ordering.eq | _ => compare 1 (__kayo_tag_Re y)
  | .Byte a0 => match y with | .Byte b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Re y)
  | .Class a0 a1 => match y with | .Class b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_Re y)
  | .Utf8Mb => match y with | .Utf8Mb => Ordering.eq | _ => compare 4 (__kayo_tag_Re y)
  | .Utf8MbExcept a0 => match y with | .Utf8MbExcept b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_Re y)
  | .Utf8Ws a0 => match y with | .Utf8Ws b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_Re y)
  | .Utf8Tail a0 a1 a2 => match y with | .Utf8Tail b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 7 (__kayo_tag_Re y)
  | .Utf8TailExcept a0 a1 a2 a3 => match y with | .Utf8TailExcept b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 8 (__kayo_tag_Re y)
  | .StartAnchor => match y with | .StartAnchor => Ordering.eq | _ => compare 9 (__kayo_tag_Re y)
  | .EndAnchor => match y with | .EndAnchor => Ordering.eq | _ => compare 10 (__kayo_tag_Re y)
  | .WordBoundary a0 => match y with | .WordBoundary b0 => (KayoCmp.kCmp a0 b0) | _ => compare 11 (__kayo_tag_Re y)
  | .Seq a0 a1 => match y with | .Seq b0 b1 => (match (__kayo_cmp_Re a0 b0) with | .eq => (__kayo_cmp_Re a1 b1) | o => o) | _ => compare 12 (__kayo_tag_Re y)
  | .Alt a0 a1 => match y with | .Alt b0 b1 => (match (__kayo_cmp_Re a0 b0) with | .eq => (__kayo_cmp_Re a1 b1) | o => o) | _ => compare 13 (__kayo_tag_Re y)
  | .Star a0 => match y with | .Star b0 => (__kayo_cmp_Re a0 b0) | _ => compare 14 (__kayo_tag_Re y)
  | .Plus a0 => match y with | .Plus b0 => (__kayo_cmp_Re a0 b0) | _ => compare 15 (__kayo_tag_Re y)
  | .Rep a0 a1 a2 => match y with | .Rep b0 b1 b2 => (match (__kayo_cmp_Re a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 16 (__kayo_tag_Re y)
termination_by structural x
end
instance : KayoCmp Re := ⟨__kayo_cmp_Re⟩
instance : BEq Re := ⟨fun x y => __kayo_cmp_Re x y == .eq⟩
instance : KayoKeyOrd Re := ⟨fun x y => __kayo_cmp_Re x y == .lt⟩
def __kayo_tag_RegexStmt : RegexStmt → Nat
  | .Check _ _ => 0
  | .Prefix _ _ => 1
  | .Valid _ => 2
  | .Exact _ _ => 3
def __kayo_cmp_RegexStmt (x y : RegexStmt) : Ordering :=
  match x with
  | .Check a0 a1 => match y with | .Check b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_RegexStmt y)
  | .Prefix a0 a1 => match y with | .Prefix b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_RegexStmt y)
  | .Valid a0 => match y with | .Valid b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_RegexStmt y)
  | .Exact a0 a1 => match y with | .Exact b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_RegexStmt y)
instance : KayoCmp RegexStmt := ⟨__kayo_cmp_RegexStmt⟩
instance : BEq RegexStmt := ⟨fun x y => __kayo_cmp_RegexStmt x y == .eq⟩
instance : KayoKeyOrd RegexStmt := ⟨fun x y => __kayo_cmp_RegexStmt x y == .lt⟩
def __kayo_cmp_RegexDoc (x y : RegexDoc) : Ordering :=
  match x with
  | .Doc a0 => match y with | .Doc b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp RegexDoc := ⟨__kayo_cmp_RegexDoc⟩
instance : BEq RegexDoc := ⟨fun x y => __kayo_cmp_RegexDoc x y == .eq⟩
instance : KayoKeyOrd RegexDoc := ⟨fun x y => __kayo_cmp_RegexDoc x y == .lt⟩

end KayoSpec.RegexSpec
