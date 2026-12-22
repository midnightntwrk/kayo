module
public import Spec.EvalBaseDecls
public import Spec.AstCmp
public import Spec.HelpersCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_tag_CfgAction : CfgAction → Nat
  | .Ctor _ _ _ => 0
  | .UnitCtor _ _ => 1
  | .Pass _ => 2
  | .OptNone => 3
  | .OptSome => 4
  | .ListNil => 5
  | .ListSingle => 6
  | .ListSnoc => 7
  | .ListSnocSep => 8
def __kayo_cmp_CfgAction (x y : CfgAction) : Ordering :=
  match x with
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_CfgAction y)
  | .UnitCtor a0 a1 => match y with | .UnitCtor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CfgAction y)
  | .Pass a0 => match y with | .Pass b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CfgAction y)
  | .OptNone => match y with | .OptNone => Ordering.eq | _ => compare 3 (__kayo_tag_CfgAction y)
  | .OptSome => match y with | .OptSome => Ordering.eq | _ => compare 4 (__kayo_tag_CfgAction y)
  | .ListNil => match y with | .ListNil => Ordering.eq | _ => compare 5 (__kayo_tag_CfgAction y)
  | .ListSingle => match y with | .ListSingle => Ordering.eq | _ => compare 6 (__kayo_tag_CfgAction y)
  | .ListSnoc => match y with | .ListSnoc => Ordering.eq | _ => compare 7 (__kayo_tag_CfgAction y)
  | .ListSnocSep => match y with | .ListSnocSep => Ordering.eq | _ => compare 8 (__kayo_tag_CfgAction y)
instance : KayoCmp CfgAction := ⟨__kayo_cmp_CfgAction⟩
instance : BEq CfgAction := ⟨fun x y => __kayo_cmp_CfgAction x y == .eq⟩
instance : KayoKeyOrd CfgAction := ⟨fun x y => __kayo_cmp_CfgAction x y == .lt⟩
def __kayo_tag_CfgSym : CfgSym → Nat
  | .Lit _ => 0
  | .Tok _ => 1
  | .Nt _ => 2
def __kayo_cmp_CfgSym (x y : CfgSym) : Ordering :=
  match x with
  | .Lit a0 => match y with | .Lit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CfgSym y)
  | .Tok a0 => match y with | .Tok b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CfgSym y)
  | .Nt a0 => match y with | .Nt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CfgSym y)
instance : KayoCmp CfgSym := ⟨__kayo_cmp_CfgSym⟩
instance : BEq CfgSym := ⟨fun x y => __kayo_cmp_CfgSym x y == .eq⟩
instance : KayoKeyOrd CfgSym := ⟨fun x y => __kayo_cmp_CfgSym x y == .lt⟩
def __kayo_cmp_CfgRule (x y : CfgRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CfgRule := ⟨__kayo_cmp_CfgRule⟩
instance : BEq CfgRule := ⟨fun x y => __kayo_cmp_CfgRule x y == .eq⟩
instance : KayoKeyOrd CfgRule := ⟨fun x y => __kayo_cmp_CfgRule x y == .lt⟩
def __kayo_cmp_ObjTokSpec (x y : ObjTokSpec) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ObjTokSpec := ⟨__kayo_cmp_ObjTokSpec⟩
instance : BEq ObjTokSpec := ⟨fun x y => __kayo_cmp_ObjTokSpec x y == .eq⟩
instance : KayoKeyOrd ObjTokSpec := ⟨fun x y => __kayo_cmp_ObjTokSpec x y == .lt⟩
def __kayo_cmp_ObjGrammar (x y : ObjGrammar) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ObjGrammar := ⟨__kayo_cmp_ObjGrammar⟩
instance : BEq ObjGrammar := ⟨fun x y => __kayo_cmp_ObjGrammar x y == .eq⟩
instance : KayoKeyOrd ObjGrammar := ⟨fun x y => __kayo_cmp_ObjGrammar x y == .lt⟩
def __kayo_tag_LrAction : LrAction → Nat
  | .Shift _ => 0
  | .Reduce _ => 1
  | .Accept => 2
  | .Conflict => 3
def __kayo_cmp_LrAction (x y : LrAction) : Ordering :=
  match x with
  | .Shift a0 => match y with | .Shift b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_LrAction y)
  | .Reduce a0 => match y with | .Reduce b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_LrAction y)
  | .Accept => match y with | .Accept => Ordering.eq | _ => compare 2 (__kayo_tag_LrAction y)
  | .Conflict => match y with | .Conflict => Ordering.eq | _ => compare 3 (__kayo_tag_LrAction y)
instance : KayoCmp LrAction := ⟨__kayo_cmp_LrAction⟩
instance : BEq LrAction := ⟨fun x y => __kayo_cmp_LrAction x y == .eq⟩
instance : KayoKeyOrd LrAction := ⟨fun x y => __kayo_cmp_LrAction x y == .lt⟩
def __kayo_cmp_LrTable (x y : LrTable) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp LrTable := ⟨__kayo_cmp_LrTable⟩
instance : BEq LrTable := ⟨fun x y => __kayo_cmp_LrTable x y == .eq⟩
instance : KayoKeyOrd LrTable := ⟨fun x y => __kayo_cmp_LrTable x y == .lt⟩
def __kayo_tag_Re : Re → Nat
  | .Empty => 0
  | .Eps => 1
  | .Byte _ => 2
  | .Class _ _ => 3
  | .Utf8Mb => 4
  | .Utf8Tail _ _ _ => 5
  | .StartAnchor => 6
  | .EndAnchor => 7
  | .WordBoundary _ => 8
  | .Seq _ _ => 9
  | .Alt _ _ => 10
  | .Star _ => 11
  | .Plus _ => 12
mutual
def __kayo_cmp_Re (x y : Re) : Ordering :=
  match x with
  | .Empty => match y with | .Empty => Ordering.eq | _ => compare 0 (__kayo_tag_Re y)
  | .Eps => match y with | .Eps => Ordering.eq | _ => compare 1 (__kayo_tag_Re y)
  | .Byte a0 => match y with | .Byte b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Re y)
  | .Class a0 a1 => match y with | .Class b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_Re y)
  | .Utf8Mb => match y with | .Utf8Mb => Ordering.eq | _ => compare 4 (__kayo_tag_Re y)
  | .Utf8Tail a0 a1 a2 => match y with | .Utf8Tail b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 5 (__kayo_tag_Re y)
  | .StartAnchor => match y with | .StartAnchor => Ordering.eq | _ => compare 6 (__kayo_tag_Re y)
  | .EndAnchor => match y with | .EndAnchor => Ordering.eq | _ => compare 7 (__kayo_tag_Re y)
  | .WordBoundary a0 => match y with | .WordBoundary b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_Re y)
  | .Seq a0 a1 => match y with | .Seq b0 b1 => (match (__kayo_cmp_Re a0 b0) with | .eq => (__kayo_cmp_Re a1 b1) | o => o) | _ => compare 9 (__kayo_tag_Re y)
  | .Alt a0 a1 => match y with | .Alt b0 b1 => (match (__kayo_cmp_Re a0 b0) with | .eq => (__kayo_cmp_Re a1 b1) | o => o) | _ => compare 10 (__kayo_tag_Re y)
  | .Star a0 => match y with | .Star b0 => (__kayo_cmp_Re a0 b0) | _ => compare 11 (__kayo_tag_Re y)
  | .Plus a0 => match y with | .Plus b0 => (__kayo_cmp_Re a0 b0) | _ => compare 12 (__kayo_tag_Re y)
termination_by structural x
end
instance : KayoCmp Re := ⟨__kayo_cmp_Re⟩
instance : BEq Re := ⟨fun x y => __kayo_cmp_Re x y == .eq⟩
instance : KayoKeyOrd Re := ⟨fun x y => __kayo_cmp_Re x y == .lt⟩
def __kayo_tag_ReBraceQuant : ReBraceQuant → Nat
  | .NotQuant => 0
  | .Valid _ _ _ => 1
  | .Invalid => 2
def __kayo_cmp_ReBraceQuant (x y : ReBraceQuant) : Ordering :=
  match x with
  | .NotQuant => match y with | .NotQuant => Ordering.eq | _ => compare 0 (__kayo_tag_ReBraceQuant y)
  | .Valid a0 a1 a2 => match y with | .Valid b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_ReBraceQuant y)
  | .Invalid => match y with | .Invalid => Ordering.eq | _ => compare 2 (__kayo_tag_ReBraceQuant y)
instance : KayoCmp ReBraceQuant := ⟨__kayo_cmp_ReBraceQuant⟩
instance : BEq ReBraceQuant := ⟨fun x y => __kayo_cmp_ReBraceQuant x y == .eq⟩
instance : KayoKeyOrd ReBraceQuant := ⟨fun x y => __kayo_cmp_ReBraceQuant x y == .lt⟩

end KayoSpec
