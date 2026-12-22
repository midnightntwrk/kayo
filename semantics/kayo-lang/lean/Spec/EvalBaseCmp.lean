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
  | .SelfNt _ => 3
  | .NtCall _ _ => 4
def __kayo_cmp_CfgSym (x y : CfgSym) : Ordering :=
  match x with
  | .Lit a0 => match y with | .Lit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CfgSym y)
  | .Tok a0 => match y with | .Tok b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CfgSym y)
  | .Nt a0 => match y with | .Nt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CfgSym y)
  | .SelfNt a0 => match y with | .SelfNt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_CfgSym y)
  | .NtCall a0 a1 => match y with | .NtCall b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_CfgSym y)
instance : KayoCmp CfgSym := ⟨__kayo_cmp_CfgSym⟩
instance : BEq CfgSym := ⟨fun x y => __kayo_cmp_CfgSym x y == .eq⟩
instance : KayoKeyOrd CfgSym := ⟨fun x y => __kayo_cmp_CfgSym x y == .lt⟩
def __kayo_cmp_CfgRule (x y : CfgRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CfgRule := ⟨__kayo_cmp_CfgRule⟩
instance : BEq CfgRule := ⟨fun x y => __kayo_cmp_CfgRule x y == .eq⟩
instance : KayoKeyOrd CfgRule := ⟨fun x y => __kayo_cmp_CfgRule x y == .lt⟩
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
def __kayo_cmp_ObjTokSpec (x y : ObjTokSpec) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ObjTokSpec := ⟨__kayo_cmp_ObjTokSpec⟩
instance : BEq ObjTokSpec := ⟨fun x y => __kayo_cmp_ObjTokSpec x y == .eq⟩
instance : KayoKeyOrd ObjTokSpec := ⟨fun x y => __kayo_cmp_ObjTokSpec x y == .lt⟩
def __kayo_cmp_ObjGrammar (x y : ObjGrammar) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (KayoCmp.kCmp a10 b10) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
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
def __kayo_tag_ReGroupHeader : ReGroupHeader → Nat
  | .Scoped _ _ _ => 0
  | .Inline _ _ _ => 1
def __kayo_cmp_ReGroupHeader (x y : ReGroupHeader) : Ordering :=
  match x with
  | .Scoped a0 a1 a2 => match y with | .Scoped b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_ReGroupHeader y)
  | .Inline a0 a1 a2 => match y with | .Inline b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_ReGroupHeader y)
instance : KayoCmp ReGroupHeader := ⟨__kayo_cmp_ReGroupHeader⟩
instance : BEq ReGroupHeader := ⟨fun x y => __kayo_cmp_ReGroupHeader x y == .eq⟩
instance : KayoKeyOrd ReGroupHeader := ⟨fun x y => __kayo_cmp_ReGroupHeader x y == .lt⟩
def __kayo_cmp_ReParseFrame (x y : ReParseFrame) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => match y with | .mk b0 b1 b2 b3 b4 b5 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (KayoCmp.kCmp a5 b5) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ReParseFrame := ⟨__kayo_cmp_ReParseFrame⟩
instance : BEq ReParseFrame := ⟨fun x y => __kayo_cmp_ReParseFrame x y == .eq⟩
instance : KayoKeyOrd ReParseFrame := ⟨fun x y => __kayo_cmp_ReParseFrame x y == .lt⟩
def __kayo_cmp_ReParseState (x y : ReParseState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (KayoCmp.kCmp a11 b11) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp ReParseState := ⟨__kayo_cmp_ReParseState⟩
instance : BEq ReParseState := ⟨fun x y => __kayo_cmp_ReParseState x y == .eq⟩
instance : KayoKeyOrd ReParseState := ⟨fun x y => __kayo_cmp_ReParseState x y == .lt⟩
def __kayo_tag_ReParseStep : ReParseStep → Nat
  | .More _ => 0
  | .Done _ => 1
def __kayo_cmp_ReParseStep (x y : ReParseStep) : Ordering :=
  match x with
  | .More a0 => match y with | .More b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_ReParseStep y)
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_ReParseStep y)
instance : KayoCmp ReParseStep := ⟨__kayo_cmp_ReParseStep⟩
instance : BEq ReParseStep := ⟨fun x y => __kayo_cmp_ReParseStep x y == .eq⟩
instance : KayoKeyOrd ReParseStep := ⟨fun x y => __kayo_cmp_ReParseStep x y == .lt⟩
def __kayo_cmp_RePrefixState (x y : RePrefixState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 => match y with | .mk b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp RePrefixState := ⟨__kayo_cmp_RePrefixState⟩
instance : BEq RePrefixState := ⟨fun x y => __kayo_cmp_RePrefixState x y == .eq⟩
instance : KayoKeyOrd RePrefixState := ⟨fun x y => __kayo_cmp_RePrefixState x y == .lt⟩
def __kayo_tag_RePrefixRes : RePrefixRes → Nat
  | .More _ => 0
  | .Done _ => 1
def __kayo_cmp_RePrefixRes (x y : RePrefixRes) : Ordering :=
  match x with
  | .More a0 => match y with | .More b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_RePrefixRes y)
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_RePrefixRes y)
instance : KayoCmp RePrefixRes := ⟨__kayo_cmp_RePrefixRes⟩
instance : BEq RePrefixRes := ⟨fun x y => __kayo_cmp_RePrefixRes x y == .eq⟩
instance : KayoKeyOrd RePrefixRes := ⟨fun x y => __kayo_cmp_RePrefixRes x y == .lt⟩
def __kayo_cmp_ReStepState (x y : ReStepState) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp ReStepState := ⟨__kayo_cmp_ReStepState⟩
instance : BEq ReStepState := ⟨fun x y => __kayo_cmp_ReStepState x y == .eq⟩
instance : KayoKeyOrd ReStepState := ⟨fun x y => __kayo_cmp_ReStepState x y == .lt⟩
def __kayo_tag_ReStepRes : ReStepRes → Nat
  | .More _ => 0
  | .Done _ => 1
def __kayo_cmp_ReStepRes (x y : ReStepRes) : Ordering :=
  match x with
  | .More a0 => match y with | .More b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_ReStepRes y)
  | .Done a0 => match y with | .Done b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_ReStepRes y)
instance : KayoCmp ReStepRes := ⟨__kayo_cmp_ReStepRes⟩
instance : BEq ReStepRes := ⟨fun x y => __kayo_cmp_ReStepRes x y == .eq⟩
instance : KayoKeyOrd ReStepRes := ⟨fun x y => __kayo_cmp_ReStepRes x y == .lt⟩

end KayoSpec
