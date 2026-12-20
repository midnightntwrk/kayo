module
public import Spec.Types

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
mutual
inductive KType where
  | Unit : KType
  | Bool : KType
  | U8 : KType
  | U16 : KType
  | U32 : KType
  | U64 : KType
  | I64 : KType
  | U256 : KType
  | F32 : KType
  | F64 : KType
  | Int : KType
  | Str : KType
  | Bytes : KType
  | Named : String → KType
  | LiteralRange : Int → Int → KType
  | Any : KType
  | Conflict : KType
  | MachineStep : KType → KType
  | MachineTapes : KType → KType
  | Generic : String → KTypeList → KType
  | Tuple : KType → KTypeList → KType
inductive KTypeList where
  | Nil : KTypeList
  | Single : KType → KTypeList
  | Cons : KType → KTypeList → KTypeList
end
inductive KEffectBind where
  | Bind : String → String → KEffectBind
inductive KEffectBindList where
  | Nil : KEffectBindList
  | One : String → String → KEffectBindList
  | Single : KEffectBind → KEffectBindList
  | Cons : KEffectBind → KEffectBindList → KEffectBindList
inductive KBitField where
  | Lit : Int → Int → KBitField
  | HexLit : String → Int → KBitField
  | Var : String → Int → KBitField
inductive KBitFieldList where
  | Nil : KBitFieldList
  | Single : KBitField → KBitFieldList
  | Cons : KBitField → KBitFieldList → KBitFieldList
mutual
inductive KFieldPat where
  | Shorthand : String → KFieldPat
  | Field : String → KPat → KFieldPat
inductive KFieldPatList where
  | Nil : KFieldPatList
  | Rest : KFieldPatList
  | Single : KFieldPat → KFieldPatList
  | Cons : KFieldPat → KFieldPatList → KFieldPatList
inductive KListPatElem where
  | Elem : KPat → KListPatElem
  | RestWild : KListPatElem
  | RestBind : String → KListPatElem
inductive KListPatElemList where
  | Nil : KListPatElemList
  | Single : KListPatElem → KListPatElemList
  | Cons : KListPatElem → KListPatElemList → KListPatElemList
inductive KPat where
  | Wild : KPat
  | Var : String → KPat
  | IntLit : Int → KPat
  | DecLit : Int → KPat
  | HexLit : String → KPat
  | FloatLit : String → KPat
  | BoolTrue : KPat
  | BoolFalse : KPat
  | StrLit : String → KPat
  | Unit : KPat
  | Tuple : KPat → KPatList → KPat
  | List : KListPatElemList → KPat
  | CtorTuple : String → String → KPatList → KPat
  | CtorStruct : String → String → KFieldPatList → KPat
  | CtorUnit : String → String → KPat
  | Struct : String → KFieldPatList → KPat
  | AnonStruct : KFieldPatList → KPat
  | Bits : KBitFieldList → KPat
  | At : String → KPat → KPat
  | Or : KPat → KPat → KPat
inductive KPatList where
  | Nil : KPatList
  | Single : KPat → KPatList
  | Cons : KPat → KPatList → KPatList
end
inductive KStatePat where
  | Unit : String → KStatePat
  | Tuple : String → KPatList → KStatePat
  | Struct : String → KFieldPatList → KStatePat
mutual
inductive KBlock where
  | Empty : KBlock
  | Tail : KExpr → KBlock
  | ExprSeq : KExpr → KBlock → KBlock
  | StmtSeq : KStmt → KBlock → KBlock
inductive KCondExpr where
  | Wrap : KExpr → KCondExpr
inductive KExpr where
  | Unconstrained : KType → KExpr
  | Unit : KExpr
  | IntLit : Int → KExpr
  | FixedLit : KType → Int → KExpr
  | HexLit : String → KExpr
  | FloatLit : String → KExpr
  | BoolTrue : KExpr
  | BoolFalse : KExpr
  | StrLit : String → KExpr
  | Var : String → KExpr
  | Block : KBlock → KExpr
  | Tuple : KExpr → KExprList → KExpr
  | List : KListElemList → KExpr
  | StructLit : String → KFieldInitList → KExpr
  | Call : String → KExprList → KExpr
  | QualPath : String → String → KExpr
  | QualCall : String → String → KExprList → KExpr
  | QualStruct : String → String → KFieldInitList → KExpr
  | MachineInit : String → KFieldInitList → KExpr
  | MachineRun : String → KFieldInitList → KExpr
  | Field : KExpr → String → KExpr
  | Index : KExpr → Int → KExpr
  | MethodCall : KExpr → String → KExprList → KExpr
  | Try : KExpr → KExpr
  | Handle : KExpr → KHandleArmList → KExpr
  | HandleEffect : KExpr → KEffectBindList → KExpr
  | IsPat : KExpr → KPat → KExpr
  | Neg : KExpr → KExpr
  | Not : KExpr → KExpr
  | Mul : KExpr → KExpr → KExpr
  | Div : KExpr → KExpr → KExpr
  | Rem : KExpr → KExpr → KExpr
  | Add : KExpr → KExpr → KExpr
  | Sub : KExpr → KExpr → KExpr
  | Concat : KExpr → KExpr → KExpr
  | Shl : KExpr → KExpr → KExpr
  | Shr : KExpr → KExpr → KExpr
  | BitAnd : KExpr → KExpr → KExpr
  | BitXor : KExpr → KExpr → KExpr
  | BitOr : KExpr → KExpr → KExpr
  | Eq : KExpr → KExpr → KExpr
  | Ne : KExpr → KExpr → KExpr
  | Lt : KExpr → KExpr → KExpr
  | Le : KExpr → KExpr → KExpr
  | Gt : KExpr → KExpr → KExpr
  | Ge : KExpr → KExpr → KExpr
  | And : KExpr → KExpr → KExpr
  | Or : KExpr → KExpr → KExpr
  | Implies : KExpr → KExpr → KExpr
  | Pipe : KExpr → KExpr → KExpr
  | If : KCondExpr → KBlock → (Option KExpr) → KExpr
  | Match : KCondExpr → KMatchArmList → KExpr
  | Lambda : KPatList → KExpr → KExpr
  | Forall : String → String → KExpr → KExpr
  | Exists : String → String → KExpr → KExpr
  | Let : KPat → (Option KType) → KExpr → KExpr → KExpr
inductive KExprList where
  | Nil : KExprList
  | Single : KExpr → KExprList
  | Cons : KExpr → KExprList → KExprList
inductive KFieldInit where
  | Shorthand : String → KFieldInit
  | Init : String → KExpr → KFieldInit
  | Spread : KExpr → KFieldInit
inductive KFieldInitList where
  | Nil : KFieldInitList
  | Single : KFieldInit → KFieldInitList
  | Cons : KFieldInit → KFieldInitList → KFieldInitList
inductive KHandleArm where
  | Arm : KStatePat → KExpr → KHandleArm
inductive KHandleArmList where
  | Nil : KHandleArmList
  | Single : KHandleArm → KHandleArmList
  | Cons : KHandleArm → KHandleArmList → KHandleArmList
inductive KListElem where
  | Expr : KExpr → KListElem
  | Spread : KExpr → KListElem
inductive KListElemList where
  | Nil : KListElemList
  | Single : KListElem → KListElemList
  | Cons : KListElem → KListElemList → KListElemList
inductive KMatchArm where
  | Arm : KPat → (Option KBlock) → KExpr → KMatchArm
inductive KMatchArmList where
  | Nil : KMatchArmList
  | Single : KMatchArm → KMatchArmList
  | Cons : KMatchArm → KMatchArmList → KMatchArmList
inductive KStmt where
  | Let : KPat → (Option KType) → KExpr → KStmt
  | Requires : KExpr → KStmt
  | Emit : KExpr → KStmt
  | Discard : KExpr → KStmt
  | Expr : KExpr → KStmt
end
inductive KParam where
  | Param : String → KType → KParam
inductive KParamList where
  | Nil : KParamList
  | Single : KParam → KParamList
  | Cons : KParam → KParamList → KParamList
inductive KTapeDiff where
  | Read : String → KPat → KTapeDiff
  | Write : String → KPat → KExpr → KTapeDiff
inductive KTapeDiffList where
  | Nil : KTapeDiffList
  | Single : KTapeDiff → KTapeDiffList
  | Cons : KTapeDiff → KTapeDiffList → KTapeDiffList
inductive KRuleSecondBrace where
  | None : KRuleSecondBrace
  | Diffs : KTapeDiffList → KRuleSecondBrace
mutual
inductive KStateExpr where
  | Unit : String → KStateExpr
  | Tuple : String → KExprList → KStateExpr
  | Struct : String → KFieldInitList → KStateExpr
  | If : KCondExpr → KStateExpr → KStateExpr → KStateExpr
  | Match : KCondExpr → KStateMatchArmList → KStateExpr
inductive KStateMatchArm where
  | Arm : KPat → KStateExpr → KStateMatchArm
inductive KStateMatchArmList where
  | Single : KStateMatchArm → KStateMatchArmList
  | Cons : KStateMatchArm → KStateMatchArmList → KStateMatchArmList
end
inductive KTapeOrInit where
  | ReadOrInit : String → KExpr → KTapeOrInit
  | ReadWild : String → KTapeOrInit
  | WriteExpr : String → KExpr → KExpr → KTapeOrInit
  | WriteWild : String → KExpr → KTapeOrInit
inductive KTapeOrInitList where
  | Nil : KTapeOrInitList
  | Single : KTapeOrInit → KTapeOrInitList
  | Cons : KTapeOrInit → KTapeOrInitList → KTapeOrInitList
inductive KRuleBody where
  | Plain : KTapeDiffList → KRuleBody
  | TransTuple : KStatePat → String → KExprList → KTapeDiffList → KRuleBody
  | TransIf : KStatePat → KCondExpr → KStateExpr → KStateExpr → KTapeDiffList → KRuleBody
  | TransMatch : KStatePat → KCondExpr → KStateMatchArmList → KTapeDiffList → KRuleBody
  | TransBrace : KStatePat → String → KTapeOrInitList → KRuleSecondBrace → KRuleBody
inductive KRuleDecl where
  | Rule : String → (Option KParamList) → (Option KType) → KRuleBody → (Option KBlock) → KRuleDecl
  | OverrideRule : String → (Option KParamList) → (Option KType) → KRuleBody → (Option KBlock) → KRuleDecl
inductive KFieldDecl where
  | Field : String → KType → KFieldDecl
inductive KTapeDecl where
  | Rw : String → KType → KTapeDecl
  | Ro : String → KType → KTapeDecl
  | Spread : String → KTapeDecl
inductive KTapeDeclList where
  | Nil : KTapeDeclList
  | Single : KTapeDecl → KTapeDeclList
  | Cons : KTapeDecl → KTapeDeclList → KTapeDeclList
inductive KFieldDeclList where
  | Nil : KFieldDeclList
  | Single : KFieldDecl → KFieldDeclList
  | Cons : KFieldDecl → KFieldDeclList → KFieldDeclList
inductive KVariantDecl where
  | Unit : String → KVariantDecl
  | Tuple : String → KTypeList → KVariantDecl
  | Struct : String → KFieldDeclList → KVariantDecl
  | TermUnit : String → KVariantDecl
  | TermTuple : String → KTypeList → KVariantDecl
  | TermStruct : String → KFieldDeclList → KVariantDecl
inductive KVariantList where
  | Nil : KVariantList
  | Single : KVariantDecl → KVariantList
  | Cons : KVariantDecl → KVariantList → KVariantList
inductive KMachineItem where
  | Tapes : KTapeDeclList → KMachineItem
  | States : KVariantList → KMachineItem
  | Rule : KRuleDecl → KMachineItem
  | RemoveRule : String → KMachineItem
inductive KLawBody where
  | Expr : KExpr → KLawBody
  | ForallSlice : KListPatElemList → String → String → KExpr → KLawBody
  | ForallVals : KParamList → KExpr → KLawBody
inductive KMappingArm where
  | Arm : KPat → KPat → KMappingArm
inductive KAttr where
  | Flag : String → KAttr
  | Arg : String → String → KAttr
  | Decreases : KExpr → KAttr
inductive KIdList where
  | Nil : KIdList
  | Single : String → KIdList
  | Cons : String → KIdList → KIdList
inductive KOptTypeParams where
  | None : KOptTypeParams
  | Some : KIdList → KOptTypeParams
inductive KFnDecl where
  | Fn : (List KAttr) → String → KOptTypeParams → KParamList → KType → (Option KExpr) → KBlock → KFnDecl
  | PartialFn : (List KAttr) → String → KOptTypeParams → KParamList → KType → (Option KExpr) → KBlock → KFnDecl
inductive KFormatTarget where
  | NonTerm : String → KFormatTarget
  | Ctor : String → String → KFormatTarget
  | CtorField : String → String → String → KFormatTarget
inductive KFormatTargetList where
  | Single : KFormatTarget → KFormatTargetList
  | Cons : KFormatTarget → KFormatTargetList → KFormatTargetList
inductive KStrLitList where
  | Single : String → KStrLitList
  | Cons : String → KStrLitList → KStrLitList
inductive KFormatArgs where
  | Lits : KStrLitList → KFormatArgs
  | Inside : String → String → KFormatArgs
  | Targets : KFormatTargetList → KFormatArgs
  | OptTargets : String → KFormatTargetList → KFormatArgs
inductive KFormatDir where
  | Scoped : KFormatTargetList → (List KFormatDir) → KFormatDir
  | Rule : String → KFormatArgs → KFormatDir
inductive KGrammarRhs where
  | Ctor : String → String → KIdList → KGrammarRhs
  | UnitCtor : String → String → KGrammarRhs
  | BracketVar : String → KGrammarRhs
inductive KGrammarSym where
  | Lit : String → KGrammarSym
  | TokCap : String → String → KGrammarSym
  | TokVariant : String → String → KIdList → KGrammarSym
  | NonTerm : String → KGrammarSym
  | TypedOne : String → String → KGrammarSym
  | TypedOpt : String → String → KGrammarSym
  | TypedMany0 : String → String → KGrammarSym
  | TypedMany1 : String → String → KGrammarSym
  | TypedSep0 : String → String → String → KGrammarSym
  | TypedSep1 : String → String → String → KGrammarSym
  | TypedCall : String → String → KExprList → KGrammarSym
  | ByteRead : String → String → String → KExprList → KGrammarSym
inductive KQualCtor where
  | Ctor : String → String → KQualCtor
inductive KQualCtorList where
  | Single : KQualCtor → KQualCtorList
  | Cons : KQualCtor → KQualCtorList → KQualCtorList
inductive KPrecLevel where
  | Left : KQualCtorList → KPrecLevel
  | Right : KQualCtorList → KPrecLevel
  | NonAssoc : KQualCtorList → KPrecLevel
  | Default : KQualCtorList → KPrecLevel
mutual
inductive KGrammarIdentTail where
  | NonTermBlock : String → (List KGrammarItemDecl) → KGrammarIdentTail
  | NonTermBlockSelf : (List KGrammarItemDecl) → KGrammarIdentTail
  | ParamNonTermBlock : KParamList → String → (List KGrammarItemDecl) → KGrammarIdentTail
  | TokCapRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TokVariantRule : String → KIdList → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedOneRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedOptRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedMany0Rule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedMany1Rule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedSep0Rule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedSep1Rule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedCallRule : String → KExprList → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | ByteReadRule : String → String → KExprList → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | NonTermRule : (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
inductive KGrammarItemDecl where
  | InlineToken : (List KAttr) → String → (Option KType) → String → KGrammarItemDecl
  | Precedence : (List KPrecLevel) → KGrammarItemDecl
  | Format : (List KFormatDir) → KGrammarItemDecl
  | RuleEmpty : KGrammarRhs → KGrammarItemDecl
  | RuleLead : KGrammarSym → (List KGrammarSym) → KGrammarRhs → KGrammarItemDecl
  | IdentRule : String → KGrammarIdentTail → KGrammarItemDecl
end
inductive KHookBind where
  | Bind : String → String → KExprList → KExpr → KHookBind
inductive KHookBindList where
  | Nil : KHookBindList
  | Single : KHookBind → KHookBindList
  | Cons : KHookBind → KHookBindList → KHookBindList
inductive KLawDecl where
  | Law : String → KLawBody → KLawDecl
inductive KHookItem where
  | FnSig : String → KParamList → KType → KHookItem
  | Law : KLawDecl → KHookItem
inductive KMachineDecl where
  | Machine : String → (Option KIdList) → (Option String) → (Option String) → (List KMachineItem) → KMachineDecl
inductive KMappingArmList where
  | Nil : KMappingArmList
  | Single : KMappingArm → KMappingArmList
  | Cons : KMappingArm → KMappingArmList → KMappingArmList
inductive KTestDecl where
  | Test : String → (Option KHookBindList) → KBlock → KTestDecl
inductive KTokenDecl where
  | Spread : String → KTokenDecl
  | Token : (List KAttr) → String → (Option KType) → String → KTokenDecl
inductive KTokenDeclList where
  | Nil : KTokenDeclList
  | Single : KTokenDecl → KTokenDeclList
  | Cons : KTokenDecl → KTokenDeclList → KTokenDeclList
inductive KTopItem where
  | Import : String → KIdList → KTopItem
  | Const : String → KType → KExpr → KTopItem
  | Struct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | LinearStruct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | AffineStruct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | Enum : String → KOptTypeParams → KVariantList → KTopItem
  | Fn : KFnDecl → KTopItem
  | TapesGroup : String → KTapeDeclList → KTopItem
  | Machine : KMachineDecl → KTopItem
  | Effect : String → (List KHookItem) → KTopItem
  | Law : KLawDecl → KTopItem
  | Mapping : String → KType → KType → KMappingArmList → KTopItem
  | TokensGroup : String → KTokenDeclList → KTopItem
  | Grammar : String → String → String → (List KGrammarItemDecl) → KTopItem
  | Query : String → KParamList → KType → KBlock → KTopItem
  | Pub : KTopItem → KTopItem
inductive KProgram where
  | Program : (List KTopItem) → (List KTestDecl) → KProgram

end KayoSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
mutual
def __kayo_canon_KType (x : KType) : String :=
  match x with
  | .Unit => "ctor(KType::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Bool => "ctor(KType::Bool" ++ String.intercalate ", " [] ++ ")"
  | .U8 => "ctor(KType::U8" ++ String.intercalate ", " [] ++ ")"
  | .U16 => "ctor(KType::U16" ++ String.intercalate ", " [] ++ ")"
  | .U32 => "ctor(KType::U32" ++ String.intercalate ", " [] ++ ")"
  | .U64 => "ctor(KType::U64" ++ String.intercalate ", " [] ++ ")"
  | .I64 => "ctor(KType::I64" ++ String.intercalate ", " [] ++ ")"
  | .U256 => "ctor(KType::U256" ++ String.intercalate ", " [] ++ ")"
  | .F32 => "ctor(KType::F32" ++ String.intercalate ", " [] ++ ")"
  | .F64 => "ctor(KType::F64" ++ String.intercalate ", " [] ++ ")"
  | .Int => "ctor(KType::Int" ++ String.intercalate ", " [] ++ ")"
  | .Str => "ctor(KType::Str" ++ String.intercalate ", " [] ++ ")"
  | .Bytes => "ctor(KType::Bytes" ++ String.intercalate ", " [] ++ ")"
  | .Named a0 => "ctor(KType::Named(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .LiteralRange a0 a1 => "ctor(KType::LiteralRange(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Any => "ctor(KType::Any" ++ String.intercalate ", " [] ++ ")"
  | .Conflict => "ctor(KType::Conflict" ++ String.intercalate ", " [] ++ ")"
  | .MachineStep a0 => "ctor(KType::MachineStep(" ++ String.intercalate ", " [(__kayo_canon_KType a0)] ++ "))"
  | .MachineTapes a0 => "ctor(KType::MachineTapes(" ++ String.intercalate ", " [(__kayo_canon_KType a0)] ++ "))"
  | .Generic a0 a1 => "ctor(KType::Generic(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTypeList a1)] ++ "))"
  | .Tuple a0 a1 => "ctor(KType::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KTypeList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KTypeList (x : KTypeList) : String :=
  match x with
  | .Nil => "ctor(KTypeList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTypeList::Single(" ++ String.intercalate ", " [(__kayo_canon_KType a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTypeList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KTypeList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KType := ⟨__kayo_canon_KType⟩
instance : Repr KType where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KTypeList := ⟨__kayo_canon_KTypeList⟩
instance : Repr KTypeList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KType : KType → Nat
  | .Unit => 0
  | .Bool => 1
  | .U8 => 2
  | .U16 => 3
  | .U32 => 4
  | .U64 => 5
  | .I64 => 6
  | .U256 => 7
  | .F32 => 8
  | .F64 => 9
  | .Int => 10
  | .Str => 11
  | .Bytes => 12
  | .Named _ => 13
  | .LiteralRange _ _ => 14
  | .Any => 15
  | .Conflict => 16
  | .MachineStep _ => 17
  | .MachineTapes _ => 18
  | .Generic _ _ => 19
  | .Tuple _ _ => 20
def __kayo_tag_KTypeList : KTypeList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KType (x y : KType) : Ordering :=
  match x with
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 0 (__kayo_tag_KType y)
  | .Bool => match y with | .Bool => Ordering.eq | _ => compare 1 (__kayo_tag_KType y)
  | .U8 => match y with | .U8 => Ordering.eq | _ => compare 2 (__kayo_tag_KType y)
  | .U16 => match y with | .U16 => Ordering.eq | _ => compare 3 (__kayo_tag_KType y)
  | .U32 => match y with | .U32 => Ordering.eq | _ => compare 4 (__kayo_tag_KType y)
  | .U64 => match y with | .U64 => Ordering.eq | _ => compare 5 (__kayo_tag_KType y)
  | .I64 => match y with | .I64 => Ordering.eq | _ => compare 6 (__kayo_tag_KType y)
  | .U256 => match y with | .U256 => Ordering.eq | _ => compare 7 (__kayo_tag_KType y)
  | .F32 => match y with | .F32 => Ordering.eq | _ => compare 8 (__kayo_tag_KType y)
  | .F64 => match y with | .F64 => Ordering.eq | _ => compare 9 (__kayo_tag_KType y)
  | .Int => match y with | .Int => Ordering.eq | _ => compare 10 (__kayo_tag_KType y)
  | .Str => match y with | .Str => Ordering.eq | _ => compare 11 (__kayo_tag_KType y)
  | .Bytes => match y with | .Bytes => Ordering.eq | _ => compare 12 (__kayo_tag_KType y)
  | .Named a0 => match y with | .Named b0 => (KayoCmp.kCmp a0 b0) | _ => compare 13 (__kayo_tag_KType y)
  | .LiteralRange a0 a1 => match y with | .LiteralRange b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 14 (__kayo_tag_KType y)
  | .Any => match y with | .Any => Ordering.eq | _ => compare 15 (__kayo_tag_KType y)
  | .Conflict => match y with | .Conflict => Ordering.eq | _ => compare 16 (__kayo_tag_KType y)
  | .MachineStep a0 => match y with | .MachineStep b0 => (__kayo_cmp_KType a0 b0) | _ => compare 17 (__kayo_tag_KType y)
  | .MachineTapes a0 => match y with | .MachineTapes b0 => (__kayo_cmp_KType a0 b0) | _ => compare 18 (__kayo_tag_KType y)
  | .Generic a0 a1 => match y with | .Generic b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTypeList a1 b1) | o => o) | _ => compare 19 (__kayo_tag_KType y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (__kayo_cmp_KType a0 b0) with | .eq => (__kayo_cmp_KTypeList a1 b1) | o => o) | _ => compare 20 (__kayo_tag_KType y)
termination_by structural x
def __kayo_cmp_KTypeList (x y : KTypeList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTypeList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KType a0 b0) | _ => compare 1 (__kayo_tag_KTypeList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KType a0 b0) with | .eq => (__kayo_cmp_KTypeList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTypeList y)
termination_by structural x
end
instance : KayoCmp KType := ⟨__kayo_cmp_KType⟩
instance : BEq KType := ⟨fun x y => __kayo_cmp_KType x y == .eq⟩
instance : KayoKeyOrd KType := ⟨fun x y => __kayo_cmp_KType x y == .lt⟩
instance : KayoCmp KTypeList := ⟨__kayo_cmp_KTypeList⟩
instance : BEq KTypeList := ⟨fun x y => __kayo_cmp_KTypeList x y == .eq⟩
instance : KayoKeyOrd KTypeList := ⟨fun x y => __kayo_cmp_KTypeList x y == .lt⟩
def __kayo_canon_KEffectBind (x : KEffectBind) : String :=
  match x with
  | .Bind a0 a1 => "ctor(KEffectBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KEffectBind := ⟨__kayo_canon_KEffectBind⟩
instance : Repr KEffectBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KEffectBind (x y : KEffectBind) : Ordering :=
  match x with
  | .Bind a0 a1 => match y with | .Bind b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KEffectBind := ⟨__kayo_cmp_KEffectBind⟩
instance : BEq KEffectBind := ⟨fun x y => __kayo_cmp_KEffectBind x y == .eq⟩
instance : KayoKeyOrd KEffectBind := ⟨fun x y => __kayo_cmp_KEffectBind x y == .lt⟩
mutual
def __kayo_canon_KEffectBindList (x : KEffectBindList) : String :=
  match x with
  | .Nil => "ctor(KEffectBindList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .One a0 a1 => "ctor(KEffectBindList::One(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Single a0 => "ctor(KEffectBindList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KEffectBindList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KEffectBindList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KEffectBindList := ⟨__kayo_canon_KEffectBindList⟩
instance : Repr KEffectBindList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KEffectBindList : KEffectBindList → Nat
  | .Nil => 0
  | .One _ _ => 1
  | .Single _ => 2
  | .Cons _ _ => 3
mutual
def __kayo_cmp_KEffectBindList (x y : KEffectBindList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KEffectBindList y)
  | .One a0 a1 => match y with | .One b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KEffectBindList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KEffectBindList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KEffectBindList a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KEffectBindList y)
termination_by structural x
end
instance : KayoCmp KEffectBindList := ⟨__kayo_cmp_KEffectBindList⟩
instance : BEq KEffectBindList := ⟨fun x y => __kayo_cmp_KEffectBindList x y == .eq⟩
instance : KayoKeyOrd KEffectBindList := ⟨fun x y => __kayo_cmp_KEffectBindList x y == .lt⟩
def __kayo_canon_KBitField (x : KBitField) : String :=
  match x with
  | .Lit a0 a1 => "ctor(KBitField::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .HexLit a0 a1 => "ctor(KBitField::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Var a0 a1 => "ctor(KBitField::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KBitField := ⟨__kayo_canon_KBitField⟩
instance : Repr KBitField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KBitField : KBitField → Nat
  | .Lit _ _ => 0
  | .HexLit _ _ => 1
  | .Var _ _ => 2
def __kayo_cmp_KBitField (x y : KBitField) : Ordering :=
  match x with
  | .Lit a0 a1 => match y with | .Lit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KBitField y)
  | .HexLit a0 a1 => match y with | .HexLit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KBitField y)
  | .Var a0 a1 => match y with | .Var b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KBitField y)
instance : KayoCmp KBitField := ⟨__kayo_cmp_KBitField⟩
instance : BEq KBitField := ⟨fun x y => __kayo_cmp_KBitField x y == .eq⟩
instance : KayoKeyOrd KBitField := ⟨fun x y => __kayo_cmp_KBitField x y == .lt⟩
mutual
def __kayo_canon_KBitFieldList (x : KBitFieldList) : String :=
  match x with
  | .Nil => "ctor(KBitFieldList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KBitFieldList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KBitFieldList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KBitFieldList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KBitFieldList := ⟨__kayo_canon_KBitFieldList⟩
instance : Repr KBitFieldList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KBitFieldList : KBitFieldList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KBitFieldList (x y : KBitFieldList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KBitFieldList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KBitFieldList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KBitFieldList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KBitFieldList y)
termination_by structural x
end
instance : KayoCmp KBitFieldList := ⟨__kayo_cmp_KBitFieldList⟩
instance : BEq KBitFieldList := ⟨fun x y => __kayo_cmp_KBitFieldList x y == .eq⟩
instance : KayoKeyOrd KBitFieldList := ⟨fun x y => __kayo_cmp_KBitFieldList x y == .lt⟩
mutual
def __kayo_canon_KFieldPat (x : KFieldPat) : String :=
  match x with
  | .Shorthand a0 => "ctor(KFieldPat::Shorthand(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Field a0 a1 => "ctor(KFieldPat::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KPat a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldPatList (x : KFieldPatList) : String :=
  match x with
  | .Nil => "ctor(KFieldPatList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Rest => "ctor(KFieldPatList::Rest" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldPatList::Single(" ++ String.intercalate ", " [(__kayo_canon_KFieldPat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldPatList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KFieldPat a0), (__kayo_canon_KFieldPatList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KListPatElem (x : KListPatElem) : String :=
  match x with
  | .Elem a0 => "ctor(KListPatElem::Elem(" ++ String.intercalate ", " [(__kayo_canon_KPat a0)] ++ "))"
  | .RestWild => "ctor(KListPatElem::RestWild" ++ String.intercalate ", " [] ++ ")"
  | .RestBind a0 => "ctor(KListPatElem::RestBind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
def __kayo_canon_KListPatElemList (x : KListPatElemList) : String :=
  match x with
  | .Nil => "ctor(KListPatElemList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KListPatElemList::Single(" ++ String.intercalate ", " [(__kayo_canon_KListPatElem a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KListPatElemList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KListPatElem a0), (__kayo_canon_KListPatElemList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KPat (x : KPat) : String :=
  match x with
  | .Wild => "ctor(KPat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Var a0 => "ctor(KPat::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntLit a0 => "ctor(KPat::IntLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .DecLit a0 => "ctor(KPat::DecLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .HexLit a0 => "ctor(KPat::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatLit a0 => "ctor(KPat::FloatLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .BoolTrue => "ctor(KPat::BoolTrue" ++ String.intercalate ", " [] ++ ")"
  | .BoolFalse => "ctor(KPat::BoolFalse" ++ String.intercalate ", " [] ++ ")"
  | .StrLit a0 => "ctor(KPat::StrLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unit => "ctor(KPat::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Tuple a0 a1 => "ctor(KPat::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPatList a1)] ++ "))"
  | .List a0 => "ctor(KPat::List(" ++ String.intercalate ", " [(__kayo_canon_KListPatElemList a0)] ++ "))"
  | .CtorTuple a0 a1 a2 => "ctor(KPat::CtorTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KPatList a2)] ++ "))"
  | .CtorStruct a0 a1 a2 => "ctor(KPat::CtorStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KFieldPatList a2)] ++ "))"
  | .CtorUnit a0 a1 => "ctor(KPat::CtorUnit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KPat::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldPatList a1)] ++ "))"
  | .AnonStruct a0 => "ctor(KPat::AnonStruct(" ++ String.intercalate ", " [(__kayo_canon_KFieldPatList a0)] ++ "))"
  | .Bits a0 => "ctor(KPat::Bits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .At a0 a1 => "ctor(KPat::At(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KPat a1)] ++ "))"
  | .Or a0 a1 => "ctor(KPat::Or(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPat a1)] ++ "))"
termination_by structural x
def __kayo_canon_KPatList (x : KPatList) : String :=
  match x with
  | .Nil => "ctor(KPatList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KPatList::Single(" ++ String.intercalate ", " [(__kayo_canon_KPat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KPatList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPatList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFieldPat := ⟨__kayo_canon_KFieldPat⟩
instance : Repr KFieldPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldPatList := ⟨__kayo_canon_KFieldPatList⟩
instance : Repr KFieldPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListPatElem := ⟨__kayo_canon_KListPatElem⟩
instance : Repr KListPatElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListPatElemList := ⟨__kayo_canon_KListPatElemList⟩
instance : Repr KListPatElemList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KPat := ⟨__kayo_canon_KPat⟩
instance : Repr KPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KPatList := ⟨__kayo_canon_KPatList⟩
instance : Repr KPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KFieldPat : KFieldPat → Nat
  | .Shorthand _ => 0
  | .Field _ _ => 1
def __kayo_tag_KFieldPatList : KFieldPatList → Nat
  | .Nil => 0
  | .Rest => 1
  | .Single _ => 2
  | .Cons _ _ => 3
def __kayo_tag_KListPatElem : KListPatElem → Nat
  | .Elem _ => 0
  | .RestWild => 1
  | .RestBind _ => 2
def __kayo_tag_KListPatElemList : KListPatElemList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KPat : KPat → Nat
  | .Wild => 0
  | .Var _ => 1
  | .IntLit _ => 2
  | .DecLit _ => 3
  | .HexLit _ => 4
  | .FloatLit _ => 5
  | .BoolTrue => 6
  | .BoolFalse => 7
  | .StrLit _ => 8
  | .Unit => 9
  | .Tuple _ _ => 10
  | .List _ => 11
  | .CtorTuple _ _ _ => 12
  | .CtorStruct _ _ _ => 13
  | .CtorUnit _ _ => 14
  | .Struct _ _ => 15
  | .AnonStruct _ => 16
  | .Bits _ => 17
  | .At _ _ => 18
  | .Or _ _ => 19
def __kayo_tag_KPatList : KPatList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KFieldPat (x y : KFieldPat) : Ordering :=
  match x with
  | .Shorthand a0 => match y with | .Shorthand b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFieldPat y)
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KPat a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFieldPat y)
termination_by structural x
def __kayo_cmp_KFieldPatList (x y : KFieldPatList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KFieldPatList y)
  | .Rest => match y with | .Rest => Ordering.eq | _ => compare 1 (__kayo_tag_KFieldPatList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KFieldPat a0 b0) | _ => compare 2 (__kayo_tag_KFieldPatList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KFieldPat a0 b0) with | .eq => (__kayo_cmp_KFieldPatList a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KFieldPatList y)
termination_by structural x
def __kayo_cmp_KListPatElem (x y : KListPatElem) : Ordering :=
  match x with
  | .Elem a0 => match y with | .Elem b0 => (__kayo_cmp_KPat a0 b0) | _ => compare 0 (__kayo_tag_KListPatElem y)
  | .RestWild => match y with | .RestWild => Ordering.eq | _ => compare 1 (__kayo_tag_KListPatElem y)
  | .RestBind a0 => match y with | .RestBind b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KListPatElem y)
termination_by structural x
def __kayo_cmp_KListPatElemList (x y : KListPatElemList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KListPatElemList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KListPatElem a0 b0) | _ => compare 1 (__kayo_tag_KListPatElemList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KListPatElem a0 b0) with | .eq => (__kayo_cmp_KListPatElemList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KListPatElemList y)
termination_by structural x
def __kayo_cmp_KPat (x y : KPat) : Ordering :=
  match x with
  | .Wild => match y with | .Wild => Ordering.eq | _ => compare 0 (__kayo_tag_KPat y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KPat y)
  | .IntLit a0 => match y with | .IntLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KPat y)
  | .DecLit a0 => match y with | .DecLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KPat y)
  | .HexLit a0 => match y with | .HexLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_KPat y)
  | .FloatLit a0 => match y with | .FloatLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_KPat y)
  | .BoolTrue => match y with | .BoolTrue => Ordering.eq | _ => compare 6 (__kayo_tag_KPat y)
  | .BoolFalse => match y with | .BoolFalse => Ordering.eq | _ => compare 7 (__kayo_tag_KPat y)
  | .StrLit a0 => match y with | .StrLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_KPat y)
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 9 (__kayo_tag_KPat y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (__kayo_cmp_KPat a0 b0) with | .eq => (__kayo_cmp_KPatList a1 b1) | o => o) | _ => compare 10 (__kayo_tag_KPat y)
  | .List a0 => match y with | .List b0 => (__kayo_cmp_KListPatElemList a0 b0) | _ => compare 11 (__kayo_tag_KPat y)
  | .CtorTuple a0 a1 a2 => match y with | .CtorTuple b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KPatList a2 b2) | o => o) | o => o) | _ => compare 12 (__kayo_tag_KPat y)
  | .CtorStruct a0 a1 a2 => match y with | .CtorStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KFieldPatList a2 b2) | o => o) | o => o) | _ => compare 13 (__kayo_tag_KPat y)
  | .CtorUnit a0 a1 => match y with | .CtorUnit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 14 (__kayo_tag_KPat y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldPatList a1 b1) | o => o) | _ => compare 15 (__kayo_tag_KPat y)
  | .AnonStruct a0 => match y with | .AnonStruct b0 => (__kayo_cmp_KFieldPatList a0 b0) | _ => compare 16 (__kayo_tag_KPat y)
  | .Bits a0 => match y with | .Bits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 17 (__kayo_tag_KPat y)
  | .At a0 a1 => match y with | .At b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KPat a1 b1) | o => o) | _ => compare 18 (__kayo_tag_KPat y)
  | .Or a0 a1 => match y with | .Or b0 b1 => (match (__kayo_cmp_KPat a0 b0) with | .eq => (__kayo_cmp_KPat a1 b1) | o => o) | _ => compare 19 (__kayo_tag_KPat y)
termination_by structural x
def __kayo_cmp_KPatList (x y : KPatList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KPatList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KPat a0 b0) | _ => compare 1 (__kayo_tag_KPatList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KPat a0 b0) with | .eq => (__kayo_cmp_KPatList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KPatList y)
termination_by structural x
end
instance : KayoCmp KFieldPat := ⟨__kayo_cmp_KFieldPat⟩
instance : BEq KFieldPat := ⟨fun x y => __kayo_cmp_KFieldPat x y == .eq⟩
instance : KayoKeyOrd KFieldPat := ⟨fun x y => __kayo_cmp_KFieldPat x y == .lt⟩
instance : KayoCmp KFieldPatList := ⟨__kayo_cmp_KFieldPatList⟩
instance : BEq KFieldPatList := ⟨fun x y => __kayo_cmp_KFieldPatList x y == .eq⟩
instance : KayoKeyOrd KFieldPatList := ⟨fun x y => __kayo_cmp_KFieldPatList x y == .lt⟩
instance : KayoCmp KListPatElem := ⟨__kayo_cmp_KListPatElem⟩
instance : BEq KListPatElem := ⟨fun x y => __kayo_cmp_KListPatElem x y == .eq⟩
instance : KayoKeyOrd KListPatElem := ⟨fun x y => __kayo_cmp_KListPatElem x y == .lt⟩
instance : KayoCmp KListPatElemList := ⟨__kayo_cmp_KListPatElemList⟩
instance : BEq KListPatElemList := ⟨fun x y => __kayo_cmp_KListPatElemList x y == .eq⟩
instance : KayoKeyOrd KListPatElemList := ⟨fun x y => __kayo_cmp_KListPatElemList x y == .lt⟩
instance : KayoCmp KPat := ⟨__kayo_cmp_KPat⟩
instance : BEq KPat := ⟨fun x y => __kayo_cmp_KPat x y == .eq⟩
instance : KayoKeyOrd KPat := ⟨fun x y => __kayo_cmp_KPat x y == .lt⟩
instance : KayoCmp KPatList := ⟨__kayo_cmp_KPatList⟩
instance : BEq KPatList := ⟨fun x y => __kayo_cmp_KPatList x y == .eq⟩
instance : KayoKeyOrd KPatList := ⟨fun x y => __kayo_cmp_KPatList x y == .lt⟩
def __kayo_canon_KStatePat (x : KStatePat) : String :=
  match x with
  | .Unit a0 => "ctor(KStatePat::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStatePat::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStatePat::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KStatePat := ⟨__kayo_canon_KStatePat⟩
instance : Repr KStatePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KStatePat : KStatePat → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
def __kayo_cmp_KStatePat (x y : KStatePat) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KStatePat y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStatePat y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KStatePat y)
instance : KayoCmp KStatePat := ⟨__kayo_cmp_KStatePat⟩
instance : BEq KStatePat := ⟨fun x y => __kayo_cmp_KStatePat x y == .eq⟩
instance : KayoKeyOrd KStatePat := ⟨fun x y => __kayo_cmp_KStatePat x y == .lt⟩
mutual
def __kayo_canon_KBlock (x : KBlock) : String :=
  match x with
  | .Empty => "ctor(KBlock::Empty" ++ String.intercalate ", " [] ++ ")"
  | .Tail a0 => "ctor(KBlock::Tail(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .ExprSeq a0 a1 => "ctor(KBlock::ExprSeq(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KBlock a1)] ++ "))"
  | .StmtSeq a0 a1 => "ctor(KBlock::StmtSeq(" ++ String.intercalate ", " [(__kayo_canon_KStmt a0), (__kayo_canon_KBlock a1)] ++ "))"
termination_by structural x
def __kayo_canon_KCondExpr (x : KCondExpr) : String :=
  match x with
  | .Wrap a0 => "ctor(KCondExpr::Wrap(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KExpr (x : KExpr) : String :=
  match x with
  | .Unconstrained a0 => "ctor(KExpr::Unconstrained(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unit => "ctor(KExpr::Unit" ++ String.intercalate ", " [] ++ ")"
  | .IntLit a0 => "ctor(KExpr::IntLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FixedLit a0 a1 => "ctor(KExpr::FixedLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .HexLit a0 => "ctor(KExpr::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatLit a0 => "ctor(KExpr::FloatLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .BoolTrue => "ctor(KExpr::BoolTrue" ++ String.intercalate ", " [] ++ ")"
  | .BoolFalse => "ctor(KExpr::BoolFalse" ++ String.intercalate ", " [] ++ ")"
  | .StrLit a0 => "ctor(KExpr::StrLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Var a0 => "ctor(KExpr::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Block a0 => "ctor(KExpr::Block(" ++ String.intercalate ", " [(__kayo_canon_KBlock a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KExpr::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExprList a1)] ++ "))"
  | .List a0 => "ctor(KExpr::List(" ++ String.intercalate ", " [(__kayo_canon_KListElemList a0)] ++ "))"
  | .StructLit a0 a1 => "ctor(KExpr::StructLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .Call a0 a1 => "ctor(KExpr::Call(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExprList a1)] ++ "))"
  | .QualPath a0 a1 => "ctor(KExpr::QualPath(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .QualCall a0 a1 a2 => "ctor(KExpr::QualCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExprList a2)] ++ "))"
  | .QualStruct a0 a1 a2 => "ctor(KExpr::QualStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KFieldInitList a2)] ++ "))"
  | .MachineInit a0 a1 => "ctor(KExpr::MachineInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .MachineRun a0 a1 => "ctor(KExpr::MachineRun(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .Field a0 a1 => "ctor(KExpr::Field(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Index a0 a1 => "ctor(KExpr::Index(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .MethodCall a0 a1 a2 => "ctor(KExpr::MethodCall(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1), (__kayo_canon_KExprList a2)] ++ "))"
  | .Try a0 => "ctor(KExpr::Try(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Handle a0 a1 => "ctor(KExpr::Handle(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KHandleArmList a1)] ++ "))"
  | .HandleEffect a0 a1 => "ctor(KExpr::HandleEffect(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .IsPat a0 a1 => "ctor(KExpr::IsPat(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Neg a0 => "ctor(KExpr::Neg(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Not a0 => "ctor(KExpr::Not(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Mul a0 a1 => "ctor(KExpr::Mul(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Div a0 a1 => "ctor(KExpr::Div(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Rem a0 a1 => "ctor(KExpr::Rem(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Add a0 a1 => "ctor(KExpr::Add(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Sub a0 a1 => "ctor(KExpr::Sub(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Concat a0 a1 => "ctor(KExpr::Concat(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Shl a0 a1 => "ctor(KExpr::Shl(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Shr a0 a1 => "ctor(KExpr::Shr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitAnd a0 a1 => "ctor(KExpr::BitAnd(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitXor a0 a1 => "ctor(KExpr::BitXor(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitOr a0 a1 => "ctor(KExpr::BitOr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Eq a0 a1 => "ctor(KExpr::Eq(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Ne a0 a1 => "ctor(KExpr::Ne(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Lt a0 a1 => "ctor(KExpr::Lt(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Le a0 a1 => "ctor(KExpr::Le(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Gt a0 a1 => "ctor(KExpr::Gt(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Ge a0 a1 => "ctor(KExpr::Ge(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .And a0 a1 => "ctor(KExpr::And(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Or a0 a1 => "ctor(KExpr::Or(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Implies a0 a1 => "ctor(KExpr::Implies(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Pipe a0 a1 => "ctor(KExpr::Pipe(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .If a0 a1 a2 => "ctor(KExpr::If(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), (__kayo_canon_KBlock a1), (__kayo_canon_KBlock_nested0 a2)] ++ "))"
  | .Match a0 a1 => "ctor(KExpr::Match(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), (__kayo_canon_KMatchArmList a1)] ++ "))"
  | .Lambda a0 a1 => "ctor(KExpr::Lambda(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Forall a0 a1 a2 => "ctor(KExpr::Forall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Exists a0 a1 a2 => "ctor(KExpr::Exists(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Let a0 a1 a2 a3 => "ctor(KExpr::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2), (__kayo_canon_KExpr a3)] ++ "))"
termination_by structural x
def __kayo_canon_KExprList (x : KExprList) : String :=
  match x with
  | .Nil => "ctor(KExprList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KExprList::Single(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KExprList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExprList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldInit (x : KFieldInit) : String :=
  match x with
  | .Shorthand a0 => "ctor(KFieldInit::Shorthand(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Init a0 a1 => "ctor(KFieldInit::Init(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Spread a0 => "ctor(KFieldInit::Spread(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldInitList (x : KFieldInitList) : String :=
  match x with
  | .Nil => "ctor(KFieldInitList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldInitList::Single(" ++ String.intercalate ", " [(__kayo_canon_KFieldInit a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldInitList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KFieldInit a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KHandleArm (x : KHandleArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KHandleArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KHandleArmList (x : KHandleArmList) : String :=
  match x with
  | .Nil => "ctor(KHandleArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KHandleArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KHandleArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KHandleArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KHandleArm a0), (__kayo_canon_KHandleArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KListElem (x : KListElem) : String :=
  match x with
  | .Expr a0 => "ctor(KListElem::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Spread a0 => "ctor(KListElem::Spread(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KListElemList (x : KListElemList) : String :=
  match x with
  | .Nil => "ctor(KListElemList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KListElemList::Single(" ++ String.intercalate ", " [(__kayo_canon_KListElem a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KListElemList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KListElem a0), (__kayo_canon_KListElemList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KMatchArm (x : KMatchArm) : String :=
  match x with
  | .Arm a0 a1 a2 => "ctor(KMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KBlock_nested1 a1), (__kayo_canon_KExpr a2)] ++ "))"
termination_by structural x
def __kayo_canon_KMatchArmList (x : KMatchArmList) : String :=
  match x with
  | .Nil => "ctor(KMatchArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KMatchArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KMatchArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KMatchArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KMatchArm a0), (__kayo_canon_KMatchArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStmt (x : KStmt) : String :=
  match x with
  | .Let a0 a1 a2 => "ctor(KStmt::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Requires a0 => "ctor(KStmt::Requires(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Emit a0 => "ctor(KStmt::Emit(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Discard a0 => "ctor(KStmt::Discard(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Expr a0 => "ctor(KStmt::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KBlock_nested0 (x : (Option KExpr)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_KExpr a) ++ ")"
termination_by structural x
def __kayo_canon_KBlock_nested1 (x : (Option KBlock)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_KBlock a) ++ ")"
termination_by structural x
end
instance : KayoCanon KBlock := ⟨__kayo_canon_KBlock⟩
instance : Repr KBlock where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KCondExpr := ⟨__kayo_canon_KCondExpr⟩
instance : Repr KCondExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KExpr := ⟨__kayo_canon_KExpr⟩
instance : Repr KExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KExprList := ⟨__kayo_canon_KExprList⟩
instance : Repr KExprList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldInit := ⟨__kayo_canon_KFieldInit⟩
instance : Repr KFieldInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldInitList := ⟨__kayo_canon_KFieldInitList⟩
instance : Repr KFieldInitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KHandleArm := ⟨__kayo_canon_KHandleArm⟩
instance : Repr KHandleArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KHandleArmList := ⟨__kayo_canon_KHandleArmList⟩
instance : Repr KHandleArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListElem := ⟨__kayo_canon_KListElem⟩
instance : Repr KListElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListElemList := ⟨__kayo_canon_KListElemList⟩
instance : Repr KListElemList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KMatchArm := ⟨__kayo_canon_KMatchArm⟩
instance : Repr KMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KMatchArmList := ⟨__kayo_canon_KMatchArmList⟩
instance : Repr KMatchArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStmt := ⟨__kayo_canon_KStmt⟩
instance : Repr KStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KBlock : KBlock → Nat
  | .Empty => 0
  | .Tail _ => 1
  | .ExprSeq _ _ => 2
  | .StmtSeq _ _ => 3
def __kayo_tag_KExpr : KExpr → Nat
  | .Unconstrained _ => 0
  | .Unit => 1
  | .IntLit _ => 2
  | .FixedLit _ _ => 3
  | .HexLit _ => 4
  | .FloatLit _ => 5
  | .BoolTrue => 6
  | .BoolFalse => 7
  | .StrLit _ => 8
  | .Var _ => 9
  | .Block _ => 10
  | .Tuple _ _ => 11
  | .List _ => 12
  | .StructLit _ _ => 13
  | .Call _ _ => 14
  | .QualPath _ _ => 15
  | .QualCall _ _ _ => 16
  | .QualStruct _ _ _ => 17
  | .MachineInit _ _ => 18
  | .MachineRun _ _ => 19
  | .Field _ _ => 20
  | .Index _ _ => 21
  | .MethodCall _ _ _ => 22
  | .Try _ => 23
  | .Handle _ _ => 24
  | .HandleEffect _ _ => 25
  | .IsPat _ _ => 26
  | .Neg _ => 27
  | .Not _ => 28
  | .Mul _ _ => 29
  | .Div _ _ => 30
  | .Rem _ _ => 31
  | .Add _ _ => 32
  | .Sub _ _ => 33
  | .Concat _ _ => 34
  | .Shl _ _ => 35
  | .Shr _ _ => 36
  | .BitAnd _ _ => 37
  | .BitXor _ _ => 38
  | .BitOr _ _ => 39
  | .Eq _ _ => 40
  | .Ne _ _ => 41
  | .Lt _ _ => 42
  | .Le _ _ => 43
  | .Gt _ _ => 44
  | .Ge _ _ => 45
  | .And _ _ => 46
  | .Or _ _ => 47
  | .Implies _ _ => 48
  | .Pipe _ _ => 49
  | .If _ _ _ => 50
  | .Match _ _ => 51
  | .Lambda _ _ => 52
  | .Forall _ _ _ => 53
  | .Exists _ _ _ => 54
  | .Let _ _ _ _ => 55
def __kayo_tag_KExprList : KExprList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KFieldInit : KFieldInit → Nat
  | .Shorthand _ => 0
  | .Init _ _ => 1
  | .Spread _ => 2
def __kayo_tag_KFieldInitList : KFieldInitList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KHandleArmList : KHandleArmList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KListElem : KListElem → Nat
  | .Expr _ => 0
  | .Spread _ => 1
def __kayo_tag_KListElemList : KListElemList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KMatchArmList : KMatchArmList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KStmt : KStmt → Nat
  | .Let _ _ _ => 0
  | .Requires _ => 1
  | .Emit _ => 2
  | .Discard _ => 3
  | .Expr _ => 4
mutual
def __kayo_cmp_KBlock (x y : KBlock) : Ordering :=
  match x with
  | .Empty => match y with | .Empty => Ordering.eq | _ => compare 0 (__kayo_tag_KBlock y)
  | .Tail a0 => match y with | .Tail b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KBlock y)
  | .ExprSeq a0 a1 => match y with | .ExprSeq b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KBlock a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KBlock y)
  | .StmtSeq a0 a1 => match y with | .StmtSeq b0 b1 => (match (__kayo_cmp_KStmt a0 b0) with | .eq => (__kayo_cmp_KBlock a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KBlock y)
termination_by structural x
def __kayo_cmp_KCondExpr (x y : KCondExpr) : Ordering :=
  match x with
  | .Wrap a0 => match y with | .Wrap b0 => (__kayo_cmp_KExpr a0 b0)
termination_by structural x
def __kayo_cmp_KExpr (x y : KExpr) : Ordering :=
  match x with
  | .Unconstrained a0 => match y with | .Unconstrained b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KExpr y)
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 1 (__kayo_tag_KExpr y)
  | .IntLit a0 => match y with | .IntLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KExpr y)
  | .FixedLit a0 a1 => match y with | .FixedLit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KExpr y)
  | .HexLit a0 => match y with | .HexLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_KExpr y)
  | .FloatLit a0 => match y with | .FloatLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_KExpr y)
  | .BoolTrue => match y with | .BoolTrue => Ordering.eq | _ => compare 6 (__kayo_tag_KExpr y)
  | .BoolFalse => match y with | .BoolFalse => Ordering.eq | _ => compare 7 (__kayo_tag_KExpr y)
  | .StrLit a0 => match y with | .StrLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_KExpr y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 9 (__kayo_tag_KExpr y)
  | .Block a0 => match y with | .Block b0 => (__kayo_cmp_KBlock a0 b0) | _ => compare 10 (__kayo_tag_KExpr y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExprList a1 b1) | o => o) | _ => compare 11 (__kayo_tag_KExpr y)
  | .List a0 => match y with | .List b0 => (__kayo_cmp_KListElemList a0 b0) | _ => compare 12 (__kayo_tag_KExpr y)
  | .StructLit a0 a1 => match y with | .StructLit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 13 (__kayo_tag_KExpr y)
  | .Call a0 a1 => match y with | .Call b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExprList a1 b1) | o => o) | _ => compare 14 (__kayo_tag_KExpr y)
  | .QualPath a0 a1 => match y with | .QualPath b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 15 (__kayo_tag_KExpr y)
  | .QualCall a0 a1 a2 => match y with | .QualCall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExprList a2 b2) | o => o) | o => o) | _ => compare 16 (__kayo_tag_KExpr y)
  | .QualStruct a0 a1 a2 => match y with | .QualStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KFieldInitList a2 b2) | o => o) | o => o) | _ => compare 17 (__kayo_tag_KExpr y)
  | .MachineInit a0 a1 => match y with | .MachineInit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 18 (__kayo_tag_KExpr y)
  | .MachineRun a0 a1 => match y with | .MachineRun b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 19 (__kayo_tag_KExpr y)
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 20 (__kayo_tag_KExpr y)
  | .Index a0 a1 => match y with | .Index b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 21 (__kayo_tag_KExpr y)
  | .MethodCall a0 a1 a2 => match y with | .MethodCall b0 b1 b2 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExprList a2 b2) | o => o) | o => o) | _ => compare 22 (__kayo_tag_KExpr y)
  | .Try a0 => match y with | .Try b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 23 (__kayo_tag_KExpr y)
  | .Handle a0 a1 => match y with | .Handle b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KHandleArmList a1 b1) | o => o) | _ => compare 24 (__kayo_tag_KExpr y)
  | .HandleEffect a0 a1 => match y with | .HandleEffect b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 25 (__kayo_tag_KExpr y)
  | .IsPat a0 a1 => match y with | .IsPat b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 26 (__kayo_tag_KExpr y)
  | .Neg a0 => match y with | .Neg b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 27 (__kayo_tag_KExpr y)
  | .Not a0 => match y with | .Not b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 28 (__kayo_tag_KExpr y)
  | .Mul a0 a1 => match y with | .Mul b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 29 (__kayo_tag_KExpr y)
  | .Div a0 a1 => match y with | .Div b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 30 (__kayo_tag_KExpr y)
  | .Rem a0 a1 => match y with | .Rem b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 31 (__kayo_tag_KExpr y)
  | .Add a0 a1 => match y with | .Add b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 32 (__kayo_tag_KExpr y)
  | .Sub a0 a1 => match y with | .Sub b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 33 (__kayo_tag_KExpr y)
  | .Concat a0 a1 => match y with | .Concat b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 34 (__kayo_tag_KExpr y)
  | .Shl a0 a1 => match y with | .Shl b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 35 (__kayo_tag_KExpr y)
  | .Shr a0 a1 => match y with | .Shr b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 36 (__kayo_tag_KExpr y)
  | .BitAnd a0 a1 => match y with | .BitAnd b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 37 (__kayo_tag_KExpr y)
  | .BitXor a0 a1 => match y with | .BitXor b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 38 (__kayo_tag_KExpr y)
  | .BitOr a0 a1 => match y with | .BitOr b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 39 (__kayo_tag_KExpr y)
  | .Eq a0 a1 => match y with | .Eq b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 40 (__kayo_tag_KExpr y)
  | .Ne a0 a1 => match y with | .Ne b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 41 (__kayo_tag_KExpr y)
  | .Lt a0 a1 => match y with | .Lt b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 42 (__kayo_tag_KExpr y)
  | .Le a0 a1 => match y with | .Le b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 43 (__kayo_tag_KExpr y)
  | .Gt a0 a1 => match y with | .Gt b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 44 (__kayo_tag_KExpr y)
  | .Ge a0 a1 => match y with | .Ge b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 45 (__kayo_tag_KExpr y)
  | .And a0 a1 => match y with | .And b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 46 (__kayo_tag_KExpr y)
  | .Or a0 a1 => match y with | .Or b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 47 (__kayo_tag_KExpr y)
  | .Implies a0 a1 => match y with | .Implies b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 48 (__kayo_tag_KExpr y)
  | .Pipe a0 a1 => match y with | .Pipe b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 49 (__kayo_tag_KExpr y)
  | .If a0 a1 a2 => match y with | .If b0 b1 b2 => (match (__kayo_cmp_KCondExpr a0 b0) with | .eq => (match (__kayo_cmp_KBlock a1 b1) with | .eq => (__kayo_cmp_KBlock_nested0 a2 b2) | o => o) | o => o) | _ => compare 50 (__kayo_tag_KExpr y)
  | .Match a0 a1 => match y with | .Match b0 b1 => (match (__kayo_cmp_KCondExpr a0 b0) with | .eq => (__kayo_cmp_KMatchArmList a1 b1) | o => o) | _ => compare 51 (__kayo_tag_KExpr y)
  | .Lambda a0 a1 => match y with | .Lambda b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 52 (__kayo_tag_KExpr y)
  | .Forall a0 a1 a2 => match y with | .Forall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o) | _ => compare 53 (__kayo_tag_KExpr y)
  | .Exists a0 a1 a2 => match y with | .Exists b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o) | _ => compare 54 (__kayo_tag_KExpr y)
  | .Let a0 a1 a2 a3 => match y with | .Let b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_KExpr a2 b2) with | .eq => (__kayo_cmp_KExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 55 (__kayo_tag_KExpr y)
termination_by structural x
def __kayo_cmp_KExprList (x y : KExprList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KExprList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KExprList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExprList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KExprList y)
termination_by structural x
def __kayo_cmp_KFieldInit (x y : KFieldInit) : Ordering :=
  match x with
  | .Shorthand a0 => match y with | .Shorthand b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFieldInit y)
  | .Init a0 a1 => match y with | .Init b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFieldInit y)
  | .Spread a0 => match y with | .Spread b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 2 (__kayo_tag_KFieldInit y)
termination_by structural x
def __kayo_cmp_KFieldInitList (x y : KFieldInitList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KFieldInitList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KFieldInit a0 b0) | _ => compare 1 (__kayo_tag_KFieldInitList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KFieldInit a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KFieldInitList y)
termination_by structural x
def __kayo_cmp_KHandleArm (x y : KHandleArm) : Ordering :=
  match x with
  | .Arm a0 a1 => match y with | .Arm b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_KHandleArmList (x y : KHandleArmList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KHandleArmList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KHandleArm a0 b0) | _ => compare 1 (__kayo_tag_KHandleArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KHandleArm a0 b0) with | .eq => (__kayo_cmp_KHandleArmList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KHandleArmList y)
termination_by structural x
def __kayo_cmp_KListElem (x y : KListElem) : Ordering :=
  match x with
  | .Expr a0 => match y with | .Expr b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 0 (__kayo_tag_KListElem y)
  | .Spread a0 => match y with | .Spread b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KListElem y)
termination_by structural x
def __kayo_cmp_KListElemList (x y : KListElemList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KListElemList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KListElem a0 b0) | _ => compare 1 (__kayo_tag_KListElemList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KListElem a0 b0) with | .eq => (__kayo_cmp_KListElemList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KListElemList y)
termination_by structural x
def __kayo_cmp_KMatchArm (x y : KMatchArm) : Ordering :=
  match x with
  | .Arm a0 a1 a2 => match y with | .Arm b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KBlock_nested1 a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o)
termination_by structural x
def __kayo_cmp_KMatchArmList (x y : KMatchArmList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KMatchArmList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KMatchArm a0 b0) | _ => compare 1 (__kayo_tag_KMatchArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KMatchArm a0 b0) with | .eq => (__kayo_cmp_KMatchArmList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KMatchArmList y)
termination_by structural x
def __kayo_cmp_KStmt (x y : KStmt) : Ordering :=
  match x with
  | .Let a0 a1 a2 => match y with | .Let b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KStmt y)
  | .Requires a0 => match y with | .Requires b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KStmt y)
  | .Emit a0 => match y with | .Emit b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 2 (__kayo_tag_KStmt y)
  | .Discard a0 => match y with | .Discard b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 3 (__kayo_tag_KStmt y)
  | .Expr a0 => match y with | .Expr b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 4 (__kayo_tag_KStmt y)
termination_by structural x
def __kayo_cmp_KBlock_nested0 (x y : (Option KExpr)) : Ordering :=
  match x, y with
  | some a, some b => (__kayo_cmp_KExpr a b)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq
termination_by structural x
def __kayo_cmp_KBlock_nested1 (x y : (Option KBlock)) : Ordering :=
  match x, y with
  | some a, some b => (__kayo_cmp_KBlock a b)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq
termination_by structural x
end
instance : KayoCmp KBlock := ⟨__kayo_cmp_KBlock⟩
instance : BEq KBlock := ⟨fun x y => __kayo_cmp_KBlock x y == .eq⟩
instance : KayoKeyOrd KBlock := ⟨fun x y => __kayo_cmp_KBlock x y == .lt⟩
instance : KayoCmp KCondExpr := ⟨__kayo_cmp_KCondExpr⟩
instance : BEq KCondExpr := ⟨fun x y => __kayo_cmp_KCondExpr x y == .eq⟩
instance : KayoKeyOrd KCondExpr := ⟨fun x y => __kayo_cmp_KCondExpr x y == .lt⟩
instance : KayoCmp KExpr := ⟨__kayo_cmp_KExpr⟩
instance : BEq KExpr := ⟨fun x y => __kayo_cmp_KExpr x y == .eq⟩
instance : KayoKeyOrd KExpr := ⟨fun x y => __kayo_cmp_KExpr x y == .lt⟩
instance : KayoCmp KExprList := ⟨__kayo_cmp_KExprList⟩
instance : BEq KExprList := ⟨fun x y => __kayo_cmp_KExprList x y == .eq⟩
instance : KayoKeyOrd KExprList := ⟨fun x y => __kayo_cmp_KExprList x y == .lt⟩
instance : KayoCmp KFieldInit := ⟨__kayo_cmp_KFieldInit⟩
instance : BEq KFieldInit := ⟨fun x y => __kayo_cmp_KFieldInit x y == .eq⟩
instance : KayoKeyOrd KFieldInit := ⟨fun x y => __kayo_cmp_KFieldInit x y == .lt⟩
instance : KayoCmp KFieldInitList := ⟨__kayo_cmp_KFieldInitList⟩
instance : BEq KFieldInitList := ⟨fun x y => __kayo_cmp_KFieldInitList x y == .eq⟩
instance : KayoKeyOrd KFieldInitList := ⟨fun x y => __kayo_cmp_KFieldInitList x y == .lt⟩
instance : KayoCmp KHandleArm := ⟨__kayo_cmp_KHandleArm⟩
instance : BEq KHandleArm := ⟨fun x y => __kayo_cmp_KHandleArm x y == .eq⟩
instance : KayoKeyOrd KHandleArm := ⟨fun x y => __kayo_cmp_KHandleArm x y == .lt⟩
instance : KayoCmp KHandleArmList := ⟨__kayo_cmp_KHandleArmList⟩
instance : BEq KHandleArmList := ⟨fun x y => __kayo_cmp_KHandleArmList x y == .eq⟩
instance : KayoKeyOrd KHandleArmList := ⟨fun x y => __kayo_cmp_KHandleArmList x y == .lt⟩
instance : KayoCmp KListElem := ⟨__kayo_cmp_KListElem⟩
instance : BEq KListElem := ⟨fun x y => __kayo_cmp_KListElem x y == .eq⟩
instance : KayoKeyOrd KListElem := ⟨fun x y => __kayo_cmp_KListElem x y == .lt⟩
instance : KayoCmp KListElemList := ⟨__kayo_cmp_KListElemList⟩
instance : BEq KListElemList := ⟨fun x y => __kayo_cmp_KListElemList x y == .eq⟩
instance : KayoKeyOrd KListElemList := ⟨fun x y => __kayo_cmp_KListElemList x y == .lt⟩
instance : KayoCmp KMatchArm := ⟨__kayo_cmp_KMatchArm⟩
instance : BEq KMatchArm := ⟨fun x y => __kayo_cmp_KMatchArm x y == .eq⟩
instance : KayoKeyOrd KMatchArm := ⟨fun x y => __kayo_cmp_KMatchArm x y == .lt⟩
instance : KayoCmp KMatchArmList := ⟨__kayo_cmp_KMatchArmList⟩
instance : BEq KMatchArmList := ⟨fun x y => __kayo_cmp_KMatchArmList x y == .eq⟩
instance : KayoKeyOrd KMatchArmList := ⟨fun x y => __kayo_cmp_KMatchArmList x y == .lt⟩
instance : KayoCmp KStmt := ⟨__kayo_cmp_KStmt⟩
instance : BEq KStmt := ⟨fun x y => __kayo_cmp_KStmt x y == .eq⟩
instance : KayoKeyOrd KStmt := ⟨fun x y => __kayo_cmp_KStmt x y == .lt⟩
def __kayo_canon_KParam (x : KParam) : String :=
  match x with
  | .Param a0 a1 => "ctor(KParam::Param(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KParam := ⟨__kayo_canon_KParam⟩
instance : Repr KParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KParam (x y : KParam) : Ordering :=
  match x with
  | .Param a0 a1 => match y with | .Param b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KParam := ⟨__kayo_cmp_KParam⟩
instance : BEq KParam := ⟨fun x y => __kayo_cmp_KParam x y == .eq⟩
instance : KayoKeyOrd KParam := ⟨fun x y => __kayo_cmp_KParam x y == .lt⟩
mutual
def __kayo_canon_KParamList (x : KParamList) : String :=
  match x with
  | .Nil => "ctor(KParamList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KParamList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KParamList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KParamList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KParamList := ⟨__kayo_canon_KParamList⟩
instance : Repr KParamList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KParamList : KParamList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KParamList (x y : KParamList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KParamList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KParamList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KParamList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KParamList y)
termination_by structural x
end
instance : KayoCmp KParamList := ⟨__kayo_cmp_KParamList⟩
instance : BEq KParamList := ⟨fun x y => __kayo_cmp_KParamList x y == .eq⟩
instance : KayoKeyOrd KParamList := ⟨fun x y => __kayo_cmp_KParamList x y == .lt⟩
def __kayo_canon_KTapeDiff (x : KTapeDiff) : String :=
  match x with
  | .Read a0 a1 => "ctor(KTapeDiff::Read(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Write a0 a1 a2 => "ctor(KTapeDiff::Write(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTapeDiff := ⟨__kayo_canon_KTapeDiff⟩
instance : Repr KTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTapeDiff : KTapeDiff → Nat
  | .Read _ _ => 0
  | .Write _ _ _ => 1
def __kayo_cmp_KTapeDiff (x y : KTapeDiff) : Ordering :=
  match x with
  | .Read a0 a1 => match y with | .Read b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTapeDiff y)
  | .Write a0 a1 a2 => match y with | .Write b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KTapeDiff y)
instance : KayoCmp KTapeDiff := ⟨__kayo_cmp_KTapeDiff⟩
instance : BEq KTapeDiff := ⟨fun x y => __kayo_cmp_KTapeDiff x y == .eq⟩
instance : KayoKeyOrd KTapeDiff := ⟨fun x y => __kayo_cmp_KTapeDiff x y == .lt⟩
mutual
def __kayo_canon_KTapeDiffList (x : KTapeDiffList) : String :=
  match x with
  | .Nil => "ctor(KTapeDiffList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeDiffList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeDiffList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeDiffList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeDiffList := ⟨__kayo_canon_KTapeDiffList⟩
instance : Repr KTapeDiffList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTapeDiffList : KTapeDiffList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTapeDiffList (x y : KTapeDiffList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTapeDiffList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeDiffList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTapeDiffList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTapeDiffList y)
termination_by structural x
end
instance : KayoCmp KTapeDiffList := ⟨__kayo_cmp_KTapeDiffList⟩
instance : BEq KTapeDiffList := ⟨fun x y => __kayo_cmp_KTapeDiffList x y == .eq⟩
instance : KayoKeyOrd KTapeDiffList := ⟨fun x y => __kayo_cmp_KTapeDiffList x y == .lt⟩
def __kayo_canon_KRuleSecondBrace (x : KRuleSecondBrace) : String :=
  match x with
  | .None => "ctor(KRuleSecondBrace::None" ++ String.intercalate ", " [] ++ ")"
  | .Diffs a0 => "ctor(KRuleSecondBrace::Diffs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KRuleSecondBrace := ⟨__kayo_canon_KRuleSecondBrace⟩
instance : Repr KRuleSecondBrace where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KRuleSecondBrace : KRuleSecondBrace → Nat
  | .None => 0
  | .Diffs _ => 1
def __kayo_cmp_KRuleSecondBrace (x y : KRuleSecondBrace) : Ordering :=
  match x with
  | .None => match y with | .None => Ordering.eq | _ => compare 0 (__kayo_tag_KRuleSecondBrace y)
  | .Diffs a0 => match y with | .Diffs b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KRuleSecondBrace y)
instance : KayoCmp KRuleSecondBrace := ⟨__kayo_cmp_KRuleSecondBrace⟩
instance : BEq KRuleSecondBrace := ⟨fun x y => __kayo_cmp_KRuleSecondBrace x y == .eq⟩
instance : KayoKeyOrd KRuleSecondBrace := ⟨fun x y => __kayo_cmp_KRuleSecondBrace x y == .lt⟩
mutual
def __kayo_canon_KStateExpr (x : KStateExpr) : String :=
  match x with
  | .Unit a0 => "ctor(KStateExpr::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStateExpr::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStateExpr::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .If a0 a1 a2 => "ctor(KStateExpr::If(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1), (__kayo_canon_KStateExpr a2)] ++ "))"
  | .Match a0 a1 => "ctor(KStateExpr::Match(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateMatchArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStateMatchArm (x : KStateMatchArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KStateMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStateMatchArmList (x : KStateMatchArmList) : String :=
  match x with
  | .Single a0 => "ctor(KStateMatchArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KStateMatchArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KStateMatchArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KStateMatchArm a0), (__kayo_canon_KStateMatchArmList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KStateExpr := ⟨__kayo_canon_KStateExpr⟩
instance : Repr KStateExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStateMatchArm := ⟨__kayo_canon_KStateMatchArm⟩
instance : Repr KStateMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStateMatchArmList := ⟨__kayo_canon_KStateMatchArmList⟩
instance : Repr KStateMatchArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KStateExpr : KStateExpr → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
  | .If _ _ _ => 3
  | .Match _ _ => 4
def __kayo_tag_KStateMatchArmList : KStateMatchArmList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_cmp_KStateExpr (x y : KStateExpr) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KStateExpr y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStateExpr y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KStateExpr y)
  | .If a0 a1 a2 => match y with | .If b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KStateExpr a1 b1) with | .eq => (__kayo_cmp_KStateExpr a2 b2) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KStateExpr y)
  | .Match a0 a1 => match y with | .Match b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KStateMatchArmList a1 b1) | o => o) | _ => compare 4 (__kayo_tag_KStateExpr y)
termination_by structural x
def __kayo_cmp_KStateMatchArm (x y : KStateMatchArm) : Ordering :=
  match x with
  | .Arm a0 a1 => match y with | .Arm b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KStateExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_KStateMatchArmList (x y : KStateMatchArmList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KStateMatchArm a0 b0) | _ => compare 0 (__kayo_tag_KStateMatchArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KStateMatchArm a0 b0) with | .eq => (__kayo_cmp_KStateMatchArmList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStateMatchArmList y)
termination_by structural x
end
instance : KayoCmp KStateExpr := ⟨__kayo_cmp_KStateExpr⟩
instance : BEq KStateExpr := ⟨fun x y => __kayo_cmp_KStateExpr x y == .eq⟩
instance : KayoKeyOrd KStateExpr := ⟨fun x y => __kayo_cmp_KStateExpr x y == .lt⟩
instance : KayoCmp KStateMatchArm := ⟨__kayo_cmp_KStateMatchArm⟩
instance : BEq KStateMatchArm := ⟨fun x y => __kayo_cmp_KStateMatchArm x y == .eq⟩
instance : KayoKeyOrd KStateMatchArm := ⟨fun x y => __kayo_cmp_KStateMatchArm x y == .lt⟩
instance : KayoCmp KStateMatchArmList := ⟨__kayo_cmp_KStateMatchArmList⟩
instance : BEq KStateMatchArmList := ⟨fun x y => __kayo_cmp_KStateMatchArmList x y == .eq⟩
instance : KayoKeyOrd KStateMatchArmList := ⟨fun x y => __kayo_cmp_KStateMatchArmList x y == .lt⟩
def __kayo_canon_KTapeOrInit (x : KTapeOrInit) : String :=
  match x with
  | .ReadOrInit a0 a1 => "ctor(KTapeOrInit::ReadOrInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .ReadWild a0 => "ctor(KTapeOrInit::ReadWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .WriteExpr a0 a1 a2 => "ctor(KTapeOrInit::WriteExpr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .WriteWild a0 a1 => "ctor(KTapeOrInit::WriteWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KTapeOrInit := ⟨__kayo_canon_KTapeOrInit⟩
instance : Repr KTapeOrInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTapeOrInit : KTapeOrInit → Nat
  | .ReadOrInit _ _ => 0
  | .ReadWild _ => 1
  | .WriteExpr _ _ _ => 2
  | .WriteWild _ _ => 3
def __kayo_cmp_KTapeOrInit (x y : KTapeOrInit) : Ordering :=
  match x with
  | .ReadOrInit a0 a1 => match y with | .ReadOrInit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTapeOrInit y)
  | .ReadWild a0 => match y with | .ReadWild b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeOrInit y)
  | .WriteExpr a0 a1 a2 => match y with | .WriteExpr b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KTapeOrInit y)
  | .WriteWild a0 a1 => match y with | .WriteWild b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KTapeOrInit y)
instance : KayoCmp KTapeOrInit := ⟨__kayo_cmp_KTapeOrInit⟩
instance : BEq KTapeOrInit := ⟨fun x y => __kayo_cmp_KTapeOrInit x y == .eq⟩
instance : KayoKeyOrd KTapeOrInit := ⟨fun x y => __kayo_cmp_KTapeOrInit x y == .lt⟩
mutual
def __kayo_canon_KTapeOrInitList (x : KTapeOrInitList) : String :=
  match x with
  | .Nil => "ctor(KTapeOrInitList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeOrInitList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeOrInitList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeOrInitList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeOrInitList := ⟨__kayo_canon_KTapeOrInitList⟩
instance : Repr KTapeOrInitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTapeOrInitList : KTapeOrInitList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTapeOrInitList (x y : KTapeOrInitList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTapeOrInitList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeOrInitList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTapeOrInitList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTapeOrInitList y)
termination_by structural x
end
instance : KayoCmp KTapeOrInitList := ⟨__kayo_cmp_KTapeOrInitList⟩
instance : BEq KTapeOrInitList := ⟨fun x y => __kayo_cmp_KTapeOrInitList x y == .eq⟩
instance : KayoKeyOrd KTapeOrInitList := ⟨fun x y => __kayo_cmp_KTapeOrInitList x y == .lt⟩
def __kayo_canon_KRuleBody (x : KRuleBody) : String :=
  match x with
  | .Plain a0 => "ctor(KRuleBody::Plain(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TransTuple a0 a1 a2 a3 => "ctor(KRuleBody::TransTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransIf a0 a1 a2 a3 a4 => "ctor(KRuleBody::TransIf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .TransMatch a0 a1 a2 a3 => "ctor(KRuleBody::TransMatch(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransBrace a0 a1 a2 a3 => "ctor(KRuleBody::TransBrace(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KRuleBody := ⟨__kayo_canon_KRuleBody⟩
instance : Repr KRuleBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KRuleBody : KRuleBody → Nat
  | .Plain _ => 0
  | .TransTuple _ _ _ _ => 1
  | .TransIf _ _ _ _ _ => 2
  | .TransMatch _ _ _ _ => 3
  | .TransBrace _ _ _ _ => 4
def __kayo_cmp_KRuleBody (x y : KRuleBody) : Ordering :=
  match x with
  | .Plain a0 => match y with | .Plain b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KRuleBody y)
  | .TransTuple a0 a1 a2 a3 => match y with | .TransTuple b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KRuleBody y)
  | .TransIf a0 a1 a2 a3 a4 => match y with | .TransIf b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KRuleBody y)
  | .TransMatch a0 a1 a2 a3 => match y with | .TransMatch b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KRuleBody y)
  | .TransBrace a0 a1 a2 a3 => match y with | .TransBrace b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KRuleBody y)
instance : KayoCmp KRuleBody := ⟨__kayo_cmp_KRuleBody⟩
instance : BEq KRuleBody := ⟨fun x y => __kayo_cmp_KRuleBody x y == .eq⟩
instance : KayoKeyOrd KRuleBody := ⟨fun x y => __kayo_cmp_KRuleBody x y == .lt⟩
def __kayo_canon_KRuleDecl (x : KRuleDecl) : String :=
  match x with
  | .Rule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .OverrideRule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::OverrideRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KRuleDecl := ⟨__kayo_canon_KRuleDecl⟩
instance : Repr KRuleDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KRuleDecl : KRuleDecl → Nat
  | .Rule _ _ _ _ _ => 0
  | .OverrideRule _ _ _ _ _ => 1
def __kayo_cmp_KRuleDecl (x y : KRuleDecl) : Ordering :=
  match x with
  | .Rule a0 a1 a2 a3 a4 => match y with | .Rule b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KRuleDecl y)
  | .OverrideRule a0 a1 a2 a3 a4 => match y with | .OverrideRule b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KRuleDecl y)
instance : KayoCmp KRuleDecl := ⟨__kayo_cmp_KRuleDecl⟩
instance : BEq KRuleDecl := ⟨fun x y => __kayo_cmp_KRuleDecl x y == .eq⟩
instance : KayoKeyOrd KRuleDecl := ⟨fun x y => __kayo_cmp_KRuleDecl x y == .lt⟩
def __kayo_canon_KFieldDecl (x : KFieldDecl) : String :=
  match x with
  | .Field a0 a1 => "ctor(KFieldDecl::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KFieldDecl := ⟨__kayo_canon_KFieldDecl⟩
instance : Repr KFieldDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KFieldDecl (x y : KFieldDecl) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KFieldDecl := ⟨__kayo_cmp_KFieldDecl⟩
instance : BEq KFieldDecl := ⟨fun x y => __kayo_cmp_KFieldDecl x y == .eq⟩
instance : KayoKeyOrd KFieldDecl := ⟨fun x y => __kayo_cmp_KFieldDecl x y == .lt⟩
def __kayo_canon_KTapeDecl (x : KTapeDecl) : String :=
  match x with
  | .Rw a0 a1 => "ctor(KTapeDecl::Rw(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Ro a0 a1 => "ctor(KTapeDecl::Ro(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Spread a0 => "ctor(KTapeDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KTapeDecl := ⟨__kayo_canon_KTapeDecl⟩
instance : Repr KTapeDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTapeDecl : KTapeDecl → Nat
  | .Rw _ _ => 0
  | .Ro _ _ => 1
  | .Spread _ => 2
def __kayo_cmp_KTapeDecl (x y : KTapeDecl) : Ordering :=
  match x with
  | .Rw a0 a1 => match y with | .Rw b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTapeDecl y)
  | .Ro a0 a1 => match y with | .Ro b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KTapeDecl y)
  | .Spread a0 => match y with | .Spread b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KTapeDecl y)
instance : KayoCmp KTapeDecl := ⟨__kayo_cmp_KTapeDecl⟩
instance : BEq KTapeDecl := ⟨fun x y => __kayo_cmp_KTapeDecl x y == .eq⟩
instance : KayoKeyOrd KTapeDecl := ⟨fun x y => __kayo_cmp_KTapeDecl x y == .lt⟩
mutual
def __kayo_canon_KTapeDeclList (x : KTapeDeclList) : String :=
  match x with
  | .Nil => "ctor(KTapeDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeDeclList := ⟨__kayo_canon_KTapeDeclList⟩
instance : Repr KTapeDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTapeDeclList : KTapeDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTapeDeclList (x y : KTapeDeclList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTapeDeclList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeDeclList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTapeDeclList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTapeDeclList y)
termination_by structural x
end
instance : KayoCmp KTapeDeclList := ⟨__kayo_cmp_KTapeDeclList⟩
instance : BEq KTapeDeclList := ⟨fun x y => __kayo_cmp_KTapeDeclList x y == .eq⟩
instance : KayoKeyOrd KTapeDeclList := ⟨fun x y => __kayo_cmp_KTapeDeclList x y == .lt⟩
mutual
def __kayo_canon_KFieldDeclList (x : KFieldDeclList) : String :=
  match x with
  | .Nil => "ctor(KFieldDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFieldDeclList := ⟨__kayo_canon_KFieldDeclList⟩
instance : Repr KFieldDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KFieldDeclList : KFieldDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KFieldDeclList (x y : KFieldDeclList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KFieldDeclList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KFieldDeclList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldDeclList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KFieldDeclList y)
termination_by structural x
end
instance : KayoCmp KFieldDeclList := ⟨__kayo_cmp_KFieldDeclList⟩
instance : BEq KFieldDeclList := ⟨fun x y => __kayo_cmp_KFieldDeclList x y == .eq⟩
instance : KayoKeyOrd KFieldDeclList := ⟨fun x y => __kayo_cmp_KFieldDeclList x y == .lt⟩
def __kayo_canon_KVariantDecl (x : KVariantDecl) : String :=
  match x with
  | .Unit a0 => "ctor(KVariantDecl::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KVariantDecl::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KVariantDecl::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TermUnit a0 => "ctor(KVariantDecl::TermUnit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TermTuple a0 a1 => "ctor(KVariantDecl::TermTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TermStruct a0 a1 => "ctor(KVariantDecl::TermStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KVariantDecl := ⟨__kayo_canon_KVariantDecl⟩
instance : Repr KVariantDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KVariantDecl : KVariantDecl → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
  | .TermUnit _ => 3
  | .TermTuple _ _ => 4
  | .TermStruct _ _ => 5
def __kayo_cmp_KVariantDecl (x y : KVariantDecl) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KVariantDecl y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KVariantDecl y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KVariantDecl y)
  | .TermUnit a0 => match y with | .TermUnit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KVariantDecl y)
  | .TermTuple a0 a1 => match y with | .TermTuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_KVariantDecl y)
  | .TermStruct a0 a1 => match y with | .TermStruct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 5 (__kayo_tag_KVariantDecl y)
instance : KayoCmp KVariantDecl := ⟨__kayo_cmp_KVariantDecl⟩
instance : BEq KVariantDecl := ⟨fun x y => __kayo_cmp_KVariantDecl x y == .eq⟩
instance : KayoKeyOrd KVariantDecl := ⟨fun x y => __kayo_cmp_KVariantDecl x y == .lt⟩
mutual
def __kayo_canon_KVariantList (x : KVariantList) : String :=
  match x with
  | .Nil => "ctor(KVariantList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KVariantList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KVariantList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KVariantList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KVariantList := ⟨__kayo_canon_KVariantList⟩
instance : Repr KVariantList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KVariantList : KVariantList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KVariantList (x y : KVariantList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KVariantList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KVariantList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KVariantList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KVariantList y)
termination_by structural x
end
instance : KayoCmp KVariantList := ⟨__kayo_cmp_KVariantList⟩
instance : BEq KVariantList := ⟨fun x y => __kayo_cmp_KVariantList x y == .eq⟩
instance : KayoKeyOrd KVariantList := ⟨fun x y => __kayo_cmp_KVariantList x y == .lt⟩
def __kayo_canon_KMachineItem (x : KMachineItem) : String :=
  match x with
  | .Tapes a0 => "ctor(KMachineItem::Tapes(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .States a0 => "ctor(KMachineItem::States(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Rule a0 => "ctor(KMachineItem::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RemoveRule a0 => "ctor(KMachineItem::RemoveRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KMachineItem := ⟨__kayo_canon_KMachineItem⟩
instance : Repr KMachineItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KMachineItem : KMachineItem → Nat
  | .Tapes _ => 0
  | .States _ => 1
  | .Rule _ => 2
  | .RemoveRule _ => 3
def __kayo_cmp_KMachineItem (x y : KMachineItem) : Ordering :=
  match x with
  | .Tapes a0 => match y with | .Tapes b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KMachineItem y)
  | .States a0 => match y with | .States b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KMachineItem y)
  | .Rule a0 => match y with | .Rule b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KMachineItem y)
  | .RemoveRule a0 => match y with | .RemoveRule b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KMachineItem y)
instance : KayoCmp KMachineItem := ⟨__kayo_cmp_KMachineItem⟩
instance : BEq KMachineItem := ⟨fun x y => __kayo_cmp_KMachineItem x y == .eq⟩
instance : KayoKeyOrd KMachineItem := ⟨fun x y => __kayo_cmp_KMachineItem x y == .lt⟩
def __kayo_canon_KLawBody (x : KLawBody) : String :=
  match x with
  | .Expr a0 => "ctor(KLawBody::Expr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .ForallSlice a0 a1 a2 a3 => "ctor(KLawBody::ForallSlice(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .ForallVals a0 a1 => "ctor(KLawBody::ForallVals(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KLawBody := ⟨__kayo_canon_KLawBody⟩
instance : Repr KLawBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KLawBody : KLawBody → Nat
  | .Expr _ => 0
  | .ForallSlice _ _ _ _ => 1
  | .ForallVals _ _ => 2
def __kayo_cmp_KLawBody (x y : KLawBody) : Ordering :=
  match x with
  | .Expr a0 => match y with | .Expr b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KLawBody y)
  | .ForallSlice a0 a1 a2 a3 => match y with | .ForallSlice b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KLawBody y)
  | .ForallVals a0 a1 => match y with | .ForallVals b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KLawBody y)
instance : KayoCmp KLawBody := ⟨__kayo_cmp_KLawBody⟩
instance : BEq KLawBody := ⟨fun x y => __kayo_cmp_KLawBody x y == .eq⟩
instance : KayoKeyOrd KLawBody := ⟨fun x y => __kayo_cmp_KLawBody x y == .lt⟩
def __kayo_canon_KMappingArm (x : KMappingArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KMappingArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KMappingArm := ⟨__kayo_canon_KMappingArm⟩
instance : Repr KMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KMappingArm (x y : KMappingArm) : Ordering :=
  match x with
  | .Arm a0 a1 => match y with | .Arm b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KMappingArm := ⟨__kayo_cmp_KMappingArm⟩
instance : BEq KMappingArm := ⟨fun x y => __kayo_cmp_KMappingArm x y == .eq⟩
instance : KayoKeyOrd KMappingArm := ⟨fun x y => __kayo_cmp_KMappingArm x y == .lt⟩
def __kayo_canon_KAttr (x : KAttr) : String :=
  match x with
  | .Flag a0 => "ctor(KAttr::Flag(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Arg a0 a1 => "ctor(KAttr::Arg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Decreases a0 => "ctor(KAttr::Decreases(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KAttr := ⟨__kayo_canon_KAttr⟩
instance : Repr KAttr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KAttr : KAttr → Nat
  | .Flag _ => 0
  | .Arg _ _ => 1
  | .Decreases _ => 2
def __kayo_cmp_KAttr (x y : KAttr) : Ordering :=
  match x with
  | .Flag a0 => match y with | .Flag b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KAttr y)
  | .Arg a0 a1 => match y with | .Arg b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KAttr y)
  | .Decreases a0 => match y with | .Decreases b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KAttr y)
instance : KayoCmp KAttr := ⟨__kayo_cmp_KAttr⟩
instance : BEq KAttr := ⟨fun x y => __kayo_cmp_KAttr x y == .eq⟩
instance : KayoKeyOrd KAttr := ⟨fun x y => __kayo_cmp_KAttr x y == .lt⟩
mutual
def __kayo_canon_KIdList (x : KIdList) : String :=
  match x with
  | .Nil => "ctor(KIdList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KIdList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KIdList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KIdList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KIdList := ⟨__kayo_canon_KIdList⟩
instance : Repr KIdList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KIdList : KIdList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KIdList (x y : KIdList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KIdList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KIdList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KIdList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KIdList y)
termination_by structural x
end
instance : KayoCmp KIdList := ⟨__kayo_cmp_KIdList⟩
instance : BEq KIdList := ⟨fun x y => __kayo_cmp_KIdList x y == .eq⟩
instance : KayoKeyOrd KIdList := ⟨fun x y => __kayo_cmp_KIdList x y == .lt⟩
def __kayo_canon_KOptTypeParams (x : KOptTypeParams) : String :=
  match x with
  | .None => "ctor(KOptTypeParams::None" ++ String.intercalate ", " [] ++ ")"
  | .Some a0 => "ctor(KOptTypeParams::Some(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KOptTypeParams := ⟨__kayo_canon_KOptTypeParams⟩
instance : Repr KOptTypeParams where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KOptTypeParams : KOptTypeParams → Nat
  | .None => 0
  | .Some _ => 1
def __kayo_cmp_KOptTypeParams (x y : KOptTypeParams) : Ordering :=
  match x with
  | .None => match y with | .None => Ordering.eq | _ => compare 0 (__kayo_tag_KOptTypeParams y)
  | .Some a0 => match y with | .Some b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KOptTypeParams y)
instance : KayoCmp KOptTypeParams := ⟨__kayo_cmp_KOptTypeParams⟩
instance : BEq KOptTypeParams := ⟨fun x y => __kayo_cmp_KOptTypeParams x y == .eq⟩
instance : KayoKeyOrd KOptTypeParams := ⟨fun x y => __kayo_cmp_KOptTypeParams x y == .lt⟩
def __kayo_canon_KFnDecl (x : KFnDecl) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
  | .PartialFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::PartialFn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
instance : KayoCanon KFnDecl := ⟨__kayo_canon_KFnDecl⟩
instance : Repr KFnDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KFnDecl : KFnDecl → Nat
  | .Fn _ _ _ _ _ _ _ => 0
  | .PartialFn _ _ _ _ _ _ _ => 1
def __kayo_cmp_KFnDecl (x y : KFnDecl) : Ordering :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 => match y with | .Fn b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KFnDecl y)
  | .PartialFn a0 a1 a2 a3 a4 a5 a6 => match y with | .PartialFn b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KFnDecl y)
instance : KayoCmp KFnDecl := ⟨__kayo_cmp_KFnDecl⟩
instance : BEq KFnDecl := ⟨fun x y => __kayo_cmp_KFnDecl x y == .eq⟩
instance : KayoKeyOrd KFnDecl := ⟨fun x y => __kayo_cmp_KFnDecl x y == .lt⟩
def __kayo_canon_KFormatTarget (x : KFormatTarget) : String :=
  match x with
  | .NonTerm a0 => "ctor(KFormatTarget::NonTerm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Ctor a0 a1 => "ctor(KFormatTarget::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .CtorField a0 a1 a2 => "ctor(KFormatTarget::CtorField(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KFormatTarget := ⟨__kayo_canon_KFormatTarget⟩
instance : Repr KFormatTarget where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KFormatTarget : KFormatTarget → Nat
  | .NonTerm _ => 0
  | .Ctor _ _ => 1
  | .CtorField _ _ _ => 2
def __kayo_cmp_KFormatTarget (x y : KFormatTarget) : Ordering :=
  match x with
  | .NonTerm a0 => match y with | .NonTerm b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFormatTarget y)
  | .Ctor a0 a1 => match y with | .Ctor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatTarget y)
  | .CtorField a0 a1 a2 => match y with | .CtorField b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KFormatTarget y)
instance : KayoCmp KFormatTarget := ⟨__kayo_cmp_KFormatTarget⟩
instance : BEq KFormatTarget := ⟨fun x y => __kayo_cmp_KFormatTarget x y == .eq⟩
instance : KayoKeyOrd KFormatTarget := ⟨fun x y => __kayo_cmp_KFormatTarget x y == .lt⟩
mutual
def __kayo_canon_KFormatTargetList (x : KFormatTargetList) : String :=
  match x with
  | .Single a0 => "ctor(KFormatTargetList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFormatTargetList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFormatTargetList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFormatTargetList := ⟨__kayo_canon_KFormatTargetList⟩
instance : Repr KFormatTargetList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KFormatTargetList : KFormatTargetList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_cmp_KFormatTargetList (x y : KFormatTargetList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFormatTargetList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFormatTargetList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatTargetList y)
termination_by structural x
end
instance : KayoCmp KFormatTargetList := ⟨__kayo_cmp_KFormatTargetList⟩
instance : BEq KFormatTargetList := ⟨fun x y => __kayo_cmp_KFormatTargetList x y == .eq⟩
instance : KayoKeyOrd KFormatTargetList := ⟨fun x y => __kayo_cmp_KFormatTargetList x y == .lt⟩
mutual
def __kayo_canon_KStrLitList (x : KStrLitList) : String :=
  match x with
  | .Single a0 => "ctor(KStrLitList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KStrLitList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStrLitList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KStrLitList := ⟨__kayo_canon_KStrLitList⟩
instance : Repr KStrLitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KStrLitList : KStrLitList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_cmp_KStrLitList (x y : KStrLitList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KStrLitList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KStrLitList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStrLitList y)
termination_by structural x
end
instance : KayoCmp KStrLitList := ⟨__kayo_cmp_KStrLitList⟩
instance : BEq KStrLitList := ⟨fun x y => __kayo_cmp_KStrLitList x y == .eq⟩
instance : KayoKeyOrd KStrLitList := ⟨fun x y => __kayo_cmp_KStrLitList x y == .lt⟩
def __kayo_canon_KFormatArgs (x : KFormatArgs) : String :=
  match x with
  | .Lits a0 => "ctor(KFormatArgs::Lits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Inside a0 a1 => "ctor(KFormatArgs::Inside(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Targets a0 => "ctor(KFormatArgs::Targets(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .OptTargets a0 a1 => "ctor(KFormatArgs::OptTargets(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KFormatArgs := ⟨__kayo_canon_KFormatArgs⟩
instance : Repr KFormatArgs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KFormatArgs : KFormatArgs → Nat
  | .Lits _ => 0
  | .Inside _ _ => 1
  | .Targets _ => 2
  | .OptTargets _ _ => 3
def __kayo_cmp_KFormatArgs (x y : KFormatArgs) : Ordering :=
  match x with
  | .Lits a0 => match y with | .Lits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFormatArgs y)
  | .Inside a0 a1 => match y with | .Inside b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatArgs y)
  | .Targets a0 => match y with | .Targets b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KFormatArgs y)
  | .OptTargets a0 a1 => match y with | .OptTargets b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KFormatArgs y)
instance : KayoCmp KFormatArgs := ⟨__kayo_cmp_KFormatArgs⟩
instance : BEq KFormatArgs := ⟨fun x y => __kayo_cmp_KFormatArgs x y == .eq⟩
instance : KayoKeyOrd KFormatArgs := ⟨fun x y => __kayo_cmp_KFormatArgs x y == .lt⟩
mutual
def __kayo_canon_KFormatDir (x : KFormatDir) : String :=
  match x with
  | .Scoped a0 a1 => "ctor(KFormatDir::Scoped(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KFormatDir_nested0 a1) ++ "])" )] ++ "))"
  | .Rule a0 a1 => "ctor(KFormatDir::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFormatDir_nested0 (x : (List KFormatDir)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KFormatDir a) :: __kayo_canon_KFormatDir_nested0 xs
termination_by structural x
end
instance : KayoCanon KFormatDir := ⟨__kayo_canon_KFormatDir⟩
instance : Repr KFormatDir where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KFormatDir : KFormatDir → Nat
  | .Scoped _ _ => 0
  | .Rule _ _ => 1
mutual
def __kayo_cmp_KFormatDir (x y : KFormatDir) : Ordering :=
  match x with
  | .Scoped a0 a1 => match y with | .Scoped b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFormatDir_nested0 a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KFormatDir y)
  | .Rule a0 a1 => match y with | .Rule b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatDir y)
termination_by structural x
def __kayo_cmp_KFormatDir_nested0 (x y : (List KFormatDir)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KFormatDir a b) with | .eq => __kayo_cmp_KFormatDir_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp KFormatDir := ⟨__kayo_cmp_KFormatDir⟩
instance : BEq KFormatDir := ⟨fun x y => __kayo_cmp_KFormatDir x y == .eq⟩
instance : KayoKeyOrd KFormatDir := ⟨fun x y => __kayo_cmp_KFormatDir x y == .lt⟩
def __kayo_canon_KGrammarRhs (x : KGrammarRhs) : String :=
  match x with
  | .Ctor a0 a1 a2 => "ctor(KGrammarRhs::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .UnitCtor a0 a1 => "ctor(KGrammarRhs::UnitCtor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .BracketVar a0 => "ctor(KGrammarRhs::BracketVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KGrammarRhs := ⟨__kayo_canon_KGrammarRhs⟩
instance : Repr KGrammarRhs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KGrammarRhs : KGrammarRhs → Nat
  | .Ctor _ _ _ => 0
  | .UnitCtor _ _ => 1
  | .BracketVar _ => 2
def __kayo_cmp_KGrammarRhs (x y : KGrammarRhs) : Ordering :=
  match x with
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KGrammarRhs y)
  | .UnitCtor a0 a1 => match y with | .UnitCtor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KGrammarRhs y)
  | .BracketVar a0 => match y with | .BracketVar b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KGrammarRhs y)
instance : KayoCmp KGrammarRhs := ⟨__kayo_cmp_KGrammarRhs⟩
instance : BEq KGrammarRhs := ⟨fun x y => __kayo_cmp_KGrammarRhs x y == .eq⟩
instance : KayoKeyOrd KGrammarRhs := ⟨fun x y => __kayo_cmp_KGrammarRhs x y == .lt⟩
def __kayo_canon_KGrammarSym (x : KGrammarSym) : String :=
  match x with
  | .Lit a0 => "ctor(KGrammarSym::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TokCap a0 a1 => "ctor(KGrammarSym::TokCap(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TokVariant a0 a1 a2 => "ctor(KGrammarSym::TokVariant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .NonTerm a0 => "ctor(KGrammarSym::NonTerm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TypedOne a0 a1 => "ctor(KGrammarSym::TypedOne(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedOpt a0 a1 => "ctor(KGrammarSym::TypedOpt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedMany0 a0 a1 => "ctor(KGrammarSym::TypedMany0(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedMany1 a0 a1 => "ctor(KGrammarSym::TypedMany1(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedSep0 a0 a1 a2 => "ctor(KGrammarSym::TypedSep0(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep1 a0 a1 a2 => "ctor(KGrammarSym::TypedSep1(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedCall a0 a1 a2 => "ctor(KGrammarSym::TypedCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .ByteRead a0 a1 a2 a3 => "ctor(KGrammarSym::ByteRead(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KGrammarSym := ⟨__kayo_canon_KGrammarSym⟩
instance : Repr KGrammarSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KGrammarSym : KGrammarSym → Nat
  | .Lit _ => 0
  | .TokCap _ _ => 1
  | .TokVariant _ _ _ => 2
  | .NonTerm _ => 3
  | .TypedOne _ _ => 4
  | .TypedOpt _ _ => 5
  | .TypedMany0 _ _ => 6
  | .TypedMany1 _ _ => 7
  | .TypedSep0 _ _ _ => 8
  | .TypedSep1 _ _ _ => 9
  | .TypedCall _ _ _ => 10
  | .ByteRead _ _ _ _ => 11
def __kayo_cmp_KGrammarSym (x y : KGrammarSym) : Ordering :=
  match x with
  | .Lit a0 => match y with | .Lit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KGrammarSym y)
  | .TokCap a0 a1 => match y with | .TokCap b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KGrammarSym y)
  | .TokVariant a0 a1 a2 => match y with | .TokVariant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KGrammarSym y)
  | .NonTerm a0 => match y with | .NonTerm b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KGrammarSym y)
  | .TypedOne a0 a1 => match y with | .TypedOne b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_KGrammarSym y)
  | .TypedOpt a0 a1 => match y with | .TypedOpt b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 5 (__kayo_tag_KGrammarSym y)
  | .TypedMany0 a0 a1 => match y with | .TypedMany0 b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 6 (__kayo_tag_KGrammarSym y)
  | .TypedMany1 a0 a1 => match y with | .TypedMany1 b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 7 (__kayo_tag_KGrammarSym y)
  | .TypedSep0 a0 a1 a2 => match y with | .TypedSep0 b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 8 (__kayo_tag_KGrammarSym y)
  | .TypedSep1 a0 a1 a2 => match y with | .TypedSep1 b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 9 (__kayo_tag_KGrammarSym y)
  | .TypedCall a0 a1 a2 => match y with | .TypedCall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 10 (__kayo_tag_KGrammarSym y)
  | .ByteRead a0 a1 a2 a3 => match y with | .ByteRead b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 11 (__kayo_tag_KGrammarSym y)
instance : KayoCmp KGrammarSym := ⟨__kayo_cmp_KGrammarSym⟩
instance : BEq KGrammarSym := ⟨fun x y => __kayo_cmp_KGrammarSym x y == .eq⟩
instance : KayoKeyOrd KGrammarSym := ⟨fun x y => __kayo_cmp_KGrammarSym x y == .lt⟩
def __kayo_canon_KQualCtor (x : KQualCtor) : String :=
  match x with
  | .Ctor a0 a1 => "ctor(KQualCtor::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KQualCtor := ⟨__kayo_canon_KQualCtor⟩
instance : Repr KQualCtor where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KQualCtor (x y : KQualCtor) : Ordering :=
  match x with
  | .Ctor a0 a1 => match y with | .Ctor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KQualCtor := ⟨__kayo_cmp_KQualCtor⟩
instance : BEq KQualCtor := ⟨fun x y => __kayo_cmp_KQualCtor x y == .eq⟩
instance : KayoKeyOrd KQualCtor := ⟨fun x y => __kayo_cmp_KQualCtor x y == .lt⟩
mutual
def __kayo_canon_KQualCtorList (x : KQualCtorList) : String :=
  match x with
  | .Single a0 => "ctor(KQualCtorList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KQualCtorList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KQualCtorList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KQualCtorList := ⟨__kayo_canon_KQualCtorList⟩
instance : Repr KQualCtorList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KQualCtorList : KQualCtorList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_cmp_KQualCtorList (x y : KQualCtorList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KQualCtorList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KQualCtorList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KQualCtorList y)
termination_by structural x
end
instance : KayoCmp KQualCtorList := ⟨__kayo_cmp_KQualCtorList⟩
instance : BEq KQualCtorList := ⟨fun x y => __kayo_cmp_KQualCtorList x y == .eq⟩
instance : KayoKeyOrd KQualCtorList := ⟨fun x y => __kayo_cmp_KQualCtorList x y == .lt⟩
def __kayo_canon_KPrecLevel (x : KPrecLevel) : String :=
  match x with
  | .Left a0 => "ctor(KPrecLevel::Left(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Right a0 => "ctor(KPrecLevel::Right(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NonAssoc a0 => "ctor(KPrecLevel::NonAssoc(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Default a0 => "ctor(KPrecLevel::Default(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KPrecLevel := ⟨__kayo_canon_KPrecLevel⟩
instance : Repr KPrecLevel where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KPrecLevel : KPrecLevel → Nat
  | .Left _ => 0
  | .Right _ => 1
  | .NonAssoc _ => 2
  | .Default _ => 3
def __kayo_cmp_KPrecLevel (x y : KPrecLevel) : Ordering :=
  match x with
  | .Left a0 => match y with | .Left b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KPrecLevel y)
  | .Right a0 => match y with | .Right b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KPrecLevel y)
  | .NonAssoc a0 => match y with | .NonAssoc b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KPrecLevel y)
  | .Default a0 => match y with | .Default b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KPrecLevel y)
instance : KayoCmp KPrecLevel := ⟨__kayo_cmp_KPrecLevel⟩
instance : BEq KPrecLevel := ⟨fun x y => __kayo_cmp_KPrecLevel x y == .eq⟩
instance : KayoKeyOrd KPrecLevel := ⟨fun x y => __kayo_cmp_KPrecLevel x y == .lt⟩
mutual
def __kayo_canon_KGrammarIdentTail (x : KGrammarIdentTail) : String :=
  match x with
  | .NonTermBlock a0 a1 => "ctor(KGrammarIdentTail::NonTermBlock(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a1) ++ "])" )] ++ "))"
  | .NonTermBlockSelf a0 => "ctor(KGrammarIdentTail::NonTermBlockSelf(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a0) ++ "])" )] ++ "))"
  | .ParamNonTermBlock a0 a1 a2 => "ctor(KGrammarIdentTail::ParamNonTermBlock(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a2) ++ "])" )] ++ "))"
  | .TokCapRule a0 a1 a2 => "ctor(KGrammarIdentTail::TokCapRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TokVariantRule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TokVariantRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedOneRule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedOneRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedOptRule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedOptRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedMany0Rule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedMany0Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedMany1Rule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedMany1Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep0Rule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep0Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedSep1Rule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep1Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedCallRule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedCallRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .ByteReadRule a0 a1 a2 a3 a4 => "ctor(KGrammarIdentTail::ByteReadRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .NonTermRule a0 a1 => "ctor(KGrammarIdentTail::NonTermRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_KGrammarItemDecl (x : KGrammarItemDecl) : String :=
  match x with
  | .InlineToken a0 a1 a2 a3 => "ctor(KGrammarItemDecl::InlineToken(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Precedence a0 => "ctor(KGrammarItemDecl::Precedence(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Format a0 => "ctor(KGrammarItemDecl::Format(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RuleEmpty a0 => "ctor(KGrammarItemDecl::RuleEmpty(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RuleLead a0 a1 a2 => "ctor(KGrammarItemDecl::RuleLead(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .IdentRule a0 a1 => "ctor(KGrammarItemDecl::IdentRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KGrammarIdentTail a1)] ++ "))"
termination_by structural x
def __kayo_canon_KGrammarIdentTail_nested0 (x : (List KGrammarItemDecl)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KGrammarItemDecl a) :: __kayo_canon_KGrammarIdentTail_nested0 xs
termination_by structural x
end
instance : KayoCanon KGrammarIdentTail := ⟨__kayo_canon_KGrammarIdentTail⟩
instance : Repr KGrammarIdentTail where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KGrammarItemDecl := ⟨__kayo_canon_KGrammarItemDecl⟩
instance : Repr KGrammarItemDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KGrammarIdentTail : KGrammarIdentTail → Nat
  | .NonTermBlock _ _ => 0
  | .NonTermBlockSelf _ => 1
  | .ParamNonTermBlock _ _ _ => 2
  | .TokCapRule _ _ _ => 3
  | .TokVariantRule _ _ _ _ => 4
  | .TypedOneRule _ _ _ => 5
  | .TypedOptRule _ _ _ => 6
  | .TypedMany0Rule _ _ _ => 7
  | .TypedMany1Rule _ _ _ => 8
  | .TypedSep0Rule _ _ _ _ => 9
  | .TypedSep1Rule _ _ _ _ => 10
  | .TypedCallRule _ _ _ _ => 11
  | .ByteReadRule _ _ _ _ _ => 12
  | .NonTermRule _ _ => 13
def __kayo_tag_KGrammarItemDecl : KGrammarItemDecl → Nat
  | .InlineToken _ _ _ _ => 0
  | .Precedence _ => 1
  | .Format _ => 2
  | .RuleEmpty _ => 3
  | .RuleLead _ _ _ => 4
  | .IdentRule _ _ => 5
mutual
def __kayo_cmp_KGrammarIdentTail (x y : KGrammarIdentTail) : Ordering :=
  match x with
  | .NonTermBlock a0 a1 => match y with | .NonTermBlock b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KGrammarIdentTail_nested0 a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KGrammarIdentTail y)
  | .NonTermBlockSelf a0 => match y with | .NonTermBlockSelf b0 => (__kayo_cmp_KGrammarIdentTail_nested0 a0 b0) | _ => compare 1 (__kayo_tag_KGrammarIdentTail y)
  | .ParamNonTermBlock a0 a1 a2 => match y with | .ParamNonTermBlock b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KGrammarIdentTail_nested0 a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KGrammarIdentTail y)
  | .TokCapRule a0 a1 a2 => match y with | .TokCapRule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KGrammarIdentTail y)
  | .TokVariantRule a0 a1 a2 a3 => match y with | .TokVariantRule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KGrammarIdentTail y)
  | .TypedOneRule a0 a1 a2 => match y with | .TypedOneRule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 5 (__kayo_tag_KGrammarIdentTail y)
  | .TypedOptRule a0 a1 a2 => match y with | .TypedOptRule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 6 (__kayo_tag_KGrammarIdentTail y)
  | .TypedMany0Rule a0 a1 a2 => match y with | .TypedMany0Rule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 7 (__kayo_tag_KGrammarIdentTail y)
  | .TypedMany1Rule a0 a1 a2 => match y with | .TypedMany1Rule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 8 (__kayo_tag_KGrammarIdentTail y)
  | .TypedSep0Rule a0 a1 a2 a3 => match y with | .TypedSep0Rule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 9 (__kayo_tag_KGrammarIdentTail y)
  | .TypedSep1Rule a0 a1 a2 a3 => match y with | .TypedSep1Rule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 10 (__kayo_tag_KGrammarIdentTail y)
  | .TypedCallRule a0 a1 a2 a3 => match y with | .TypedCallRule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 11 (__kayo_tag_KGrammarIdentTail y)
  | .ByteReadRule a0 a1 a2 a3 a4 => match y with | .ByteReadRule b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 12 (__kayo_tag_KGrammarIdentTail y)
  | .NonTermRule a0 a1 => match y with | .NonTermRule b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 13 (__kayo_tag_KGrammarIdentTail y)
termination_by structural x
def __kayo_cmp_KGrammarItemDecl (x y : KGrammarItemDecl) : Ordering :=
  match x with
  | .InlineToken a0 a1 a2 a3 => match y with | .InlineToken b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KGrammarItemDecl y)
  | .Precedence a0 => match y with | .Precedence b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KGrammarItemDecl y)
  | .Format a0 => match y with | .Format b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KGrammarItemDecl y)
  | .RuleEmpty a0 => match y with | .RuleEmpty b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KGrammarItemDecl y)
  | .RuleLead a0 a1 a2 => match y with | .RuleLead b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KGrammarItemDecl y)
  | .IdentRule a0 a1 => match y with | .IdentRule b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KGrammarIdentTail a1 b1) | o => o) | _ => compare 5 (__kayo_tag_KGrammarItemDecl y)
termination_by structural x
def __kayo_cmp_KGrammarIdentTail_nested0 (x y : (List KGrammarItemDecl)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KGrammarItemDecl a b) with | .eq => __kayo_cmp_KGrammarIdentTail_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp KGrammarIdentTail := ⟨__kayo_cmp_KGrammarIdentTail⟩
instance : BEq KGrammarIdentTail := ⟨fun x y => __kayo_cmp_KGrammarIdentTail x y == .eq⟩
instance : KayoKeyOrd KGrammarIdentTail := ⟨fun x y => __kayo_cmp_KGrammarIdentTail x y == .lt⟩
instance : KayoCmp KGrammarItemDecl := ⟨__kayo_cmp_KGrammarItemDecl⟩
instance : BEq KGrammarItemDecl := ⟨fun x y => __kayo_cmp_KGrammarItemDecl x y == .eq⟩
instance : KayoKeyOrd KGrammarItemDecl := ⟨fun x y => __kayo_cmp_KGrammarItemDecl x y == .lt⟩
def __kayo_canon_KHookBind (x : KHookBind) : String :=
  match x with
  | .Bind a0 a1 a2 a3 => "ctor(KHookBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KHookBind := ⟨__kayo_canon_KHookBind⟩
instance : Repr KHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KHookBind (x y : KHookBind) : Ordering :=
  match x with
  | .Bind a0 a1 a2 a3 => match y with | .Bind b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp KHookBind := ⟨__kayo_cmp_KHookBind⟩
instance : BEq KHookBind := ⟨fun x y => __kayo_cmp_KHookBind x y == .eq⟩
instance : KayoKeyOrd KHookBind := ⟨fun x y => __kayo_cmp_KHookBind x y == .lt⟩
mutual
def __kayo_canon_KHookBindList (x : KHookBindList) : String :=
  match x with
  | .Nil => "ctor(KHookBindList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KHookBindList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KHookBindList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KHookBindList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KHookBindList := ⟨__kayo_canon_KHookBindList⟩
instance : Repr KHookBindList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KHookBindList : KHookBindList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KHookBindList (x y : KHookBindList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KHookBindList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KHookBindList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KHookBindList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KHookBindList y)
termination_by structural x
end
instance : KayoCmp KHookBindList := ⟨__kayo_cmp_KHookBindList⟩
instance : BEq KHookBindList := ⟨fun x y => __kayo_cmp_KHookBindList x y == .eq⟩
instance : KayoKeyOrd KHookBindList := ⟨fun x y => __kayo_cmp_KHookBindList x y == .lt⟩
def __kayo_canon_KLawDecl (x : KLawDecl) : String :=
  match x with
  | .Law a0 a1 => "ctor(KLawDecl::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KLawDecl := ⟨__kayo_canon_KLawDecl⟩
instance : Repr KLawDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KLawDecl (x y : KLawDecl) : Ordering :=
  match x with
  | .Law a0 a1 => match y with | .Law b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KLawDecl := ⟨__kayo_cmp_KLawDecl⟩
instance : BEq KLawDecl := ⟨fun x y => __kayo_cmp_KLawDecl x y == .eq⟩
instance : KayoKeyOrd KLawDecl := ⟨fun x y => __kayo_cmp_KLawDecl x y == .lt⟩
def __kayo_canon_KHookItem (x : KHookItem) : String :=
  match x with
  | .FnSig a0 a1 a2 => "ctor(KHookItem::FnSig(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Law a0 => "ctor(KHookItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KHookItem := ⟨__kayo_canon_KHookItem⟩
instance : Repr KHookItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KHookItem : KHookItem → Nat
  | .FnSig _ _ _ => 0
  | .Law _ => 1
def __kayo_cmp_KHookItem (x y : KHookItem) : Ordering :=
  match x with
  | .FnSig a0 a1 a2 => match y with | .FnSig b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KHookItem y)
  | .Law a0 => match y with | .Law b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KHookItem y)
instance : KayoCmp KHookItem := ⟨__kayo_cmp_KHookItem⟩
instance : BEq KHookItem := ⟨fun x y => __kayo_cmp_KHookItem x y == .eq⟩
instance : KayoKeyOrd KHookItem := ⟨fun x y => __kayo_cmp_KHookItem x y == .lt⟩
def __kayo_canon_KMachineDecl (x : KMachineDecl) : String :=
  match x with
  | .Machine a0 a1 a2 a3 a4 => "ctor(KMachineDecl::Machine(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KMachineDecl := ⟨__kayo_canon_KMachineDecl⟩
instance : Repr KMachineDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KMachineDecl (x y : KMachineDecl) : Ordering :=
  match x with
  | .Machine a0 a1 a2 a3 a4 => match y with | .Machine b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp KMachineDecl := ⟨__kayo_cmp_KMachineDecl⟩
instance : BEq KMachineDecl := ⟨fun x y => __kayo_cmp_KMachineDecl x y == .eq⟩
instance : KayoKeyOrd KMachineDecl := ⟨fun x y => __kayo_cmp_KMachineDecl x y == .lt⟩
mutual
def __kayo_canon_KMappingArmList (x : KMappingArmList) : String :=
  match x with
  | .Nil => "ctor(KMappingArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KMappingArmList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KMappingArmList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KMappingArmList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KMappingArmList := ⟨__kayo_canon_KMappingArmList⟩
instance : Repr KMappingArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KMappingArmList : KMappingArmList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KMappingArmList (x y : KMappingArmList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KMappingArmList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KMappingArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KMappingArmList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KMappingArmList y)
termination_by structural x
end
instance : KayoCmp KMappingArmList := ⟨__kayo_cmp_KMappingArmList⟩
instance : BEq KMappingArmList := ⟨fun x y => __kayo_cmp_KMappingArmList x y == .eq⟩
instance : KayoKeyOrd KMappingArmList := ⟨fun x y => __kayo_cmp_KMappingArmList x y == .lt⟩
def __kayo_canon_KTestDecl (x : KTestDecl) : String :=
  match x with
  | .Test a0 a1 a2 => "ctor(KTestDecl::Test(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTestDecl := ⟨__kayo_canon_KTestDecl⟩
instance : Repr KTestDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KTestDecl (x y : KTestDecl) : Ordering :=
  match x with
  | .Test a0 a1 a2 => match y with | .Test b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp KTestDecl := ⟨__kayo_cmp_KTestDecl⟩
instance : BEq KTestDecl := ⟨fun x y => __kayo_cmp_KTestDecl x y == .eq⟩
instance : KayoKeyOrd KTestDecl := ⟨fun x y => __kayo_cmp_KTestDecl x y == .lt⟩
def __kayo_canon_KTokenDecl (x : KTokenDecl) : String :=
  match x with
  | .Spread a0 => "ctor(KTokenDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Token a0 a1 a2 a3 => "ctor(KTokenDecl::Token(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KTokenDecl := ⟨__kayo_canon_KTokenDecl⟩
instance : Repr KTokenDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTokenDecl : KTokenDecl → Nat
  | .Spread _ => 0
  | .Token _ _ _ _ => 1
def __kayo_cmp_KTokenDecl (x y : KTokenDecl) : Ordering :=
  match x with
  | .Spread a0 => match y with | .Spread b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KTokenDecl y)
  | .Token a0 a1 a2 a3 => match y with | .Token b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KTokenDecl y)
instance : KayoCmp KTokenDecl := ⟨__kayo_cmp_KTokenDecl⟩
instance : BEq KTokenDecl := ⟨fun x y => __kayo_cmp_KTokenDecl x y == .eq⟩
instance : KayoKeyOrd KTokenDecl := ⟨fun x y => __kayo_cmp_KTokenDecl x y == .lt⟩
mutual
def __kayo_canon_KTokenDeclList (x : KTokenDeclList) : String :=
  match x with
  | .Nil => "ctor(KTokenDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTokenDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTokenDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTokenDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTokenDeclList := ⟨__kayo_canon_KTokenDeclList⟩
instance : Repr KTokenDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTokenDeclList : KTokenDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTokenDeclList (x y : KTokenDeclList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTokenDeclList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTokenDeclList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTokenDeclList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTokenDeclList y)
termination_by structural x
end
instance : KayoCmp KTokenDeclList := ⟨__kayo_cmp_KTokenDeclList⟩
instance : BEq KTokenDeclList := ⟨fun x y => __kayo_cmp_KTokenDeclList x y == .eq⟩
instance : KayoKeyOrd KTokenDeclList := ⟨fun x y => __kayo_cmp_KTokenDeclList x y == .lt⟩
mutual
def __kayo_canon_KTopItem (x : KTopItem) : String :=
  match x with
  | .Import a0 a1 => "ctor(KTopItem::Import(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Const a0 a1 a2 => "ctor(KTopItem::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Struct a0 a1 a2 => "ctor(KTopItem::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .LinearStruct a0 a1 a2 => "ctor(KTopItem::LinearStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .AffineStruct a0 a1 a2 => "ctor(KTopItem::AffineStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Enum a0 a1 a2 => "ctor(KTopItem::Enum(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Fn a0 => "ctor(KTopItem::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TapesGroup a0 a1 => "ctor(KTopItem::TapesGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Machine a0 => "ctor(KTopItem::Machine(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Effect a0 a1 => "ctor(KTopItem::Effect(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Law a0 => "ctor(KTopItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Mapping a0 a1 a2 a3 => "ctor(KTopItem::Mapping(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TokensGroup a0 a1 => "ctor(KTopItem::TokensGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Grammar a0 a1 a2 a3 => "ctor(KTopItem::Grammar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Query a0 a1 a2 a3 => "ctor(KTopItem::Query(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Pub a0 => "ctor(KTopItem::Pub(" ++ String.intercalate ", " [(__kayo_canon_KTopItem a0)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTopItem := ⟨__kayo_canon_KTopItem⟩
instance : Repr KTopItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_KTopItem : KTopItem → Nat
  | .Import _ _ => 0
  | .Const _ _ _ => 1
  | .Struct _ _ _ => 2
  | .LinearStruct _ _ _ => 3
  | .AffineStruct _ _ _ => 4
  | .Enum _ _ _ => 5
  | .Fn _ => 6
  | .TapesGroup _ _ => 7
  | .Machine _ => 8
  | .Effect _ _ => 9
  | .Law _ => 10
  | .Mapping _ _ _ _ => 11
  | .TokensGroup _ _ => 12
  | .Grammar _ _ _ _ => 13
  | .Query _ _ _ _ => 14
  | .Pub _ => 15
mutual
def __kayo_cmp_KTopItem (x y : KTopItem) : Ordering :=
  match x with
  | .Import a0 a1 => match y with | .Import b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTopItem y)
  | .Const a0 a1 a2 => match y with | .Const b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KTopItem y)
  | .Struct a0 a1 a2 => match y with | .Struct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KTopItem y)
  | .LinearStruct a0 a1 a2 => match y with | .LinearStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KTopItem y)
  | .AffineStruct a0 a1 a2 => match y with | .AffineStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KTopItem y)
  | .Enum a0 a1 a2 => match y with | .Enum b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 5 (__kayo_tag_KTopItem y)
  | .Fn a0 => match y with | .Fn b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_KTopItem y)
  | .TapesGroup a0 a1 => match y with | .TapesGroup b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 7 (__kayo_tag_KTopItem y)
  | .Machine a0 => match y with | .Machine b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_KTopItem y)
  | .Effect a0 a1 => match y with | .Effect b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 9 (__kayo_tag_KTopItem y)
  | .Law a0 => match y with | .Law b0 => (KayoCmp.kCmp a0 b0) | _ => compare 10 (__kayo_tag_KTopItem y)
  | .Mapping a0 a1 a2 a3 => match y with | .Mapping b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 11 (__kayo_tag_KTopItem y)
  | .TokensGroup a0 a1 => match y with | .TokensGroup b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 12 (__kayo_tag_KTopItem y)
  | .Grammar a0 a1 a2 a3 => match y with | .Grammar b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 13 (__kayo_tag_KTopItem y)
  | .Query a0 a1 a2 a3 => match y with | .Query b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 14 (__kayo_tag_KTopItem y)
  | .Pub a0 => match y with | .Pub b0 => (__kayo_cmp_KTopItem a0 b0) | _ => compare 15 (__kayo_tag_KTopItem y)
termination_by structural x
end
instance : KayoCmp KTopItem := ⟨__kayo_cmp_KTopItem⟩
instance : BEq KTopItem := ⟨fun x y => __kayo_cmp_KTopItem x y == .eq⟩
instance : KayoKeyOrd KTopItem := ⟨fun x y => __kayo_cmp_KTopItem x y == .lt⟩
def __kayo_canon_KProgram (x : KProgram) : String :=
  match x with
  | .Program a0 a1 => "ctor(KProgram::Program(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KProgram := ⟨__kayo_canon_KProgram⟩
instance : Repr KProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_KProgram (x y : KProgram) : Ordering :=
  match x with
  | .Program a0 a1 => match y with | .Program b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KProgram := ⟨__kayo_cmp_KProgram⟩
instance : BEq KProgram := ⟨fun x y => __kayo_cmp_KProgram x y == .eq⟩
instance : KayoKeyOrd KProgram := ⟨fun x y => __kayo_cmp_KProgram x y == .lt⟩

end KayoSpec
end

