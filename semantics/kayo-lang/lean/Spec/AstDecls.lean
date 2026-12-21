module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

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
inductive KHookBind where
  | Bind : String → String → KExprList → KExpr → KHookBind
inductive KHookBindList where
  | Nil : KHookBindList
  | Single : KHookBind → KHookBindList
  | Cons : KHookBind → KHookBindList → KHookBindList
inductive KTestDecl where
  | Test : String → (Option KHookBindList) → KBlock → KTestDecl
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
  | TypedSep0Trailing : String → String → String → KGrammarSym
  | TypedSep1Trailing : String → String → String → KGrammarSym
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
  | TypedSep0TrailingRule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedSep1TrailingRule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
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
