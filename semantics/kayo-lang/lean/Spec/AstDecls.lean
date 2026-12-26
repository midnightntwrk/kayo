module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive KBitField where
  | Lit : Int → Int → KBitField
  | HexLit : String → Int → KBitField
  | Var : String → Int → KBitField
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
  | NegDecLit : Int → KPat
  | NegHexLit : String → KPat
  | NegFloatLit : String → KPat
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
  | Bits : (List KBitField) → KPat
  | At : String → KPat → KPat
  | Or : KPat → KPat → KPat
inductive KPatList where
  | Nil : KPatList
  | Single : KPat → KPatList
  | Cons : KPat → KPatList → KPatList
end
inductive KIdList where
  | Nil : KIdList
  | Single : String → KIdList
  | Cons : String → KIdList → KIdList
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
  | MachineStep : KType → KType
  | MachineTapes : KType → KType
  | MachineStates : KType → KIdList → KType
  | Generic : String → KTypeList → KType
  | Tuple : KType → KTypeList → KType
  | NatLit : Int → KType
  | NatAdd : KType → KType → KType
  | NatSub : KType → KType → KType
  | NatMul : KType → KType → KType
inductive KTypeList where
  | Nil : KTypeList
  | Single : KType → KTypeList
  | Cons : KType → KTypeList → KTypeList
end
inductive KEffectBind where
  | Bind : String → String → KEffectBind
inductive KEffectBinds where
  | One : KEffectBind → KEffectBinds
  | Many : (List KEffectBind) → KEffectBinds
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
  | Tuple : KExpr → (List KExpr) → KExpr
  | List : (List KListElem) → KExpr
  | StructLit : String → (List KFieldInit) → KExpr
  | Call : String → (List KExpr) → KExpr
  | QualPath : String → String → KExpr
  | QualCall : String → String → (List KExpr) → KExpr
  | QualStruct : String → String → (List KFieldInit) → KExpr
  | MachineInit : String → (List KFieldInit) → KExpr
  | MachineRun : String → (List KFieldInit) → KExpr
  | Turbofish : String → KTypeList → KTurbofishTail → KExpr
  | Inst : (List KType) → KExpr → KExpr
  | Field : KExpr → String → KExpr
  | Index : KExpr → Int → KExpr
  | MethodCall : KExpr → String → (List KExpr) → KExpr
  | Try : KExpr → KExpr
  | Handle : KExpr → (List KHandleArm) → KExpr
  | HandleEffect : KExpr → KEffectBinds → KExpr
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
  | Match : KCondExpr → (List KMatchArm) → KExpr
  | Lambda : KPatList → KExpr → KExpr
  | Forall : String → String → KExpr → KExpr
  | Exists : String → String → KExpr → KExpr
  | Let : KPat → (Option KType) → KExpr → KExpr → KExpr
inductive KFieldInit where
  | Shorthand : String → KFieldInit
  | Init : String → KExpr → KFieldInit
  | Spread : KExpr → KFieldInit
inductive KHandleArm where
  | Arm : KStatePat → KExpr → KHandleArm
inductive KListElem where
  | Expr : KExpr → KListElem
  | Spread : KExpr → KListElem
inductive KMatchArm where
  | Arm : KPat → (Option KBlock) → KExpr → KMatchArm
inductive KStmt where
  | Let : KPat → (Option KType) → KExpr → KStmt
  | Requires : KExpr → KStmt
  | Emit : KExpr → KStmt
  | Discard : KExpr → KStmt
  | Expr : KExpr → KStmt
inductive KTurbofishTail where
  | Call : (List KExpr) → KTurbofishTail
  | QualCall : String → (List KExpr) → KTurbofishTail
  | QualPath : String → KTurbofishTail
  | QualStruct : String → (List KFieldInit) → KTurbofishTail
  | StructLit : (List KFieldInit) → KTurbofishTail
  | MachineInit : (List KFieldInit) → KTurbofishTail
  | MachineRun : (List KFieldInit) → KTurbofishTail
end
inductive KParam where
  | Param : String → KType → KParam
inductive KLawBody where
  | Expr : KExpr → KLawBody
  | ForallSlice : KListPatElemList → String → String → KExpr → KLawBody
  | ForallSliceInst : KListPatElemList → String → KTypeList → String → KExpr → KLawBody
  | ForallVals : (List KParam) → KExpr → KLawBody
inductive KUsingGroup where
  | Group : String → String → KUsingGroup
  | Except : String → String → KIdList → KUsingGroup
inductive KUsing where
  | None : KUsing
  | Groups : (List KUsingGroup) → KUsing
inductive KLawDecl where
  | Law : String → KLawBody → KLawDecl
  | LawUsing : String → KLawBody → KUsing → KLawDecl
  | Premise : String → KLawBody → KUsing → KLawDecl
inductive KAbiItem where
  | FnSig : String → (List KParam) → KType → KAbiItem
  | RuleSig : String → (List KParam) → (Option KType) → KAbiItem
  | Law : KLawDecl → KAbiItem
inductive KGenericParam where
  | Type : String → KGenericParam
  | Bound : String → KType → KGenericParam
  | RefBound : String → KType → KType → KGenericParam
  | ConstNat : String → KGenericParam
  | ConstNatGe : String → Int → KGenericParam
inductive KFieldDecl where
  | Field : String → KType → KFieldDecl
inductive KAttr where
  | Flag : String → KAttr
  | Arg : String → String → KAttr
  | Decreases : KExpr → KAttr
  | Stuck : String → String → String → String → String → KAttr
inductive KOptRuleParams where
  | Params : (List KParam) → KOptRuleParams
inductive KTapeDiff where
  | Read : String → KPat → KTapeDiff
  | Write : String → KPat → KExpr → KTapeDiff
inductive KRuleSecondBrace where
  | None : KRuleSecondBrace
  | Diffs : (List KTapeDiff) → KRuleSecondBrace
mutual
inductive KStateExpr where
  | Unit : String → KStateExpr
  | Tuple : String → (List KExpr) → KStateExpr
  | Struct : String → (List KFieldInit) → KStateExpr
  | If : KCondExpr → KStateExpr → KStateExpr → KStateExpr
  | Match : KCondExpr → (List KStateMatchArm) → KStateExpr
inductive KStateMatchArm where
  | Arm : KPat → KStateExpr → KStateMatchArm
end
inductive KTapeOrInit where
  | ReadOrInit : String → KExpr → KTapeOrInit
  | ReadWild : String → KTapeOrInit
  | WriteExpr : String → KExpr → KExpr → KTapeOrInit
  | WriteWild : String → KExpr → KTapeOrInit
inductive KRuleBody where
  | Plain : (List KTapeDiff) → KRuleBody
  | TransTuple : KStatePat → String → (List KExpr) → (List KTapeDiff) → KRuleBody
  | TransIf : KStatePat → KCondExpr → KStateExpr → KStateExpr → (List KTapeDiff) → KRuleBody
  | TransMatch : KStatePat → KCondExpr → (List KStateMatchArm) → (List KTapeDiff) → KRuleBody
  | TransBrace : KStatePat → String → (List KTapeOrInit) → KRuleSecondBrace → KRuleBody
inductive KRuleDecl where
  | Rule : String → (Option KOptRuleParams) → (Option KType) → KRuleBody → (Option KBlock) → KRuleDecl
  | Pure : String → (Option KOptRuleParams) → (Option KType) → KExpr → KRuleDecl
inductive KTapeDecl where
  | Rw : String → KType → KTapeDecl
  | Ro : String → KType → KTapeDecl
  | Spread : String → KTapeDecl
inductive KVariantDecl where
  | Unit : String → KVariantDecl
  | Tuple : String → KTypeList → KVariantDecl
  | Struct : String → (List KFieldDecl) → KVariantDecl
  | TermUnit : String → KVariantDecl
  | TermTuple : String → KTypeList → KVariantDecl
  | TermStruct : String → (List KFieldDecl) → KVariantDecl
inductive KMachineItem where
  | Tapes : (List KTapeDecl) → KMachineItem
  | States : (List KVariantDecl) → KMachineItem
  | Rule : KRuleDecl → KMachineItem
inductive KGenericParamList where
  | Single : KGenericParam → KGenericParamList
  | Cons : KGenericParam → KGenericParamList → KGenericParamList
inductive KMachineSig where
  | Generic : KGenericParamList → KMachineSig
  | GenericAbi : KGenericParamList → (List KType) → KMachineSig
  | Abi : (List KType) → KMachineSig
inductive KMachineDecl where
  | Machine : (List KAttr) → String → (Option KIdList) → (Option KType) → (List KMachineItem) → KMachineDecl
  | Typed : (List KAttr) → String → KMachineSig → (Option KIdList) → (Option KType) → (List KMachineItem) → KMachineDecl
inductive KTokenDecl where
  | Spread : String → KTokenDecl
  | Token : (List KAttr) → String → (Option KType) → String → KTokenDecl
inductive KHookBind where
  | Bind : String → String → (List KExpr) → KExpr → KHookBind
inductive KOptWith where
  | With : (List KHookBind) → KOptWith
inductive KTestDecl where
  | Test : String → (Option KOptWith) → KBlock → KTestDecl
inductive KGenericParams where
  | None : KGenericParams
  | Some : KGenericParamList → KGenericParams
inductive KFnDecl where
  | Fn : (List KAttr) → String → KGenericParams → (List KParam) → KType → (Option KExpr) → KBlock → KFnDecl
  | PartialFn : (List KAttr) → String → KGenericParams → (List KParam) → KType → (Option KExpr) → KBlock → KFnDecl
  | TransparentFn : (List KAttr) → String → KGenericParams → (List KParam) → KType → (Option KExpr) → KBlock → KFnDecl
  | TransparentPartialFn : (List KAttr) → String → KGenericParams → (List KParam) → KType → (Option KExpr) → KBlock → KFnDecl
inductive KFormatTarget where
  | NonTerm : String → KFormatTarget
  | Ctor : String → String → KFormatTarget
  | CtorField : String → String → String → KFormatTarget
inductive KFormatArgs where
  | Lits : (List String) → KFormatArgs
  | Inside : String → String → KFormatArgs
  | Targets : (List KFormatTarget) → KFormatArgs
  | OptTargets : String → (List KFormatTarget) → KFormatArgs
inductive KFormatDir where
  | Scoped : (List KFormatTarget) → (List KFormatDir) → KFormatDir
  | Rule : String → KFormatArgs → KFormatDir
inductive KGrammarRhs where
  | Ctor : String → String → KIdList → KGrammarRhs
  | UnitCtor : String → String → KGrammarRhs
  | BracketVar : String → KGrammarRhs
  | Guarded : KGrammarRhs → (List KStmt) → KGrammarRhs
inductive KOptCallArgs where
  | None : KOptCallArgs
  | Some : (List KExpr) → KOptCallArgs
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
  | TypedCall : String → String → (List KExpr) → KGrammarSym
  | ByteRead : String → String → String → KOptCallArgs → KGrammarSym
inductive KQualCtor where
  | Ctor : String → String → KQualCtor
inductive KPrecLevel where
  | Left : (List KQualCtor) → KPrecLevel
  | Right : (List KQualCtor) → KPrecLevel
  | NonAssoc : (List KQualCtor) → KPrecLevel
  | Default : (List KQualCtor) → KPrecLevel
mutual
inductive KGrammarIdentTail where
  | NonTermBlock : String → (List KGrammarItemDecl) → KGrammarIdentTail
  | NonTermBlockSelf : (List KGrammarItemDecl) → KGrammarIdentTail
  | ParamNonTermBlock : (List KParam) → String → (List KGrammarItemDecl) → KGrammarIdentTail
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
  | TypedCallRule : String → (List KExpr) → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | ByteReadRule : String → String → KOptCallArgs → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | NonTermRule : (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
inductive KGrammarItemDecl where
  | InlineToken : (List KAttr) → String → (Option KType) → String → KGrammarItemDecl
  | Precedence : (List KPrecLevel) → KGrammarItemDecl
  | Format : (List KFormatDir) → KGrammarItemDecl
  | RuleEmpty : KGrammarRhs → KGrammarItemDecl
  | RuleLead : KGrammarSym → (List KGrammarSym) → KGrammarRhs → KGrammarItemDecl
  | IdentRule : String → KGrammarIdentTail → KGrammarItemDecl
end
inductive KHookItem where
  | FnSig : (List KAttr) → String → (List KParam) → KType → KHookItem
  | Law : KLawDecl → KHookItem
inductive KMappingArm where
  | Arm : KPat → KPat → KMappingArm
inductive KCrashRef where
  | Ref : String → String → KCrashRef
inductive KCrashRefs where
  | One : KCrashRef → KCrashRefs
  | Set : (List KCrashRef) → KCrashRefs
inductive KCrashField where
  | Persist : KCrashRefs → KCrashField
  | Faults : KCrashRefs → KCrashField
  | Barrier : KCrashRefs → KCrashField
  | Reboot : String → KCrashField
inductive KCrashFields where
  | Nil : KCrashFields
  | Single : KCrashField → KCrashFields
  | Cons : KCrashField → KCrashFields → KCrashFields
inductive KRefineField where
  | Map : KExpr → KRefineField
  | Observes : KIdList → KRefineField
  | AllowUndef : KIdList → KRefineField
  | Crash : KCrashFields → KRefineField
inductive KTopItem where
  | Import : String → KIdList → KTopItem
  | Const : String → KType → KExpr → KTopItem
  | Struct : String → KGenericParams → (List KFieldDecl) → KTopItem
  | LinearStruct : String → KGenericParams → (List KFieldDecl) → KTopItem
  | AffineStruct : String → KGenericParams → (List KFieldDecl) → KTopItem
  | Enum : String → KGenericParams → (List KVariantDecl) → KTopItem
  | Fn : KFnDecl → KTopItem
  | TapesGroup : String → (List KTapeDecl) → KTopItem
  | Machine : KMachineDecl → KTopItem
  | Effect : String → KGenericParams → (List KHookItem) → KTopItem
  | Law : KLawDecl → KTopItem
  | Mapping : String → KType → KType → (List KMappingArm) → KTopItem
  | TokensGroup : String → (List KTokenDecl) → KTopItem
  | Grammar : String → String → String → (List KGrammarItemDecl) → KTopItem
  | Query : String → (List KParam) → KType → KBlock → KTopItem
  | Pub : KTopItem → KTopItem
  | ImportPkg : String → String → KIdList → KTopItem
  | UseLawGroup : (List String) → String → KTopItem
  | Abi : String → KGenericParams → (List KAbiItem) → KTopItem
  | Refinement : String → KGenericParams → KType → KType → (List KRefineField) → KUsing → KTopItem
  | LawGroup : String → String → (List KLawDecl) → KTopItem
  | Relation : (List KAttr) → String → (List KParam) → KTopItem
inductive KProgram where
  | Program : (List KTopItem) → (List KTestDecl) → KProgram

end KayoSpec
