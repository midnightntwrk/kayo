module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive KoreSort where
  | Var : String → KoreSort
  | App : String → (List KoreSort) → KoreSort
inductive KoreElemVar where
  | ElemVar : String → KoreSort → KoreElemVar
inductive KoreSetVar where
  | SetVar : String → KoreSort → KoreSetVar
mutual
inductive KoreApp where
  | App : String → (List KoreSort) → (List KorePattern) → KoreApp
inductive KorePattern where
  | ElemVar : KoreElemVar → KorePattern
  | SetVar : KoreSetVar → KorePattern
  | App : KoreApp → KorePattern
  | StrLit : String → KorePattern
  | Top : KoreSort → KorePattern
  | Bottom : KoreSort → KorePattern
  | Not : KoreSort → KorePattern → KorePattern
  | And : KoreSort → (List KorePattern) → KorePattern
  | Or : KoreSort → (List KorePattern) → KorePattern
  | Implies : KoreSort → KorePattern → KorePattern → KorePattern
  | Iff : KoreSort → KorePattern → KorePattern → KorePattern
  | Exists : KoreSort → KoreElemVar → KorePattern → KorePattern
  | Forall : KoreSort → KoreElemVar → KorePattern → KorePattern
  | Mu : KoreSetVar → KorePattern → KorePattern
  | Nu : KoreSetVar → KorePattern → KorePattern
  | Ceil : KoreSort → KoreSort → KorePattern → KorePattern
  | Floor : KoreSort → KoreSort → KorePattern → KorePattern
  | Equals : KoreSort → KoreSort → KorePattern → KorePattern → KorePattern
  | In : KoreSort → KoreSort → KorePattern → KorePattern → KorePattern
  | Next : KoreSort → KorePattern → KorePattern
  | Rewrites : KoreSort → KorePattern → KorePattern → KorePattern
  | Dv : KoreSort → String → KorePattern
  | LeftAssoc : KoreApp → KorePattern
  | RightAssoc : KoreApp → KorePattern
end
inductive KoreHead where
  | Head : String → (List String) → KoreHead
inductive KoreSentence where
  | Import : String → (List KoreApp) → KoreSentence
  | SortDecl : String → (List String) → (List KoreApp) → KoreSentence
  | HookedSortDecl : String → (List String) → (List KoreApp) → KoreSentence
  | SymbolDecl : KoreHead → (List KoreSort) → KoreSort → (List KoreApp) → KoreSentence
  | HookedSymbolDecl : KoreHead → (List KoreSort) → KoreSort → (List KoreApp) → KoreSentence
  | AliasDecl : KoreHead → (List KoreSort) → KoreSort → KoreApp → KorePattern → (List KoreApp) → KoreSentence
  | Axiom : (List String) → KorePattern → (List KoreApp) → KoreSentence
  | Claim : (List String) → KorePattern → (List KoreApp) → KoreSentence
inductive KoreModule where
  | Module : String → (List KoreSentence) → (List KoreApp) → KoreModule
inductive KoreReading where
  | Reading : String → String → KoreReading
inductive KoreEnd where
  | Finals : (List KorePattern) → KoreEnd
  | NoModel : (List String) → KoreEnd
  | Open : (List String) → KoreEnd
  | Undetermined : String → KoreEnd
  | Unwritable : KoreSort → String → KoreEnd
  | Refused : String → KoreEnd
  | Unsupported : String → KoreEnd
inductive KoreDecision where
  | Fixed : String → KoreDecision
  | Policy : String → (List String) → KoreDecision
inductive KoreMode where
  | Default : KoreMode
  | Explicit : KoreMode
inductive KoreDoc where
  | Def : (List KoreApp) → (List KoreModule) → KoreDoc
  | Request : String → KoreMode → (List KoreReading) → KorePattern → (List KoreApp) → (List KoreModule) → KoreDoc
inductive KoreParam where
  | Param : String → String → String → (List String) → KoreDecision → KoreParam

end KayoSpec
