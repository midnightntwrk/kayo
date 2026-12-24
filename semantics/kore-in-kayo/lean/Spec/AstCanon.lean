module
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
mutual
def __kayo_canon_KoreSort (x : KoreSort) : String :=
  match x with
  | .Var a0 => "ctor(KoreSort::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .App a0 a1 => "ctor(KoreSort::App(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KoreSort_nested0 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_KoreSort_nested0 (x : (List KoreSort)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KoreSort a) :: __kayo_canon_KoreSort_nested0 xs
termination_by structural x
end
instance : KayoCanon KoreSort := ⟨__kayo_canon_KoreSort⟩
instance : Repr KoreSort where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreElemVar (x : KoreElemVar) : String :=
  match x with
  | .ElemVar a0 a1 => "ctor(KoreElemVar::ElemVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KoreElemVar := ⟨__kayo_canon_KoreElemVar⟩
instance : Repr KoreElemVar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreSetVar (x : KoreSetVar) : String :=
  match x with
  | .SetVar a0 a1 => "ctor(KoreSetVar::SetVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KoreSetVar := ⟨__kayo_canon_KoreSetVar⟩
instance : Repr KoreSetVar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KoreApp (x : KoreApp) : String :=
  match x with
  | .App a0 a1 a2 => "ctor(KoreApp::App(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KoreApp_nested0 a2) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_KorePattern (x : KorePattern) : String :=
  match x with
  | .ElemVar a0 => "ctor(KorePattern::ElemVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .SetVar a0 => "ctor(KorePattern::SetVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .App a0 => "ctor(KorePattern::App(" ++ String.intercalate ", " [(__kayo_canon_KoreApp a0)] ++ "))"
  | .StrLit a0 => "ctor(KorePattern::StrLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Top a0 => "ctor(KorePattern::Top(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Bottom a0 => "ctor(KorePattern::Bottom(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Not a0 a1 => "ctor(KorePattern::Not(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KorePattern a1)] ++ "))"
  | .And a0 a1 => "ctor(KorePattern::And(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KoreApp_nested0 a1) ++ "])" )] ++ "))"
  | .Or a0 a1 => "ctor(KorePattern::Or(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KoreApp_nested0 a1) ++ "])" )] ++ "))"
  | .Implies a0 a1 a2 => "ctor(KorePattern::Implies(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KorePattern a1), (__kayo_canon_KorePattern a2)] ++ "))"
  | .Iff a0 a1 a2 => "ctor(KorePattern::Iff(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KorePattern a1), (__kayo_canon_KorePattern a2)] ++ "))"
  | .Exists a0 a1 a2 => "ctor(KorePattern::Exists(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KorePattern a2)] ++ "))"
  | .Forall a0 a1 a2 => "ctor(KorePattern::Forall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KorePattern a2)] ++ "))"
  | .Mu a0 a1 => "ctor(KorePattern::Mu(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KorePattern a1)] ++ "))"
  | .Nu a0 a1 => "ctor(KorePattern::Nu(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KorePattern a1)] ++ "))"
  | .Ceil a0 a1 a2 => "ctor(KorePattern::Ceil(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KorePattern a2)] ++ "))"
  | .Floor a0 a1 a2 => "ctor(KorePattern::Floor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KorePattern a2)] ++ "))"
  | .Equals a0 a1 a2 a3 => "ctor(KorePattern::Equals(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KorePattern a2), (__kayo_canon_KorePattern a3)] ++ "))"
  | .In a0 a1 a2 a3 => "ctor(KorePattern::In(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KorePattern a2), (__kayo_canon_KorePattern a3)] ++ "))"
  | .Next a0 a1 => "ctor(KorePattern::Next(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KorePattern a1)] ++ "))"
  | .Rewrites a0 a1 a2 => "ctor(KorePattern::Rewrites(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KorePattern a1), (__kayo_canon_KorePattern a2)] ++ "))"
  | .Dv a0 a1 => "ctor(KorePattern::Dv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .LeftAssoc a0 => "ctor(KorePattern::LeftAssoc(" ++ String.intercalate ", " [(__kayo_canon_KoreApp a0)] ++ "))"
  | .RightAssoc a0 => "ctor(KorePattern::RightAssoc(" ++ String.intercalate ", " [(__kayo_canon_KoreApp a0)] ++ "))"
termination_by structural x
def __kayo_canon_KoreApp_nested0 (x : (List KorePattern)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KorePattern a) :: __kayo_canon_KoreApp_nested0 xs
termination_by structural x
end
instance : KayoCanon KoreApp := ⟨__kayo_canon_KoreApp⟩
instance : Repr KoreApp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KorePattern := ⟨__kayo_canon_KorePattern⟩
instance : Repr KorePattern where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreHead (x : KoreHead) : String :=
  match x with
  | .Head a0 a1 => "ctor(KoreHead::Head(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KoreHead := ⟨__kayo_canon_KoreHead⟩
instance : Repr KoreHead where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreSentence (x : KoreSentence) : String :=
  match x with
  | .Import a0 a1 => "ctor(KoreSentence::Import(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .SortDecl a0 a1 a2 => "ctor(KoreSentence::SortDecl(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .HookedSortDecl a0 a1 a2 => "ctor(KoreSentence::HookedSortDecl(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .SymbolDecl a0 a1 a2 a3 => "ctor(KoreSentence::SymbolDecl(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .HookedSymbolDecl a0 a1 a2 a3 => "ctor(KoreSentence::HookedSymbolDecl(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .AliasDecl a0 a1 a2 a3 a4 a5 => "ctor(KoreSentence::AliasDecl(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5)] ++ "))"
  | .Axiom a0 a1 a2 => "ctor(KoreSentence::Axiom(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Claim a0 a1 a2 => "ctor(KoreSentence::Claim(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KoreSentence := ⟨__kayo_canon_KoreSentence⟩
instance : Repr KoreSentence where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreModule (x : KoreModule) : String :=
  match x with
  | .Module a0 a1 a2 => "ctor(KoreModule::Module(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KoreModule := ⟨__kayo_canon_KoreModule⟩
instance : Repr KoreModule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreReading (x : KoreReading) : String :=
  match x with
  | .Reading a0 a1 => "ctor(KoreReading::Reading(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KoreReading := ⟨__kayo_canon_KoreReading⟩
instance : Repr KoreReading where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreEnd (x : KoreEnd) : String :=
  match x with
  | .Finals a0 => "ctor(KoreEnd::Finals(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoModel a0 => "ctor(KoreEnd::NoModel(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Open a0 => "ctor(KoreEnd::Open(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Undetermined a0 => "ctor(KoreEnd::Undetermined(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unwritable a0 a1 => "ctor(KoreEnd::Unwritable(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Refused a0 => "ctor(KoreEnd::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unsupported a0 => "ctor(KoreEnd::Unsupported(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KoreEnd := ⟨__kayo_canon_KoreEnd⟩
instance : Repr KoreEnd where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreDecision (x : KoreDecision) : String :=
  match x with
  | .Fixed a0 => "ctor(KoreDecision::Fixed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Policy a0 a1 => "ctor(KoreDecision::Policy(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KoreDecision := ⟨__kayo_canon_KoreDecision⟩
instance : Repr KoreDecision where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreMode (x : KoreMode) : String :=
  match x with
  | .Default => "ctor(KoreMode::Default" ++ String.intercalate ", " [] ++ ")"
  | .Explicit => "ctor(KoreMode::Explicit" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon KoreMode := ⟨__kayo_canon_KoreMode⟩
instance : Repr KoreMode where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreDoc (x : KoreDoc) : String :=
  match x with
  | .Def a0 a1 => "ctor(KoreDoc::Def(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Request a0 a1 a2 a3 a4 a5 => "ctor(KoreDoc::Request(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5)] ++ "))"
instance : KayoCanon KoreDoc := ⟨__kayo_canon_KoreDoc⟩
instance : Repr KoreDoc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreParam (x : KoreParam) : String :=
  match x with
  | .Param a0 a1 a2 a3 a4 => "ctor(KoreParam::Param(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KoreParam := ⟨__kayo_canon_KoreParam⟩
instance : Repr KoreParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
