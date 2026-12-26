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
def __kayo_canon_KoreSort.build (x : KoreSort) : KayoCanon.Builder :=
  match x with
  | .Var a0 => kayoChunk "ctor(KoreSort::Var(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .App a0 a1 => kayoChunk "ctor(KoreSort::App(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KoreSort_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KoreSort_nested0.build (x : (List KoreSort)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KoreSort.build a)) xs.isEmpty (__kayo_canon_KoreSort_nested0.build xs)
termination_by structural x
end
def __kayo_canon_KoreSort (x : KoreSort) : String := (__kayo_canon_KoreSort.build x).render
instance : KayoCanon KoreSort := ⟨__kayo_canon_KoreSort⟩
instance : Repr KoreSort where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreElemVar (x : KoreElemVar) : String :=
  match x with
  | .ElemVar a0 a1 => "ctor(KoreElemVar::ElemVar(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KoreElemVar := ⟨__kayo_canon_KoreElemVar⟩
instance : Repr KoreElemVar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreSetVar (x : KoreSetVar) : String :=
  match x with
  | .SetVar a0 a1 => "ctor(KoreSetVar::SetVar(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KoreSetVar := ⟨__kayo_canon_KoreSetVar⟩
instance : Repr KoreSetVar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KoreApp.build (x : KoreApp) : KayoCanon.Builder :=
  match x with
  | .App a0 a1 a2 => kayoChunk "ctor(KoreApp::App(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KoreApp_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KorePattern.build (x : KorePattern) : KayoCanon.Builder :=
  match x with
  | .ElemVar a0 => kayoChunk "ctor(KorePattern::ElemVar(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .SetVar a0 => kayoChunk "ctor(KorePattern::SetVar(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .App a0 => kayoChunk "ctor(KorePattern::App(" ++ (__kayo_canon_KoreApp.build a0) ++ kayoChunk "))"
  | .StrLit a0 => kayoChunk "ctor(KorePattern::StrLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Top a0 => kayoChunk "ctor(KorePattern::Top(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Bottom a0 => kayoChunk "ctor(KorePattern::Bottom(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Not a0 a1 => kayoChunk "ctor(KorePattern::Not(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a1) ++ kayoChunk "))"
  | .And a0 a1 => kayoChunk "ctor(KorePattern::And(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KoreApp_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Or a0 a1 => kayoChunk "ctor(KorePattern::Or(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KoreApp_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Implies a0 a1 a2 => kayoChunk "ctor(KorePattern::Implies(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk "))"
  | .Iff a0 a1 a2 => kayoChunk "ctor(KorePattern::Iff(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk "))"
  | .Exists a0 a1 a2 => kayoChunk "ctor(KorePattern::Exists(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk "))"
  | .Forall a0 a1 a2 => kayoChunk "ctor(KorePattern::Forall(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk "))"
  | .Mu a0 a1 => kayoChunk "ctor(KorePattern::Mu(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a1) ++ kayoChunk "))"
  | .Nu a0 a1 => kayoChunk "ctor(KorePattern::Nu(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a1) ++ kayoChunk "))"
  | .Ceil a0 a1 a2 => kayoChunk "ctor(KorePattern::Ceil(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk "))"
  | .Floor a0 a1 a2 => kayoChunk "ctor(KorePattern::Floor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk "))"
  | .Equals a0 a1 a2 a3 => kayoChunk "ctor(KorePattern::Equals(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a3) ++ kayoChunk "))"
  | .In a0 a1 a2 a3 => kayoChunk "ctor(KorePattern::In(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a3) ++ kayoChunk "))"
  | .Next a0 a1 => kayoChunk "ctor(KorePattern::Next(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a1) ++ kayoChunk "))"
  | .Rewrites a0 a1 a2 => kayoChunk "ctor(KorePattern::Rewrites(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a1) ++ kayoChunk ", " ++ (__kayo_canon_KorePattern.build a2) ++ kayoChunk "))"
  | .Dv a0 a1 => kayoChunk "ctor(KorePattern::Dv(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .LeftAssoc a0 => kayoChunk "ctor(KorePattern::LeftAssoc(" ++ (__kayo_canon_KoreApp.build a0) ++ kayoChunk "))"
  | .RightAssoc a0 => kayoChunk "ctor(KorePattern::RightAssoc(" ++ (__kayo_canon_KoreApp.build a0) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KoreApp_nested0.build (x : (List KorePattern)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KorePattern.build a)) xs.isEmpty (__kayo_canon_KoreApp_nested0.build xs)
termination_by structural x
end
def __kayo_canon_KoreApp (x : KoreApp) : String := (__kayo_canon_KoreApp.build x).render
instance : KayoCanon KoreApp := ⟨__kayo_canon_KoreApp⟩
instance : Repr KoreApp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KorePattern (x : KorePattern) : String := (__kayo_canon_KorePattern.build x).render
instance : KayoCanon KorePattern := ⟨__kayo_canon_KorePattern⟩
instance : Repr KorePattern where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreHead (x : KoreHead) : String :=
  match x with
  | .Head a0 a1 => "ctor(KoreHead::Head(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KoreHead := ⟨__kayo_canon_KoreHead⟩
instance : Repr KoreHead where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreSentence (x : KoreSentence) : String :=
  match x with
  | .Import a0 a1 => "ctor(KoreSentence::Import(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .SortDecl a0 a1 a2 => "ctor(KoreSentence::SortDecl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .HookedSortDecl a0 a1 a2 => "ctor(KoreSentence::HookedSortDecl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .SymbolDecl a0 a1 a2 a3 => "ctor(KoreSentence::SymbolDecl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .HookedSymbolDecl a0 a1 a2 a3 => "ctor(KoreSentence::HookedSymbolDecl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .AliasDecl a0 a1 a2 a3 a4 a5 => "ctor(KoreSentence::AliasDecl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ "))"
  | .Axiom a0 a1 a2 => "ctor(KoreSentence::Axiom(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Claim a0 a1 a2 => "ctor(KoreSentence::Claim(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon KoreSentence := ⟨__kayo_canon_KoreSentence⟩
instance : Repr KoreSentence where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreModule (x : KoreModule) : String :=
  match x with
  | .Module a0 a1 a2 => "ctor(KoreModule::Module(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon KoreModule := ⟨__kayo_canon_KoreModule⟩
instance : Repr KoreModule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreReading (x : KoreReading) : String :=
  match x with
  | .Reading a0 a1 => "ctor(KoreReading::Reading(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KoreReading := ⟨__kayo_canon_KoreReading⟩
instance : Repr KoreReading where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreEnd (x : KoreEnd) : String :=
  match x with
  | .Finals a0 => "ctor(KoreEnd::Finals(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NoModel a0 => "ctor(KoreEnd::NoModel(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Open a0 => "ctor(KoreEnd::Open(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Undetermined a0 => "ctor(KoreEnd::Undetermined(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unwritable a0 a1 => "ctor(KoreEnd::Unwritable(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Refused a0 => "ctor(KoreEnd::Refused(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unsupported a0 => "ctor(KoreEnd::Unsupported(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KoreEnd := ⟨__kayo_canon_KoreEnd⟩
instance : Repr KoreEnd where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreDecision (x : KoreDecision) : String :=
  match x with
  | .Fixed a0 => "ctor(KoreDecision::Fixed(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Policy a0 a1 => "ctor(KoreDecision::Policy(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KoreDecision := ⟨__kayo_canon_KoreDecision⟩
instance : Repr KoreDecision where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreMode (x : KoreMode) : String :=
  match x with
  | .Default => "ctor(KoreMode::Default)"
  | .Explicit => "ctor(KoreMode::Explicit)"
instance : KayoCanon KoreMode := ⟨__kayo_canon_KoreMode⟩
instance : Repr KoreMode where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreDoc (x : KoreDoc) : String :=
  match x with
  | .Def a0 a1 => "ctor(KoreDoc::Def(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Request a0 a1 a2 a3 a4 a5 => "ctor(KoreDoc::Request(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ "))"
instance : KayoCanon KoreDoc := ⟨__kayo_canon_KoreDoc⟩
instance : Repr KoreDoc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KoreParam (x : KoreParam) : String :=
  match x with
  | .Param a0 a1 a2 a3 a4 => "ctor(KoreParam::Param(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
instance : KayoCanon KoreParam := ⟨__kayo_canon_KoreParam⟩
instance : Repr KoreParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
