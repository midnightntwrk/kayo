import KayoBridge.Certificates
import KoreLean.Proofs.SourceProof

namespace KayoBridge.Examples.Stationary
open KoreLean Parser Proofs.SourceProof Rulings Certificates

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

structure IdleStepRec where
  state : Unit
  event : Option Unit

instance : ToKore IdleStepRec where
  toKore r := valStep "Idle" fieldNil (toKore r.state) (encodeOption toKore r.event)

def trace : List IdleStepRec :=
  replayTrace IdleStepRec.state IdleStepRec.mk (fun _ => some none) (fun _ => none)
    1 ⟨(), none⟩

def v := sortVal
def entry := ctor "LblTestMain" []
def rhs := ctor "LblVStep" [.dv (.app "SortString" []) "Idle", fieldNil, valUnit, optNone]
def mainRhs := valList (listCons (ctor "LblRow0" []) listNil)
def ss : List Sentence := [
  .sortDecl ⟨"SortString", [], false, []⟩,
  .sortDecl ⟨"SortVal", [], false, []⟩,
  .symbol ⟨"LblVUnit", [], [], v, false, []⟩,
  .symbol ⟨"LblVNone", [], [], v, false, []⟩,
  .symbol ⟨"LblLNil", [], [], v, false, []⟩,
  .symbol ⟨"LblLCons", [], [v,v], v, false, []⟩,
  .symbol ⟨"LblVList", [], [v], v, false, []⟩,
  .symbol ⟨"LblFNil", [], [], v, false, []⟩,
  .symbol ⟨"LblVStep", [], [.app "SortString" [],v,v,v], v, false, []⟩,
  .aliasDecl ⟨"LblRow0", [], [], v, false, []⟩ (ctor "LblRow0" []) rhs,
  .aliasDecl ⟨"LblTestMain", [], [], v, false, []⟩ entry mainRhs]
def req : Request := ⟨⟨[], [⟨"KAYO-SPEC",ss,[]⟩]⟩,"KAYO-SPEC",entry,strictReadings,[],.auto⟩
def body := include_str "Stationary.kore"
def initial := "LblTestMain{}()\n"

theorem readEntry : Surface.startViews initial = .ok ⟨entry, .ok entry⟩ := by
  kore_views initial using "LblTestMain{}()\n"

theorem readBody : Surface.definitionViews body = .ok ⟨req.definition, .ok req.definition⟩ := by
  kore_views body using r#"[] module KAYO-SPEC
sort SortString{} []
sort SortVal{} []
symbol LblVUnit{}() : SortVal{} []
symbol LblVNone{}() : SortVal{} []
symbol LblLNil{}() : SortVal{} []
symbol LblLCons{}(SortVal{},SortVal{}) : SortVal{} []
symbol LblVList{}(SortVal{}) : SortVal{} []
symbol LblFNil{}() : SortVal{} []
symbol LblVStep{}(SortString{},SortVal{},SortVal{},SortVal{}) : SortVal{} []
alias LblRow0{}() : SortVal{} where LblRow0{}() := LblVStep{}(\dv{SortString{}}("Idle"),LblFNil{}(),LblVUnit{}(),LblVNone{}()) []
alias LblTestMain{}() : SortVal{} where LblTestMain{}() := LblVList{}(LblLCons{}(LblRow0{}(),LblLNil{}())) []
endmodule []
"#

theorem scopeEq : Signature.ofModule req.definition req.root = Signature.ofSentences ss := by
  simp [req, Signature.ofModule, Definition.scope, KModule.imports, ss]

theorem sigEq : req.signature = { Signature.ofSentences ss with writtenStart := some entry, writtenCensus := [], predicateRequires := none } := by
  rw [Request.signature, scopeEq]
  rfl

theorem valid : P1.Answerable req := by
  apply (P1.refusal_none _).mp
  rw [P1.refusal, P1.definitionChecks, P1.requestChecks, sigEq]
  have unique : P1.uniqueNames req.definition = true := by
    apply (P1.uniqueNames_iff _).mpr
    exact ⟨by decide, by decide, by simp [req, ss, Sentence.params]⟩
  rw [unique]
  have sc := scopeEq
  unfold req at sc
  simp only [req, List.map_cons, List.map_nil, List.all_cons, List.all_nil, sc,
    Signature.axioms, Signature.sentences_ofSentences]
  simp only [ss, v, entry, mainRhs, valList, listCons, listNil, rhs, fieldNil, valUnit, optNone, sortVal, ctor, List.all_cons, List.all_nil,
    P1.declSorts, Sentence.params, P1.patterns, P1.namesOK, P1.patternOK, Pat.every,
    Pat.fold, Pat.foldList, P1.nodeOK, Pat.localSorts, Signature.sortOK, KSort.fold,
    KSort.foldList, Std.HashMap.contains_eq_isSome_getElem?, P1.argumentsOK, List.zip, List.zipWith,
    P1.aliasOK, P1.aliasOKWith, Signature.result?, Signature.profile?,
    Signature.lookup_symbol, Signature.lookup_sort]
  rw [P1.firstFailure_none]
  simp only [P1.Passes, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  repeat' first | rfl | constructor

theorem readOK : RuleAliases.read body "KAYO-SPEC" initial strictReadings =
    .ok (.accepted req req) := by
  have accept := accepted readBody readEntry valid (by rfl) (by rfl) (by rfl)
  rw [RuleAliases.read, show surfaceRequest body "KAYO-SPEC" initial strictReadings = _ from accept]
  have clear : P1.survivors (P1.aliasDependencies ss) (P1.aliasDependencies ss).length = [] := by
    change P1.survivors (P1.aliasDependencies ss) 2 = _
    simp only [P1.survivors, survivorLookup]
    rfl
  have acyclic : Alias.acyclic ss = true := by simp only [Alias.acyclic, clear]; rfl
  have survive : RuleAliases.surviving req = true := by
    simp only [RuleAliases.surviving, sigEq, Signature.sentences_ofSentences, acyclic]
    rfl
  have elabOK : RuleAliases.elaborate (RuleAliases.theoryInput body req) = .ok req := by
    have active : RuleAliases.theoryInput body req = req := by
      simp only [RuleAliases.theoryInput, Alias.active, req, clear]
      rfl
    rw [active]
    have prot : Alias.protectedRules req = true := by
      simp only [Alias.protectedRules, req, List.flatMap_cons, List.flatMap_nil, List.append_nil, acyclic]
      rfl
    rw [RuleAliases.elaborate, ite_eq_left prot, RuleAliases.elaborateModule,
      show Alias.eliminate? req = some req from rfl]
    simp only [show Alias.contained req = true from rfl, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, show Alias.expandRules? req = some req from rfl, survive, (P1.refusal_none req).mpr valid]
  simp only [elabOK]
  rfl

def target := { req with evalMode := .cbv }

theorem closed (priority : Choice → Formula → Option Nat) :
    StationaryTrace priority body initial trace := by
  refine ⟨req, req, sourceStationary (s := v) priority readOK ?_ ?_ ?_ ?_⟩
  · change req.signature.result? (.app ⟨"LblTestMain", []⟩ []) = _
    rw [Signature.result?, Signature.profile?, sigEq, Signature.lookup_symbol]
    rfl
  · rw [Signature.rules, Signature.axioms, sigEq, Signature.sentences_ofSentences]
    rfl
  · apply (writable_iff _ _).mp
    change writable req [valList (listCons rhs listNil)] = true
    simp only [writable, List.all_cons, valList, listCons, listNil, rhs, fieldNil, valUnit,
      optNone, ctor, P1.patternOK, Pat.every, Pat.fold, Pat.foldList, P1.nodeOK, Pat.localSorts,
      Signature.sortOK, P1.argumentsOK, List.zip, List.zipWith, Signature.result?, Signature.profile?,
      sigEq, Signature.lookup_symbol, Signature.lookup_sort]
    rfl
  · have decls : target.signature.sentences = ss := by
      change req.signature.sentences = _
      rw [sigEq, Signature.sentences_ofSentences]
    have row : EqReason (Structural.deployed priority) target (ctor "LblRow0" [])
        (toKore (IdleStepRec.mk () none)) :=
      .trans (.alias (s := v) (rhs := rhs) (by rw [decls]; simp [ss]))
        (.compute trace.head? rfl rfl)
    have proof : EqReason (Structural.deployed priority) target entry (valList (encodeList toKore trace)) :=
      .trans (.alias (s := v) (rhs := mainRhs) (by rw [decls]; simp [ss, entry]))
        (.list (.cons row (.refl listNil)))
    exact proof.sound

theorem positive : ModelCheck.deployed req = some true := by
  have ok : ModelCheck.stationaryAliases req = true := by
    apply decide_eq_true_iff.mpr
    refine ⟨?_,?_,?_,(P1.refusal_none req).mpr valid,?_⟩
    · rw [sigEq,Signature.sentences_ofSentences]
      rfl
    · rw [ModelCheck.aliasData,sigEq,Signature.sentences_ofSentences]
      rfl
    · rw [Builtin.noDomains,sigEq,Signature.sentences_ofSentences]
      rfl
    · decide +kernel
  have clear : Exec.inconsistent? req.signature = none := by
    rw [Exec.inconsistent?,Signature.axioms,sigEq,Signature.sentences_ofSentences]
    rfl
  rw [ModelCheck.deployed,clear]
  simp only [ok, ↓reduceIte]

theorem stationary_nonvacuous (priority : Choice → Formula → Option Nat) :
    ∃ x y, SourceRequest body "KAYO-SPEC" initial strictReadings x ∧ P1.Answerable y ∧
      (RuleAliases.written body x).meaning = some y ∧
      Writable { y with evalMode := .cbv } [valList (encodeList toKore trace)] ∧
      P2 (Structural.deployed priority) { y with evalMode := .cbv } [valList (encodeList toKore trace)] ∧
      P3 (Structural.deployed priority) { y with evalMode := .cbv } := by
  apply verified_stationary_nonvacuous priority (closed priority)
    ⟨req, req, readOK, ModelCheck.assessDeployed priority req⟩
  change (ModelCheck.assessDeployed priority req).map _ = _
  unfold ModelCheck.assessDeployed
  split
  next h => cases positive.symm.trans h
  · rfl
  next h => cases positive.symm.trans h

#print axioms stationary_nonvacuous

end KayoBridge.Examples.Stationary
