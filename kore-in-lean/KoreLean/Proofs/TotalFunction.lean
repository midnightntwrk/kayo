import KoreLean.Proofs.Generated.PlainRuntime
import KoreLean.Proofs.Cardinality
import KoreLean.Registry.Witness

/-! A live t465 regression under the runtime standard. The same well-formed
    request with the total marker removed admits a partial interpretation. -/

namespace KoreLean.Cardinality.TotalFunction

def s : KSort := .app "S" []
def g (full : Bool) : SymbolDecl := ⟨"g", [], [s], s, false,
  .app ⟨"function", []⟩ [] :: if full then [.app ⟨"total", []⟩ []] else []⟩
def op := (g true).operation []
def ss (full : Bool) : List Sentence := [.sortDecl ⟨"S", [], false, []⟩, .symbol (g full)]
def request (full : Bool) : Request := ⟨⟨[], [⟨"M", ss full, []⟩]⟩,
  "M", .app op.head [.top s], [],[], .auto⟩

variable (full : Bool)

private theorem sigEq : (request full).signature = { Signature.ofSentences (ss full) with
    writtenStart := some (request full).start, predicateRequires := none, writtenCensus := [] } := by
  simp [request, Request.signature, Signature.ofModule, Definition.scope, KModule.imports, ss, selected]

theorem decls : (request full).signature.declarations = [g full] := by
  rw [Signature.declarations, sigEq, Signature.sentences_ofSentences] <;> rfl

theorem clear : unopposed (request full).signature = true := by
  rw [unopposed, sigEq, Signature.sentences_ofSentences]
  cases full <;> rfl

theorem noDomains : Builtin.noDomains (request full).signature = true := by
  rw [Builtin.noDomains, sigEq, Signature.sentences_ofSentences] <;> rfl

theorem noAxioms : (request full).signature.axioms = [] := by
  rw [Signature.axioms, sigEq, Signature.sentences_ofSentences] <;> rfl

private theorem start_ok {sig : Signature} (sorts : sig.sortOK [] s = true)
    (profile : sig.profile? op.head = some ([s],s)) :
    P1.patternOK sig [] (.app op.head [.top s]) = true := by
  rw [P1.patternOK, Bool.and_eq_true, Bool.and_eq_true, Pat.every_app_iff]
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · simp only [P1.nodeOK, profile] <;> rfl
  · intro p hp
    rw [List.mem_singleton] at hp
    subst p
    change (sig.sortOK [] s && true && true && true) = true
    rw [sorts] <;> rfl
  · rw [Signature.result?, profile] <;> rfl

theorem valid : P1.Answerable (request full) := by
  have sorts : (request full).signature.sortOK [] s = true := by
    simp only [Signature.sortOK, s, KSort.fold, sigEq, Signature.lookup_sort] <;> rfl
  have profile : (request full).signature.profile? op.head = some ([s],s) := by
    rw [Signature.profile?, sigEq, Signature.lookup_symbol] <;> rfl
  refine ⟨⟨by simp [request], (P1.uniqueNames_iff _).mpr ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨by change ["M"].Nodup; decide, by change ["S","g"].Nodup; decide,
      by simp [request, ss, Sentence.params, g]⟩
  · simp [request, ss] <;> exact ⟨rfl, rfl⟩
  · simp [request, ss, P1.Across, P1.declSorts, g,
      Signature.ofModule, Definition.scope, KModule.imports]
    simp only [Signature.sortOK, s, KSort.fold, Signature.lookup_sort] <;> rfl
  · simp [request, ss, P1.Across, P1.patterns]
  · simp [request, ss, P1.Across, P1.patterns]
  · simp [request, ss, P1.Across, P1.aliasBodyOK]
  · simp [request, ss, P1.Across, P1.aliasOK, P1.aliasOKWith]
  · have start : P1.patternOK (request full).signature [] (request full).start = true :=
      start_ok sorts profile
    have empty : (request full).readings = [] := rfl
    simp [P1.Passes, P1.requestChecks, noAxioms, start, P1.terminating, P1.PriorityPair.differs, selected, empty,
      P1.domainOK]
    exact ⟨_, .head _, rfl⟩

theorem declared : Declared (request full).signature (g full) op := by
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [decls]
  exact .head _

/-- Recognition is independent of the host, and uses no default assignment. -/
theorem recognized (host : Builtin.Host) :
    (Exec.Context.make (request full) host).functional op.head = full := by
  have found : (Exec.Context.make (request full) host).info.plain[op.head.name]? = some (g full) := by
    have proj (x : Request) (h : Builtin.Host) (n : String) :
        (Exec.Context.make x h).info.plain[n]? = (Exec.declarationIndex x.signature)[n]? := rfl
    rw [proj]
    rw [Exec.declarationIndex, decls, List.foldl_cons, List.foldl_nil, Std.HashMap.getElem?_insert]
    rfl
  have none : (Exec.Context.make (request full) host).info.functions = .ofList [] := by
    simp [Exec.Context.make, Exec.facts, Exec.factBodies_eq, noAxioms]
  simp only [Exec.Context.functional, Exec.Context.otherFunctional, Exec.Context.paired, Exec.Context.marked, Exec.Context.uniqueOutput, found, none, Std.HashSet.contains_ofList]
  cases full <;> rfl

def model : Model where
  Val := Unit
  carrier := fun _ _ => True
  rel := fun _ _ _ => full = true
  token := fun _ _ _ => False
  step := fun _ _ _ => False

private theorem onlyG {d : SymbolDecl} {f : Operation}
    (decl : Declared (request full).signature d f) : d = g full := by
  have mem := decl.1
  rwa [decls, List.mem_singleton] at mem

private theorem noCtor {f : Operation} (ctor : isConstructor (request full).signature f) : False := by
  obtain ⟨_, decl, mark⟩ := ctor
  rw [onlyG full decl] at mark
  cases full <;> exact Bool.false_ne_true mark

private theorem attributes (c : Choice) :
    AttributeLaws (request full).signature c (model full) where
  presentation := Presentation.of_clear (clear full)
  algebraic := Rulings.Algebra.of_clear (clear full)
  functionBoundAt := fun _ _ _ _ _ _ y z _ _ => Subsingleton.elim (α := Unit) y z
  totalBound := by
    intro d f decl mark _ _ _
    rw [onlyG full decl] at mark
    cases full
    · exact False.elim (Bool.false_ne_true mark)
    · exact ⟨(), rfl⟩
  ctorTotal := by
    intro d f decl mark
    rw [onlyG full decl] at mark
    exact False.elim (Bool.false_ne_true mark)
  ctorCount := by
    intro d f decl mark
    rw [onlyG full decl] at mark
    exact False.elim (Bool.false_ne_true mark)
  functional := by
    intro d f decl mark
    rw [onlyG full decl] at mark
    cases full <;> exact False.elim (Bool.false_ne_true mark)
  uniqueOutput := by
    intro d f decl mark
    rw [onlyG full decl] at mark
    cases full <;> exact False.elim (Bool.false_ne_true mark)
  injective := by
    intro d f decl mark
    rw [onlyG full decl] at mark
    cases full <;> exact False.elim (Bool.false_ne_true mark)
  constructorTotal := fun _ _ ctor => False.elim (noCtor full ctor.raw)
  monoAt := fun _ ctor => False.elim (noCtor full ctor.raw)
  apartAt := fun _ _ site =>
    False.elim (noCtor full (constructor_of_flat (fun _ _ => unopposed_no_below (clear full)) site))
  cover := fun _ ctor => False.elim (noCtor full ctor.raw)
  finite := fun _ ctor => False.elim (noCtor full ctor.raw)

def standard := Backend.runtime.registryStandard Registry.parameters (fun _ _ => none)

theorem realizes : ∃ w : Frame, w.Realizes standard (request full) ∧ w.M = model full := by
  obtain ⟨c, allowed⟩ := Registry.admits
  have none : (request full).signature.rules = [] := by rw [Signature.rules, noAxioms] <;> rfl
  refine ⟨⟨standard, (request full).signature, c, model full, fun _ => 50⟩,
    ⟨rfl, rfl, fun _ _ h => False.elim (List.not_mem_nil h), allowed, ?_, ?_, fun _ _ _ h => False.elim h⟩, rfl⟩
  · change ModelsText standard (request full).signature c (fun _ => 50) (model full)
    exact {
      sorted := ⟨fun _ _ => ⟨(), trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial, fun _ _ _ h => False.elim h⟩
      attributes := attributes full c
      sentences := by
        intro _ mem
        rw [noAxioms] at mem
        exact False.elim (List.not_mem_nil mem)
      aliases := fun d l r mem => False.elim (unopposed_no_alias (clear full) d l r mem)
      injections := Builtin.injections_of_clear (clear full) _
      units := Units.of_clear (clear full)
      builtin := Backend.runtime_preserves.hooks (x := request full)
        (valid full).1 (clear full) (noDomains full) c _
      extra := trivial }
  · intro _ rule _ _ _ _ matched
    have mem : rule ∈ (request full).signature.rules := matched.1
    rw [none] at mem
    exact False.elim (List.not_mem_nil mem)

theorem corrected :
    P3 standard (request true) ∧
      ∀ w : Frame, w.Realizes standard (request true) → OneValue w.M op := by
  constructor
  · obtain ⟨w, hw, _⟩ := realizes true
    exact ⟨w.M, w.choice, w.unstated, hw.2.2.1, by rw [← hw.1, ← hw.2.1]; exact hw.2.2.2⟩
  · intro w hw
    have laws := hw.2.2.2.text.attributes
    rw [hw.2.1] at laws
    exact paired laws (declared true) rfl rfl

theorem partial_allowed :
    ∃ w : Frame, w.Realizes standard (request false) ∧ ¬ w.M.Total op := by
  obtain ⟨w, hw, same⟩ := realizes false
  refine ⟨w, hw, ?_⟩
  rw [same]
  intro total
  obtain ⟨_, h⟩ := total [()] ⟨trivial, trivial⟩
  exact Bool.false_ne_true h

end KoreLean.Cardinality.TotalFunction
