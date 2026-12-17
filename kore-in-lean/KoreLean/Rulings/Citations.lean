import KoreLean.Rulings.Empty

namespace KoreLean.Rulings

/-- Entries that state a no model beside t840. An entry names the
    construct it rules on. Whether a text has a model is a separate fact. -/
inductive Entry where
  | hookResult
  | partialList
  | collectionValues
  | writtenFacts
  | constructorAlone
  | finiteTerms
  | injectiveAlone
  | injectiveFunction
  | rangeElement
  | severalOwise
  | totalFunction
  | hookValues
  | carrierBound
  | unitLaw
  | parametricVariant
  | algebraicLaws
  | overloadUncovered
  | setOverlap
  | hookAttribute
  | wordCarrier
  | castApart
  | coherence
  | membership
  | connectives
  | oneResult
  | successors
  | next
  | noSubsortPair
  deriving Inhabited, Repr, DecidableEq

namespace Entry

def id : Entry → String
  | .hookResult => "kk:t207-hook-result-sort"
  | .partialList => "kk:t356-list-off-range"
  | .collectionValues => "kk:t34-collection-values"
  | .writtenFacts => "kk:t836-written-facts-no-denotation"
  | .injectiveAlone => Point.injectivity.entry
  | .injectiveFunction => Point.injectiveFunction.entry
  | .rangeElement => Point.rangeElement.entry
  | .constructorAlone => "kk:t396-ctor-attribute-alone"
  | .finiteTerms => "kk:t710-ctor-terms-finite"
  | .severalOwise => "kk:t210-eq-several-owise"
  | .totalFunction => "kk:t465-total-with-function"
  | .hookValues => "kk:t340-hook-eq-values"
  | .carrierBound => "kk:t842-carrier-bound-nomodel"
  | .unitLaw => "kk:t100-ctor-unit"
  | .parametricVariant => "kk:t833-erratum-parametric-variant"
  | .algebraicLaws => "kk:t406-ctor-algebraic-attribute"
  | .overloadUncovered => "kk:t407-overload-uncovered"
  | .setOverlap => "kk:t35-set-concat-overlap"
  | .hookAttribute => "kk:t405-hook-attribute"
  | .wordCarrier => "kk:t810-mint-carrier"
  | .castApart => "kk:t401-inj-ctor-distinct"
  | .coherence => "kk:t399-inj-coherence-convention"
  | .membership => "kk:t746-definedness-equality-membership"
  | .connectives => "kk:t745-propositional-connectives-quantifiers"
  | .oneResult => "kk:t244-eq-many-valued-no-functional"
  | .successors => "kk:t02-step-successors"
  | .next => "kk:t421-next-control"
  | .noSubsortPair => "kk:t413-inj-no-subsort-pair"

def injectivity (d : SymbolDecl) : Entry :=
  let p := injectivePoint d
  if p == Point.injectiveFunction then .injectiveFunction
  else if p == Point.rangeElement then .rangeElement
  else .injectiveAlone

def owise (f : Formula) : Bool := asserted f && hasAttr f.attrs "owise"

/-- No sort parameter of the sentence occurs in its pattern. -/
def unusedParameters (f : Formula) : Bool :=
  !f.params.isEmpty && f.body.instantiate (fun _ => .app "" []) == f.body

def variant (f : Formula) : Bool :=
  asserted f && unusedParameters f && hasAttr f.attrs "constructor"

def algebraic (attrs : Attrs) : Bool :=
  ["assoc", "comm", "idem"].any (bare attrs)

def overloaded (attrs : Attrs) : Bool :=
  hasAttr attrs "overload" || hasOverload attrs

def universal (f : Formula) : Bool :=
  asserted f && match f.body with
    | .bind .all .. => true
    | _ => false

/-- The construct occurs in the text. A sentence counts only if it enters
    the theory as an assertion, and a declaration only by its own marks. -/
def bears (sig : Signature) : Entry → Bool
  | .hookResult => sig.declarations.any fun d =>
    bare d.attrs "function" && bare d.attrs "total" && !(Builtin.hookStrings d.attrs).isEmpty
  | .partialList => sig.declarations.any fun d => (Builtin.hookStrings d.attrs).contains "LIST.make"
  | .collectionValues => sig.sentences.any fun
    | .sortDecl d => (Builtin.hookStrings d.attrs).any (["LIST.List","SET.Set","MAP.Map"].contains ·)
    | _ => false
  | .writtenFacts =>
    sig.axioms.any asserted || sig.declarations.any fun d => bare d.attrs "functional"
  | e@.injectiveAlone | e@.injectiveFunction | e@.rangeElement =>
    sig.declarations.any fun d => bare d.attrs "injective" && injectivity d == e
  | .constructorAlone | .finiteTerms => sig.declarations.any fun d => bare d.attrs "constructor"
  | .severalOwise => 2 ≤ (sig.axioms.filter owise).length
  | .totalFunction =>
    sig.declarations.any fun d => bare d.attrs "total" && hasAttr d.attrs "function"
  | .hookValues =>
    sig.axioms.any asserted && sig.declarations.any fun d => hookForm d.attrs
  | .carrierBound => sig.axioms.any fun f => asserted f && !f.body.every fun
    | .bind .all .. => false
    | _ => true
  | .unitLaw => sig.declarations.any fun d => hasUnit d.attrs
  | .parametricVariant => sig.axioms.any variant
  | .algebraicLaws => sig.declarations.any fun d => algebraic d.attrs
  | .overloadUncovered =>
    sig.axioms.any (fun f => overloaded f.conventions) || sig.declarations.any fun d => overloaded d.attrs
  | .setOverlap => sig.declarations.any fun d => Builtin.hookStrings d.attrs == ["SET.concat"]
  | .hookAttribute => sig.sentences.any fun
    | .sortDecl d => hookForm d.attrs
    | .symbol d => hookForm d.attrs
    | _ => false
  | .wordCarrier => sig.sentences.any fun
    | .sortDecl d => (Builtin.hookStrings d.attrs).contains "MINT.MInt"
    | _ => false
  | .castApart => sig.axioms.any fun f => hasAttr f.conventions "subsort"
  | .coherence => uniqueInjection sig && sig.axioms.any fun f => !(subPairs f).isEmpty
  | .membership => sig.axioms.any fun f => asserted f && !f.body.every fun
    | .cmp .mem .. => false
    | _ => true
  | .connectives => sig.axioms.any fun f => asserted f && !f.body.every fun
    | .bin .disj .. | .bind .ex .. => false
    | _ => true
  | .oneResult => sig.declarations.any fun d => hasAttr d.attrs "function"
  | .successors => sig.axioms.any fun f => !f.body.every fun | .un .next .. => false | _ => true
  | .next => sig.axioms.any fun f => !f.body.every fun | .un .next .. => false | _ => true
  | .noSubsortPair => sig.declarations.any fun d => hasAttr d.attrs "sortInjection"

end Entry

def Bears (x : Request) (id : String) : Prop :=
  ∃ e : Entry, e.id = id ∧ e.bears x.signature = true

/-- Order and repetition carry no meaning in a citation set. -/
def reasons? (es : List Entry) : Option Reasons :=
  match es.map Entry.id with
  | [] => none
  | a :: rest => some ⟨a, rest⟩

theorem reasons_bear {x : Request} {es : List Entry} {r : Reasons}
    (made : reasons? es = some r) (all : es.all (Entry.bears x.signature) = true) :
    ∀ id ∈ r.entries, Bears x id := by
  intro id mem
  unfold reasons? at made
  cases names : es.map Entry.id with
  | nil => simp [names] at made
  | cons a rest =>
    simp only [names, Option.some.injEq] at made
    subst r
    have listed : id ∈ es.map Entry.id := by rw [names]; exact mem
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp listed
    exact ⟨e, rfl, List.all_eq_true.mp all e he⟩

end KoreLean.Rulings
