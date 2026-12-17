import KoreLean.Proofs.CellIndex
import KoreLean.Proofs.Scope.Lookup

/-! A selected SET cell signature. The axiom's constructor mark has no
    influence on t446, and its removal leaves the index without a cover. -/

namespace KoreLean.CellErratum.Example

def cell : KSort := .app "Cell" []
def bag : KSort := .app "Cells" []
def wrapper : KSort := .app "Wrapper" []
def marker : Pat := .app ⟨"cell", []⟩ []

def cells : SortDecl := ⟨"Cells", [], true,
  [CellCollection.hook "SET.Set", CellCollection.element "elementOf"]⟩
def inj : SymbolDecl := ⟨"inj", ["A", "B"], [.var "A"], .var "B", false,
  [.app ⟨"sortInjection", []⟩ []]⟩
def inner : SymbolDecl := ⟨"leaf", [], [], cell, false, [marker]⟩
def outer : SymbolDecl := ⟨"wrap", [], [bag], wrapper, false, [marker]⟩
def elem : SymbolDecl := ⟨"elementOf", [], [cell], bag, true,
  [CellCollection.hook "SET.element"]⟩

def w : Witness := ⟨"V", cell, bag, "inj"⟩
def attrs : Attrs := [.app ⟨"constructor", []⟩ []]
def ax : Formula := ⟨[], w.body, attrs⟩
def sentences : List Sentence :=
  [.sortDecl ⟨"Cell", [], false, []⟩, .sortDecl cells, .sortDecl ⟨"Wrapper", [], false, []⟩,
   .symbol inj, .symbol inner, .symbol outer, .symbol elem, .ax ax]
def sig := Signature.ofSentences sentences

theorem allowed : w.Allowed (plan sig).sorts sig.declarations := by
  simp only [plan, Signature.declarations, sig, Signature.sentences_ofSentences]
  change w.Allowed [⟨"Cell", [], false, []⟩, cells, ⟨"Wrapper", [], false, []⟩]
    [inj, inner, outer, elem]
  refine ⟨⟨inj, .head _, rfl, by decide, rfl, by decide⟩,
    cells, .tail _ (.head _), rfl, rfl,
    ⟨outer, .tail _ (.tail _ (.head _)), rfl, by decide⟩,
    elem, .tail _ (.tail _ (.tail _ (.head _))), rfl, rfl, .tail _ (.head _),
    inner, .tail _ (.head _), rfl, by decide, ?_⟩
  exact .inl ⟨.inl (.head _), rfl, by decide⟩

theorem comparison (rs : Readings) :
    Exec.writtenCover? ax.body = some (bag, [w.head]) ∧
    (Exec.facts sig rs).covers = [] ∧ Except.ok (receipt ax w) ∈ audit sig := by
  have plain : (plan sig).aliases = [] := by
    simp only [plan, sig, Signature.sentences_ofSentences] <;> rfl
  have source : sig.axioms = [ax] := by
    rw [Signature.axioms, sig, Signature.sentences_ofSentences] <;> rfl
  exact ⟨w.raw_cover rfl rfl, w.sole_cover rs plain allowed attrs source⟩

end KoreLean.CellErratum.Example
