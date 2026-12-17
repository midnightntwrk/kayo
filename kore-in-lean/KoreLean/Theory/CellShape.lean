import KoreLean.Theory.Attributes

/-! stage1-kore-in-k-freeze, t405 [ruling.kore] §§2, 3, 5.
    This identifies the cell collection sort and its instance sort.
    Identifying a List does not assert any graph or generation laws for it. -/

namespace KoreLean.CellCollection

def scopeEntry : String := "kk:t405-hook-attribute"

def item : KSort := .app "SortKItem" []

def hook (name : String) : Pat := .app ⟨"hook", []⟩ [.lit name]

def element (name : String) : Pat := .app ⟨"element", []⟩ [.app ⟨name, []⟩ []]

/-- The library profiles are disjoint from this reader even if a text
    marks a symbol of result SortKItem with cell{}(). -/
def profile (attrs : Attrs) (cell : SymbolDecl) : List KSort → Bool
  | [v] =>
    (attrs.contains (hook "SET.Set") || attrs.contains (hook "LIST.List")) &&
    v == cell.result && v != item
  | [k, v] =>
    attrs.contains (hook "MAP.Map") && v == cell.result && cell.args.head? == some k &&
    (k != item || v != item)
  | _ => false

/-- Use the written declaration named by the sort's element attribute.
    Inferring one from a symbol hook can give an unrelated declaration
    the power to remove a written sentence. -/
def recognizes (sorts : List SortDecl) (symbols : List SymbolDecl) (c y : KSort) : Bool :=
  sorts.any fun d =>
    d.params.isEmpty && y == KSort.app d.name [] &&
    (symbols.any fun outer => outer.args == [y] && bare outer.attrs "cell") &&
    symbols.any fun e =>
      e.result == y && e.params.isEmpty && d.attrs.contains (element e.name) &&
      symbols.any fun cell =>
        cell.result == c && bare cell.attrs "cell" && profile d.attrs cell e.args

def Profile (attrs : Attrs) (cell : SymbolDecl) (args : List KSort) : Prop :=
  ((hook "SET.Set" ∈ attrs ∨ hook "LIST.List" ∈ attrs) ∧
    args = [cell.result] ∧ cell.result ≠ item) ∨
  (hook "MAP.Map" ∈ attrs ∧ ∃ k, args = [k, cell.result] ∧
    cell.args.head? = some k ∧ (k ≠ item ∨ cell.result ≠ item))

def Scoped (sorts : List SortDecl) (symbols : List SymbolDecl) (c y : KSort) : Prop :=
  ∃ d ∈ sorts, d.params = [] ∧ y = .app d.name [] ∧
    (∃ outer ∈ symbols, outer.args = [y] ∧ bare outer.attrs "cell" = true) ∧
    ∃ e ∈ symbols, e.result = y ∧ e.params = [] ∧ element e.name ∈ d.attrs ∧
      ∃ cell ∈ symbols, cell.result = c ∧ bare cell.attrs "cell" = true ∧
        Profile d.attrs cell e.args

theorem profile_iff (attrs : Attrs) (cell : SymbolDecl) (args : List KSort) :
    profile attrs cell args = true ↔ Profile attrs cell args := by
  cases args with
  | nil => simp [profile, Profile]
  | cons a args =>
    cases args with
    | nil =>
      by_cases eq : a = cell.result <;> simp [profile, Profile, eq]
    | cons b args =>
      cases args with
      | nil =>
        by_cases eq : b = cell.result <;> simp [profile, Profile, eq, and_assoc]
      | cons _ _ => simp [profile, Profile]

theorem recognizes_iff (sorts : List SortDecl) (symbols : List SymbolDecl) (c y : KSort) :
    recognizes sorts symbols c y = true ↔ Scoped sorts symbols c y := by
  simp only [recognizes, Scoped, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.isEmpty_iff, List.contains_iff_mem, profile_iff, and_assoc]

end KoreLean.CellCollection

namespace KoreLean.CellErratum

def entry : String := "kk:t446-cell-collection-nojunk-erratum"

structure Witness where
  variableName : String
  cell : KSort
  collection : KSort
  injectionName : String
  deriving Repr, Inhabited

namespace Witness

def x (w : Witness) : Var := ⟨w.variableName, w.cell, false⟩
def head (w : Witness) : Head := ⟨w.injectionName, [w.cell, w.collection]⟩

/-- t446 §1. One existential, followed by bottom. The element variable's
    spelling is free to vary but the sole argument must be that variable. -/
def body (w : Witness) : Pat :=
  .bin .disj w.collection
    (.bind .ex w.collection w.x (.app w.head [.var w.x])) (.bot w.collection)

def allowed (w : Witness) (sorts : List SortDecl) (symbols : List SymbolDecl) : Bool :=
  (symbols.any fun d =>
    d.name == w.injectionName && KoreLean.bare d.attrs "sortInjection" &&
      d.params.length == 2 && decide (d.operation w.head.sorts = ⟨w.head, [w.cell], w.collection⟩)) &&
  CellCollection.recognizes sorts symbols w.cell w.collection

def Allowed (w : Witness) (sorts : List SortDecl) (symbols : List SymbolDecl) : Prop :=
  (∃ d ∈ symbols, d.name = w.injectionName ∧ KoreLean.bare d.attrs "sortInjection" = true ∧
    d.params.length = 2 ∧ d.operation w.head.sorts = ⟨w.head, [w.cell], w.collection⟩) ∧
  CellCollection.Scoped sorts symbols w.cell w.collection

theorem allowed_iff (w : Witness) (sorts : List SortDecl) (symbols : List SymbolDecl) :
    w.allowed sorts symbols = true ↔ w.Allowed sorts symbols := by
  simp only [allowed, Allowed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, CellCollection.recognizes_iff, and_assoc]

end Witness

/-- Extract the variable and names, then compare the reconstructed
    pattern in full. This keeps the shape test and its statement in sync. -/
private def candidate? : Pat → Option Witness
  | .bin .disj y (.bind .ex _ x (.app h _)) _ => some ⟨x.name, x.ty, y, h.name⟩
  | _ => none

def direct? (sorts : List SortDecl) (symbols : List SymbolDecl)
    (params : List String) (body : Pat) : Option Witness :=
  match candidate? body with
  | none => none
  | some w =>
    if params.isEmpty && body == w.body && w.allowed sorts symbols then some w else none

theorem direct_iff (sorts : List SortDecl) (symbols : List SymbolDecl)
    (params : List String) (body : Pat) (w : Witness) :
    direct? sorts symbols params body = some w ↔
      params = [] ∧ body = w.body ∧ w.Allowed sorts symbols := by
  constructor
  · intro h
    unfold direct? at h
    cases shape : candidate? body with
    | none => rw [shape] at h; contradiction
    | some v =>
      simp only [shape] at h
      split at h
      · rename_i ok
        have eq : v = w := Option.some.inj h
        subst v
        simpa only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Witness.allowed_iff,
          and_assoc] using ok
      · contradiction
  · rintro ⟨rfl, rfl, allowed⟩
    have shape : candidate? w.body = some w := rfl
    simp [direct?, shape, (Witness.allowed_iff w sorts symbols).mpr allowed]

end KoreLean.CellErratum
