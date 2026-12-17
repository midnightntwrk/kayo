import KoreLean.Signature

namespace KoreLean.Signature

private def push (sig : Signature) (s : Sentence) : Signature :=
  match s with
  | .sortDecl d => {sig with sorts := sig.sorts.insert d.name d}
  | .symbol d | .aliasDecl d .. => {sig with symbols := sig.symbols.insert d.name d}
  | _ => sig

private theorem sentences_fold (ss : List Sentence) (sig : Signature) :
    (ss.foldl push sig).sentences = sig.sentences := by
  induction ss generalizing sig with
  | nil => rfl
  | cons s ss ih =>
    rw [List.foldl_cons, ih]
    cases s <;> rfl

theorem sentences_ofSentences (ss : List Sentence) : (ofSentences ss).sentences = ss :=
  sentences_fold ss ⟨ss, {}, {}, none, none, [], index ss⟩

/-- The certified index is uniquely determined by the sentences. -/
@[simp] theorem catalog_heq (x y : Signature) (same : x.sentences = y.sentences) :
    HEq x.catalog y.catalog := by
  have aux : ∀ {a b} (u : Index a) (v : Index b), a = b → HEq u v := by
    rintro a _ u v rfl
    exact heq_of_eq (Subtype.ext (u.property.trans v.property.symm))
  exact aux _ _ same

theorem mem_declarations {sig : Signature} {d : SymbolDecl} :
    d ∈ sig.declarations ↔ Sentence.symbol d ∈ sig.sentences := by
  rw [declarations, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, found⟩
    cases s with
    | symbol e =>
      have eq : e = d := Option.some.inj found
      subst e
      exact hs
    | _ => contradiction
  · exact fun h => ⟨_, h, rfl⟩

theorem mem_axioms {sig : Signature} {f : Formula} :
    f ∈ sig.axioms ↔ Sentence.ax f ∈ sig.sentences := by
  rw [axioms, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, found⟩
    cases s with
    | ax g =>
      have eq : g = f := Option.some.inj found
      subst g
      exact hs
    | _ => contradiction
  · exact fun h => ⟨_, h, rfl⟩

/-- A lookup reads the last matching declaration in source order.
    This statement already holds before checking for duplicate names. -/
private theorem read_fold {α : Type} (get : Signature → Option α)
    (pick : Sentence → Option α)
    (update : ∀ sig s, get (push sig s) = (pick s).or (get sig))
    (ss : List Sentence) (sig : Signature) :
    get (ss.foldl push sig) = (ss.reverse.findSome? pick).or (get sig) := by
  induction ss generalizing sig with
  | nil => rfl
  | cons s ss ih =>
    have one : [s].findSome? pick = pick s := by
      cases h : pick s <;> simp [h]
    rw [List.foldl_cons, ih, update, List.reverse_cons, List.findSome?_append, one, Option.or_assoc]

def pickSort (n : String) : Sentence → Option SortDecl
  | .sortDecl d => if d.name == n then some d else none
  | _ => none

def pickSymbol (n : String) : Sentence → Option SymbolDecl
  | .symbol d | .aliasDecl d .. => if d.name == n then some d else none
  | _ => none

theorem lookup_sort (ss : List Sentence) (n : String) :
    (ofSentences ss).sorts[n]? = ss.reverse.findSome? (pickSort n) := by
  have update : ∀ sig s, (push sig s).sorts[n]? = (pickSort n s).or sig.sorts[n]? := by
    intro sig s
    cases s <;> simp only [push, pickSort, Std.HashMap.getElem?_insert, Option.none_or]
    split <;> rfl
  have h := read_fold (fun sig => sig.sorts[n]?) (pickSort n) update ss ⟨ss, {}, {}, none, none, [], index ss⟩
  rw [Std.HashMap.getElem?_empty, Option.or_none] at h
  exact h

theorem lookup_symbol (ss : List Sentence) (n : String) :
    (ofSentences ss).symbols[n]? = ss.reverse.findSome? (pickSymbol n) := by
  have update : ∀ sig s, (push sig s).symbols[n]? = (pickSymbol n s).or sig.symbols[n]? := by
    intro sig s
    cases s <;> simp only [push, pickSymbol, Std.HashMap.getElem?_insert, Option.none_or] <;>
      split <;> rfl
  have h := read_fold (fun sig => sig.symbols[n]?) (pickSymbol n) update ss ⟨ss, {}, {}, none, none, [], index ss⟩
  rw [Std.HashMap.getElem?_empty, Option.or_none] at h
  exact h

theorem pickSort_iff {s : Sentence} {n : String} {d : SortDecl} :
    pickSort n s = some d ↔ s = .sortDecl d ∧ d.name = n := by
  constructor
  · intro h
    cases s with
    | sortDecl e =>
      rw [pickSort] at h
      split at h
      · rename_i name
        have eq : e = d := Option.some.inj h
        subst e
        exact ⟨rfl, eq_of_beq name⟩
      · contradiction
    | _ => contradiction
  · rintro ⟨rfl, name⟩
    simp [pickSort, name]

theorem pickSymbol_iff {s : Sentence} {n : String} {d : SymbolDecl} :
    pickSymbol n s = some d ↔ (s = .symbol d ∨ ∃ l r, s = .aliasDecl d l r) ∧ d.name = n := by
  constructor
  · intro h
    cases s with
    | symbol e =>
      rw [pickSymbol] at h
      split at h
      · rename_i name
        have eq : e = d := Option.some.inj h
        subst e
        exact ⟨.inl rfl, eq_of_beq name⟩
      · contradiction
    | aliasDecl e l r =>
      rw [pickSymbol] at h
      split at h
      · rename_i name
        have eq : e = d := Option.some.inj h
        subst e
        exact ⟨.inr ⟨l, r, rfl⟩, eq_of_beq name⟩
      · contradiction
    | _ => contradiction
  · rintro ⟨kind, name⟩
    rcases kind with rfl | ⟨l, r, rfl⟩ <;> simp [pickSymbol, name]

theorem sort_origin {ss : List Sentence} {n : String} {d : SortDecl}
    (h : (ofSentences ss).sorts[n]? = some d) : Sentence.sortDecl d ∈ ss ∧ d.name = n := by
  rw [lookup_sort] at h
  obtain ⟨s, hs, chosen⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨rfl, name⟩ := pickSort_iff.mp chosen
  exact ⟨List.mem_reverse.mp hs, name⟩

theorem symbol_origin {ss : List Sentence} {n : String} {d : SymbolDecl}
    (h : (ofSentences ss).symbols[n]? = some d) :
    (Sentence.symbol d ∈ ss ∨ ∃ l r, Sentence.aliasDecl d l r ∈ ss) ∧ d.name = n := by
  rw [lookup_symbol] at h
  obtain ⟨s, hs, chosen⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨kind, name⟩ := pickSymbol_iff.mp chosen
  refine ⟨?_, name⟩
  rcases kind with rfl | ⟨l, r, rfl⟩
  · exact .inl (List.mem_reverse.mp hs)
  · exact .inr ⟨l, r, List.mem_reverse.mp hs⟩

end KoreLean.Signature
