import KoreLean.Proofs.Scope.Reachability
import KoreLean.Proofs.Scope.Lookup

namespace KoreLean

/-- Visibility depends only on the import graph and the source sentences. -/
def Definition.Visible (d : Definition) (root : String) (s : Sentence) : Prop :=
  ∃ m ∈ d.modules, d.Reaches root m.name ∧ s ∈ m.sentences

theorem Definition.Visible.lift {d : Definition} {x y : String} {s : Sentence}
    (path : d.Reaches x y) (h : d.Visible y s) : d.Visible x s := by
  obtain ⟨m, hm, rest, hs⟩ := h
  exact ⟨m, hm, path.trans rest, hs⟩

theorem Definition.visible_iff {d : Definition} (names : P1.Distinct d)
    (order : P1.InOrder [] d.modules) {root : String} {s : Sentence} :
    s ∈ (d.scope root).flatMap KModule.sentences ↔ d.Visible root s := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hs⟩
    obtain ⟨text, path⟩ := Definition.scope_sound hm
    exact ⟨m, text, path, hs⟩
  · rintro ⟨m, hm, path, hs⟩
    exact ⟨m, (Definition.mem_scope_iff order names.modules).mpr ⟨hm, path⟩, hs⟩

private theorem named_unique {ss : List Sentence} (nd : (ss.filterMap Sentence.name?).Nodup)
    {s t : Sentence} (hs : s ∈ ss) (ht : t ∈ ss) {n : String}
    (a : s.name? = some n) (b : t.name? = some n) : s = t := by
  induction ss with
  | nil => exact False.elim (List.not_mem_nil hs)
  | cons u us ih =>
    have tail : (us.filterMap Sentence.name?).Nodup := by
      cases h : u.name? with
      | none => rwa [List.filterMap_cons_none h] at nd
      | some k =>
        rw [List.filterMap_cons_some h, List.nodup_cons] at nd
        exact nd.2
    have fresh : u.name? = some n → n ∉ us.filterMap Sentence.name? := by
      intro h
      rw [List.filterMap_cons_some h, List.nodup_cons] at nd
      exact nd.1
    rcases List.mem_cons.mp hs with rfl | h
    · rcases List.mem_cons.mp ht with rfl | h
      · rfl
      · exact False.elim (fresh a (List.mem_filterMap.mpr ⟨_, h, b⟩))
    · rcases List.mem_cons.mp ht with rfl | h'
      · exact False.elim (fresh b (List.mem_filterMap.mpr ⟨_, h, a⟩))
      · exact ih tail h h'

theorem P1.Distinct.same_name {d : Definition} (names : P1.Distinct d) {x y : String}
    {s t : Sentence} (hs : d.Visible x s) (ht : d.Visible y t) {n : String}
    (a : s.name? = some n) (b : t.name? = some n) : s = t := by
  obtain ⟨m, hm, _, sm⟩ := hs
  obtain ⟨k, hk, _, tk⟩ := ht
  exact named_unique names.declarations (List.mem_flatMap.mpr ⟨m, hm, sm⟩)
    (List.mem_flatMap.mpr ⟨k, hk, tk⟩) a b

namespace Signature

/-- An extensional specification for the selected signature.
    Alias declarations contribute to the symbol index and remain distinguishable
    from ordinary symbol declarations in the visible sentence relation. -/
structure Presents (sig : Signature) (V : Sentence → Prop) : Prop where
  text : ∀ s, s ∈ sig.sentences ↔ V s
  sort : ∀ n d, sig.sorts[n]? = some d ↔ V (.sortDecl d) ∧ d.name = n
  symbol : ∀ n d, sig.symbols[n]? = some d ↔
    (V (.symbol d) ∨ ∃ l r, V (.aliasDecl d l r)) ∧ d.name = n

private theorem found {d : Definition} (names : P1.Distinct d) (order : P1.InOrder [] d.modules)
    {root n : String} {α : Type} (pick : Sentence → Option α)
    (key : ∀ t e, pick t = some e → t.name? = some n)
    {s : Sentence} {value : α} (h : d.Visible root s) (chosen : pick s = some value) :
    ((d.scope root).flatMap KModule.sentences).reverse.findSome? pick = some value := by
  cases eq : ((d.scope root).flatMap KModule.sentences).reverse.findSome? pick with
  | none =>
    have absent := List.findSome?_eq_none_iff.mp eq s
      (List.mem_reverse.mpr ((Definition.visible_iff names order).mpr h))
    rw [chosen] at absent
    contradiction
  | some e =>
    obtain ⟨t, mem, picked⟩ := List.exists_of_findSome?_eq_some eq
    have visible := (Definition.visible_iff names order).mp (List.mem_reverse.mp mem)
    have same := names.same_name visible h (key _ _ picked) (key _ _ chosen)
    subst t
    exact picked.symm.trans chosen

theorem presents_ofModule {d : Definition} (names : P1.Distinct d)
    (order : P1.InOrder [] d.modules) (root : String) :
    (ofModule d root).Presents (d.Visible root) := by
  have visible := fun s => Definition.visible_iff names order (root := root) (s := s)
  constructor
  · intro s
    rw [ofModule, sentences_ofSentences]
    exact visible s
  · intro n decl
    rw [ofModule]
    constructor
    · intro h
      obtain ⟨source, key⟩ := sort_origin h
      exact ⟨(visible _).mp source, key⟩
    · rintro ⟨source, key⟩
      rw [lookup_sort]
      refine found names order (pickSort n) (n := n) ?_ source (pickSort_iff.mpr ⟨rfl, key⟩)
      intro t e he
      obtain ⟨rfl, eq⟩ := pickSort_iff.mp he
      exact congrArg some eq
  · intro n decl
    rw [ofModule]
    constructor
    · intro h
      obtain ⟨source, key⟩ := symbol_origin h
      refine ⟨?_, key⟩
      rcases source with hs | ⟨l, r, hs⟩
      · exact .inl ((visible _).mp hs)
      · exact .inr ⟨l, r, (visible _).mp hs⟩
    · rintro ⟨source, key⟩
      rw [lookup_symbol]
      have named : ∀ t e, pickSymbol n t = some e → t.name? = some n := by
        intro t e he
        obtain ⟨kind, eq⟩ := pickSymbol_iff.mp he
        rcases kind with rfl | ⟨l, r, rfl⟩ <;> exact congrArg some eq
      rcases source with hs | ⟨l, r, hs⟩
      · exact found names order (pickSymbol n) named hs (pickSymbol_iff.mpr ⟨.inl rfl, key⟩)
      · exact found names order (pickSymbol n) named hs
          (pickSymbol_iff.mpr ⟨.inr ⟨l, r, rfl⟩, key⟩)

end Signature

theorem P1.Valid.presents {d : Definition} (h : P1.Valid d) (root : String) :
    (Signature.ofModule d root).Presents (d.Visible root) :=
  Signature.presents_ofModule ((P1.uniqueNames_iff _).mp h.2.1)
    ((P1.importsOK_iff _ _).mp h.2.2.2.1) root

theorem P1.Valid.requestPresents {d : Definition} (h : P1.Valid d) (x : Request)
    (eq : d = x.definition := by rfl) : x.signature.Presents (d.Visible x.root) := by
  subst d
  have pr := h.presents x.root
  exact ⟨pr.text,pr.sort,pr.symbol⟩

end KoreLean
