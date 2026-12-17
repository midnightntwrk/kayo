import KoreLean.Theory

/-! stage1-kore-in-k-freeze, t400 [ruling.kore] (1), (3), (4).
    The reader selects additional laws for a declaration. A one-value
    sentence in the text is independent of this selection. -/

namespace KoreLean.Cardinality

/-- The selector concerns a symbol sentence. Membership in declarations
    and instantiation at well-formed sorts are the job of Declared.
    KoreLean checks any function marker conservatively, including metadata
    with arguments. The remaining exclusions are bare marks. -/
def Selected (d : SymbolDecl) : Prop :=
  d.hooked = false ∧ d.result ≠ .app "SortK" [] ∧
  hasAttr d.attrs "function" = false ∧
  bare d.attrs "sortInjection" = false ∧ bare d.attrs "anywhere" = false ∧
  bare d.attrs "macro" = false ∧ bare d.attrs "macro-rec" = false ∧
  bare d.attrs "alias'Kywd'" = false ∧ bare d.attrs "alias-rec" = false

theorem selected_iff (d : SymbolDecl) : constructorTerm d = true ↔ Selected d := by
  simp only [constructorTerm, Selected, List.any_cons, List.any_nil, Bool.or_false,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, bne_iff_ne, and_assoc]

/-- The possible outputs at one tuple of elements. It includes
    existence and uniqueness at this tuple. It does not imply uniqueness
    for a set-valued argument pattern. -/
def OneValue (M : Model) (f : Operation) : Prop :=
  ∀ xs, M.TypedArgs f.args xs → ∃ y, ∀ z, M.rel f.head xs z ↔ z = y

theorem oneValue_iff {M : Model} {f : Operation} :
    OneValue M f ↔ M.Functional f := by
  constructor
  · intro one
    constructor
    · intro xs typed
      obtain ⟨y, eq⟩ := one xs typed
      exact ⟨y, (eq y).mpr rfl⟩
    · intro xs typed a b ha hb
      obtain ⟨_, eq⟩ := one xs typed
      exact ((eq _).mp ha).trans ((eq _).mp hb).symm
  · intro full xs typed
    obtain ⟨y, rel, unique⟩ := M.functional_unique full typed
    exact ⟨y, fun z => ⟨unique z, fun eq => eq.symm ▸ rel⟩⟩

variable {sig : Signature} {d : SymbolDecl} {f : Operation} {M : Model} {c : Choice}

/-- No reading at t397, t400, t464 or t811 is needed for the two
    bare marks. This states uniqueness for element inputs only. -/
theorem paired (laws : AttributeLaws sig c M) (decl : Declared sig d f)
    (fn : bare d.attrs "function" = true) (total : bare d.attrs "total" = true) :
    OneValue M f :=
  oneValue_iff.mpr (laws.totalFunction decl (.inl fn) total)

/-- The common lower bound holds without making a choice at t400. -/
theorem atLeast (laws : AttributeLaws sig c M) (decl : Declared sig d f) (sel : Selected d) :
    M.Total f :=
  laws.ctorTotal d f decl ((selected_iff d).mpr sel)

theorem oneValue (laws : AttributeLaws sig c M) (decl : Declared sig d f) (sel : Selected d)
    (choice : c Point.cardinality.key = "one-value") : OneValue M f :=
  oneValue_iff.mpr (laws.ctorCount d f decl ((selected_iff d).mpr sel) choice)

/-- The two readings agree at any declaration with an independent
    upper bound. A written one-value axiom supplies such a bound. -/
theorem of_bound (laws : AttributeLaws sig c M) (decl : Declared sig d f) (sel : Selected d)
    (bound : M.SingleValued f) : OneValue M f :=
  oneValue_iff.mpr ⟨atLeast laws decl sel, bound⟩

end KoreLean.Cardinality
