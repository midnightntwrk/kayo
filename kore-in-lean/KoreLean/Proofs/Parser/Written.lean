import KoreLean.Parser.Surface

namespace KoreLean.Parser.Surface

/-- These obligations are independent of the operand sorts. The latter
    are checked at exactly the binary calls of the desugared pattern. -/
def ValidChain (sig : Signature) (params : List String) (c : Chain) : Prop :=
  c.operands ≠ [] ∧
  (∃ d, sig.symbols[c.head.name]? = some d ∧ d.args.length = 2 ∧
    d.params.length = c.head.sorts.length) ∧
  ∀ s ∈ c.head.sorts, sig.sortOK params s = true

theorem validChain_iff (sig : Signature) (params : List String) (c : Chain) :
    ValidChain sig params c ↔
      binary sig c = true ∧ hasFold sig c = true ∧ instanceOK sig params c = true := by
  constructor
  · rintro ⟨nonempty, ⟨d, lookup, arity, sorts⟩, ok⟩
    have bin : binary sig c = true := by simp [binary, lookup, arity]
    have operands : c.operands.isEmpty = false :=
      Bool.eq_false_iff.mpr (fun h => nonempty (List.isEmpty_iff.mp h))
    refine ⟨bin, by simp [hasFold, operands], ?_⟩
    rw [instanceOK, Bool.and_eq_true]
    exact ⟨by simp [Signature.profile?, guard, lookup, sorts], List.all_eq_true.mpr ok⟩
  · rintro ⟨bin, fold, good⟩
    have nonempty : c.operands ≠ [] := by
      intro empty
      simp [hasFold, bin, empty] at fold
    rw [instanceOK, Bool.and_eq_true] at good
    refine ⟨nonempty, ?_, List.all_eq_true.mp good.2⟩
    cases lookup : sig.symbols[c.head.name]? with
    | none => simp [binary, lookup] at bin
    | some d =>
      refine ⟨d, by first | rfl | exact lookup, by simpa [binary, lookup] using bin, ?_⟩
      by_cases sorts : d.params.length = c.head.sorts.length
      · exact sorts
      · have found := good.1
        simp [Signature.profile?, guard, lookup, sorts] at found
        exact False.elim (Bool.false_ne_true found)

theorem checkStart_iff (sig : Signature) (p : Pat) :
    checkStart sig p = none ↔ ∀ c ∈ chains p, ValidChain sig [] c := by
  constructor
  · intro checked c member
    simp only [checkStart] at checked
    split at checked
    next folds =>
      split at checked
      next bins =>
        exact (validChain_iff _ _ _).mpr ⟨List.all_eq_true.mp bins c member,
          Bool.and_eq_true_iff.mp (List.all_eq_true.mp folds c member)⟩
      next => split at checked <;> contradiction
    next => contradiction
  · intro ok
    have valid := fun c h => (validChain_iff _ _ _).mp (ok c h)
    have bins : (chains p).all (binary sig) = true :=
      List.all_eq_true.mpr fun c h => (valid c h).1
    have folds : (chains p).all (fun c => hasFold sig c && instanceOK sig [] c) = true :=
      List.all_eq_true.mpr fun c h => Bool.and_eq_true_iff.mpr (valid c h).2
    simp only [checkStart, bins, folds, ite_true]

theorem supported_iff (u : Use) : supported u = true ↔ ValidChain u.sig u.params u.chain := by
  rw [validChain_iff, supported, Bool.and_eq_true, Bool.and_eq_true]
  cases b : binary u.sig u.chain <;> simp [hasFold, b]

theorem checkDefinition_iff (d : Definition) :
    checkDefinition d = none ↔ ∀ u ∈ uses d, ValidChain u.sig u.params u.chain := by
  have allOK : (uses d).all supported = true ↔
      ∀ u ∈ uses d, ValidChain u.sig u.params u.chain := by
    simp only [List.all_eq_true, supported_iff]
  rw [← allOK]
  simp only [checkDefinition]
  cases yes : (uses d).all supported with
  | true => simp
  | false =>
    cases P1.firstFailure (definitionChecks d (uses d)) <;> simp

theorem checkDefinition_chains {d : Definition} (ok : checkDefinition d = none) :
    ∀ u ∈ uses d, ValidChain u.sig u.params u.chain :=
  (checkDefinition_iff d).mp ok

theorem scopeUses_eq (d : Definition) (root : String) (xs : List (List String × Chain)) :
    scopeUses d root xs =
      xs.map fun pair => Use.mk (Signature.ofModule d root) pair.1 pair.2 := by
  cases xs <;> rfl

/-- The check is equivalent to t691 in every formula's own scope, with
    its own sort variables, including declarations outside the root. -/
theorem checkDefinition_across_iff (d : Definition) :
    checkDefinition d = none ↔
      P1.Across d fun sig s =>
        ∀ p ∈ P1.patterns s, ∀ c ∈ chains p, ValidChain sig s.params c := by
  rw [checkDefinition_iff]
  simp only [uses, scopeUses_eq, P1.Across, List.forall_mem_flatMap, List.forall_mem_map]

theorem checkDefinition_across {d : Definition} (ok : checkDefinition d = none) :
    P1.Across d fun sig s =>
      ∀ p ∈ P1.patterns s, ∀ c ∈ chains p, ValidChain sig s.params c :=
  (checkDefinition_across_iff d).mp ok

/-- The fold of a singleton does not ask for any equation between its
    operand's sort and either declared argument sort. Its head is retained
    in the written tree for exactly the checks above. -/
theorem singleton (left : Bool) (h : Head) (p : Pat) (ts : List Token) :
    let op := if left then "\\left-assoc" else "\\right-assoc"
    let written := Pat.app ⟨op, []⟩ [.app h [p]]
    (application op [] [.app h [p]]).run ts = .ok (p, ts) ∧
    (retain op [] [.app h [p]]).run ts = .ok (written, ts) ∧
    chain? written = some ⟨h, [p]⟩ := by
  cases left <;> exact ⟨rfl, rfl, rfl⟩

end KoreLean.Parser.Surface
