import KoreLean.Proofs.Sibling
import KoreLean.Proofs.EquationOrder

namespace KoreLean.EquationOrder

variable {sig : Signature} {M : Model} {ρ : Valuation M} {σ : SortEnv}
  {c : Choice} {rs : Readings} {policy : Formula → Option Nat} {unstated : Formula → Nat}
  {lhs : Lhs} {tests : Pat} {z : M.Val} {f g out : Formula}

/-- Negative evidence comes from the meaning of an object-language
    negation. A failed attempt to evaluate a sibling supplies none. -/
theorem excluded {gs : List Formula} (listed : g ∈ gs)
    (needed : noEarlier rs f g ≠ true)
    (built : exclusions? sig rs f lhs gs = some tests)
    (pass : M.denote σ ρ tests z) :
    ∃ test, blocker? sig f lhs g = some test ∧
      M.carrier (lhs.predicate.subst σ) z ∧ ¬ M.denote σ ρ test z := by
  induction gs generalizing tests with
  | nil => contradiction
  | cons h gs ih =>
    rw [exclusions?] at built
    split at built
    next skip =>
      rcases List.mem_cons.mp listed with rfl | tail
      · exact False.elim (needed skip)
      · exact ih tail built pass
    next =>
      obtain ⟨test, found, rest⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨tail, earlier, returned⟩ := Option.bind_eq_some_iff.mp rest
      have same : Pat.bin .conj lhs.predicate (.un .neg lhs.predicate test) tail = tests :=
        Option.some.inj returned
      subst tests
      change (M.carrier (lhs.predicate.subst σ) z ∧ ¬ M.denote σ ρ test z) ∧
        M.denote σ ρ tail z at pass
      rcases List.mem_cons.mp listed with rfl | member
      · exact ⟨test, found, pass.1.1, pass.1.2⟩
      · exact ih member earlier pass.2

theorem exclusions_clear (ext : ExtendsReadings c rs) (key : lhs? f.body = some lhs)
    (built : exclusions? sig rs f lhs ((families sig).getD lhs.head.name .empty |>.members) = some tests)
    (pass : M.denote σ ρ tests z) :
    ¬ Suppressed sig c (rank policy unstated c) M f σ ρ z := by
  rintro ⟨l, ⟨observed, _⟩, g, member, sibling, ⟨other, active, _⟩, lt,
    τ, _, head, predEq, η, sorted, holds, vs, left, right⟩
  have eq := Option.some.inj (observed.symm.trans key)
  subst l
  have names := congrArg Head.name head
  change sibling.head.name = lhs.head.name at names
  have listed : g ∈ ((families sig).getD lhs.head.name .empty).members := by
    rw [← names]
    exact enters member other
  have needed : noEarlier rs f g ≠ true :=
    fun skip => Int.not_le.mpr lt (noEarlier_sound ext active skip)
  obtain ⟨test, found, carrier, negative⟩ := excluded listed needed built pass
  exact negative (blocker_complete found other predEq sorted holds left right carrier)

/-- A compiled fallback is a checked *consequence* of the original
    guarded axiom. No second application of priority to it is needed. -/
theorem restrict_sound {std : Standard} (text : ModelsText std sig c unstated M)
    (ext : ExtendsReadings c rs) (source : f ∈ sig.axioms)
    (ok : restrict? sig rs (families sig) f = some out)
    (active : asserted out = true) :
    P1.patternOK sig out.params out.body = true ∧ M.Satisfies sig out := by
  obtain ⟨params, body, attrs⟩ := f
  unfold restrict? at ok
  cases body with
  | bin op t p q =>
    cases op with
    | imp =>
      rw [restrictBody?] at ok
      obtain ⟨lhs, key, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tests, built, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨checked, returned⟩ := Written.after_guard rest
      have eq : Formula.mk params (.bin .imp t (.bin .conj t p tests) q) attrs = out :=
        Option.some.inj returned
      subst out
      have holds := text.sentences _ source active (by
        cases q <;> first | rfl | contradiction)
      refine ⟨checked, ?_⟩
      intro u result σ ground ρ sorted z hz
      have same : t = u := Option.some.inj result
      subst u
      refine ⟨hz, ?_⟩
      intro both
      change M.denote σ ρ p z ∧ M.denote σ ρ tests z at both
      exact holds_imp_iff.mp holds σ ground ρ sorted z hz
        ⟨both.1, exclusions_clear ext key built both.2⟩
    | _ => contradiction
  | _ => contradiction

end KoreLean.EquationOrder
