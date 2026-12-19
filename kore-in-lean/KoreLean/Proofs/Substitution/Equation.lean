import KoreLean.Proofs.Substitution.Bindings

namespace KoreLean

theorem Pat.instantiate_cmp (σ : SortEnv) (op : CompareOp) (a t : KSort) (l r : Pat) :
    (Pat.cmp op a t l r).instantiate σ =
      .cmp op (a.subst σ) (t.subst σ) (l.instantiate σ) (r.instantiate σ) := by
  simp only [Pat.instantiate, Pat.subst]

theorem Pat.instantiate_bin (σ : SortEnv) (op : Binary) (t : KSort) (l r : Pat) :
    (Pat.bin op t l r).instantiate σ =
      .bin op (t.subst σ) (l.instantiate σ) (r.instantiate σ) := by
  simp only [Pat.instantiate, Pat.subst]

namespace Exec.Equation

/-- The result carrier of a conditional equation is supplied by its source.
    Equality is extensional and also covers an empty right-hand side. -/
def ValidAt (eqn : Equation) (sig : Signature) (M : Model) (t : KSort) : Prop :=
  ∀ η : Valuation M, η.Sorted sig KSort.var →
    (∀ p, eqn.premise = some p → Included (M.carrier t) (M.denotes η p)) →
    M.denotes η (.app eqn.head eqn.args) = M.denotes η eqn.rhs

structure Bound (eqn : Equation) : Prop where
  lhs : (Pat.app eqn.head eqn.args).binderKinds = true
  rhs : eqn.rhs.binderKinds = true
  premise : ∀ p, eqn.premise = some p → p.binderKinds = true

variable {sig : Signature} {M : Model} {params : List String} {attrs : Attrs}
  {a t : KSort} {h : Head} {args : List Pat} {cond rhs : Pat} {σ : SortEnv}

theorem ValidAt.of_equality {rank : Option Int}
    (sat : M.Satisfies sig ⟨params, .cmp .eq a t (.app h args) rhs, attrs⟩)
    (ok : P1.patternOK sig params (.cmp .eq a t (.app h args) rhs) = true)
    (ground : GroundEnv sig params σ) (nonempty : Inhabits (M.carrier (t.subst σ))) :
    ValidAt ⟨h.subst σ, args.map (fun p => p.instantiate σ), rhs.instantiate σ, none, rank⟩
      sig M (t.subst σ) := by
  intro η sorted _
  obtain ⟨z, hz⟩ := nonempty
  have holds := sat.instantiate ok (s := t) rfl ground sorted z hz
  change M.denotes η ((Pat.cmp .eq a t (.app h args) rhs).instantiate σ) z at holds
  rw [Pat.instantiate_cmp, Pat.instantiate_app, Model.denotes, Model.denote,
    Model.compareRegion] at holds
  exact funext fun y => propext (holds.2 y)

theorem ValidAt.of_conditional {rank : Option Int}
    (sat : M.Satisfies sig ⟨params, .bin .imp t cond (.cmp .eq a t (.app h args) rhs), attrs⟩)
    (ok : P1.patternOK sig params
      (.bin .imp t cond (.cmp .eq a t (.app h args) rhs)) = true)
    (ground : GroundEnv sig params σ) (nonempty : Inhabits (M.carrier (t.subst σ))) :
    ValidAt ⟨h.subst σ, args.map (fun p => p.instantiate σ), rhs.instantiate σ,
      some (cond.instantiate σ), rank⟩ sig M (t.subst σ) := by
  intro η sorted premise
  obtain ⟨z, hz⟩ := nonempty
  have holds := sat.instantiate ok (s := t) rfl ground sorted z hz
  change M.denotes η
    ((Pat.bin .imp t cond (.cmp .eq a t (.app h args) rhs)).instantiate σ) z at holds
  rw [Pat.instantiate_bin, Pat.instantiate_cmp, Pat.instantiate_app,
    Model.denotes, Model.denote, Model.binary] at holds
  have equality := holds.2 (premise _ rfl z hz)
  rw [Model.denote, Model.compareRegion] at equality
  exact funext fun y => propext (equality.2 y)

theorem ValidAt.of_alias {d : SymbolDecl}
    (aliasDef : M.Defines sig d (.app h args) rhs) (mono : d.params = []) :
    ValidAt ⟨h, args, rhs, none, none⟩ sig M t := by
  intro η sorted _
  have ground : GroundEnv sig d.params KSort.var := by
    rw [mono]
    exact fun _ h => False.elim (List.not_mem_nil h)
  exact funext fun y => propext (aliasDef KSort.var ground η sorted y)

end Exec.Equation
end KoreLean
