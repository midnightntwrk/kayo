import KoreLean.Proofs.TermModel

namespace KoreLean.GeneratedModel

open TermModel (Term)

/-- A finite derivation records a constructor instance and a well-sorted
    derivation for each argument. The universe can be shared across sorts.
    In particular Term.extra belongs to no carrier. -/
inductive Built (sig : Signature) : KSort → Term → Prop where
  | node {f : Operation} {xs : List Term} :
      isConstructor sig f → f.args.length = xs.length →
      (∀ pair ∈ f.args.zip xs, Built sig pair.1 pair.2) →
      Built sig f.result (.node f.head xs)

def Seeded (sig : Signature) : Prop :=
  ∀ s, sig.sortOK [] s = true → ∃ z, Built sig s z

def algebra (sig : Signature) (R : KSort → Term → Term → Prop) : Model where
  Val := Term
  carrier := Built sig
  rel := fun h xs z => z = Term.node h xs
  token := fun _ _ _ => False
  step := R

theorem extra_absent (sig : Signature) (s : KSort) : ¬ Built sig s .extra := by
  intro built
  cases built

theorem typed_iff {M : Model} {ts : List KSort} {xs : List M.Val} :
    M.TypedArgs ts xs ↔ ts.length = xs.length ∧
      ∀ pair ∈ ts.zip xs, M.carrier pair.1 pair.2 := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩, fun _ => trivial⟩
    | cons _ _ => simp [Model.TypedArgs]
  | cons t ts ih =>
    cases xs with
    | nil => simp [Model.TypedArgs]
    | cons x xs =>
      rw [Model.TypedArgs, List.zip_cons_cons, List.forall_mem_cons]
      constructor
      · rintro ⟨head, tail⟩
        obtain ⟨length, children⟩ := (ih (xs := xs)).mp tail
        exact ⟨congrArg Nat.succ length, head, children⟩
      · rintro ⟨length, head, children⟩
        exact ⟨head, (ih (xs := xs)).mpr ⟨Nat.succ.inj length, children⟩⟩

theorem seed_of_constant {sig : Signature} {f : Operation}
    (ctor : isConstructor sig f) (nullary : f.args = []) :
    ∃ z, Built sig f.result z := by
  refine ⟨Term.node f.head [], .node ctor ?_ ?_⟩
  · rw [nullary] <;> rfl
  · rw [nullary]
    exact fun _ h => False.elim (List.not_mem_nil h)

variable (sig : Signature) (R : KSort → Term → Term → Prop)

theorem cover {c : Choice} (clear : unopposed sig = true) (s : KSort) :
    (algebra sig R).NoJunk s (isGenerator sig c) (tokenBase sig (algebra sig R) s) := by
  intro v hv
  change Built sig s v at hv
  cases hv with
  | @node f xs ctor arity children =>
    exact .inr ⟨f, .inl (.of_clear clear ctor), rfl, xs, typed_iff.mpr ⟨arity, children⟩, rfl⟩

theorem generated {c : Choice} (clear : unopposed sig = true) (s : KSort) :
    Included ((algebra sig R).carrier s)
      ((algebra sig R).Generated (isGenerator sig c) (tokenBase sig (algebra sig R)) s) := by
  intro v hv P _ step
  change Built sig s v at hv
  induction hv with
  | @node f xs ctor arity children ih =>
    exact step f (.inl (.of_clear clear ctor)) xs (typed_iff.mpr ⟨arity, children⟩) ih _ rfl

theorem functional (f : Operation) : (algebra sig R).Functional f :=
  ⟨fun xs _ => ⟨Term.node f.head xs, rfl⟩,
    fun _ _ _ _ hy hz => Eq.trans hy (Eq.symm hz)⟩

theorem injective (f : Operation) : (algebra sig R).Injective f := by
  intro xs ys _ _ z hx hy
  change z = Term.node f.head xs at hx
  change z = Term.node f.head ys at hy
  exact (Term.node.inj (hx.symm.trans hy)).2

theorem disjoint (f g : Operation) (distinct : f.head.name ≠ g.head.name) :
    (algebra sig R).Disjoint f g := by
  rintro v ⟨xs, _, hx⟩ ⟨ys, _, hy⟩
  change v = Term.node f.head xs at hx
  change v = Term.node g.head ys at hy
  exact distinct (congrArg Head.name (Term.node.inj (hx.symm.trans hy)).1)

/-- This witness satisfies both no-junk and finite generation uniformly,
    irrespective of which of the two laws the chosen readings demand. -/
theorem attributes (c : Choice) (clear : unopposed sig = true) : AttributeLaws sig c (algebra sig R) where
  presentation := Presentation.of_clear clear
  algebraic := Rulings.Algebra.of_clear clear
  functionBoundAt := fun _ f _ _ => (functional sig R f).2
  totalBound := fun _ f _ _ _ => (functional sig R f).1
  ctorTotal := fun _ f _ _ => (functional sig R f).1
  ctorCount := fun _ f _ _ _ => functional sig R f
  functional := fun _ f _ _ _ => GeneratedModel.functional sig R f
  uniqueOutput := fun _ f _ _ _ => functional sig R f
  injective := fun _ f _ _ _ => GeneratedModel.injective sig R f
  constructorTotal := fun _ f _ => (functional sig R f).1
  monoAt := fun f _ _ => injective sig R f
  apartAt := fun f g _ _ _ _ ne _ => disjoint sig R f g ne
  cover := fun f _ _ _ => GeneratedModel.cover sig R clear f.result
  finite := fun f _ _ _ _ => generated sig R clear f.result

end KoreLean.GeneratedModel
