import KoreLean.Proofs.Packet.Seeds

namespace KoreLean.PacketModel

variable {sig : Signature} {R : Steps}

theorem sorted (a : Profile sig) (seed : Seeded sig)
    (steps : ∀ s x y, R s x y → Built sig s x ∧ Built sig s y) :
    (algebra sig R).Sorted sig where
  nonempty := seed
  symbols := by
    intro h ts s profile ground xs typed z hz
    obtain ⟨_, pr⟩ := a.presents
    have ctor := GeneratedModel.constructor_of_profile pr a.clear a.constructors profile ground
    obtain ⟨arity, children⟩ := (GeneratedModel.typed_iff (M := algebra sig R)).mp typed
    change z = Value.node h xs at hz
    rw [hz]
    exact Built.node (f := ⟨h, ts, s⟩) ctor arity children
  tokens := fun _ _ _ _ literal => Built.token literal
  steps := steps

theorem cover {c : Choice} (a : Profile sig) (s : KSort) :
    (algebra sig R).NoJunk s (isGenerator sig c) (tokenBase sig (algebra sig R) s) := by
  intro z hz
  change Built sig s z at hz
  cases hz with
  | token literal => exact .inl (literal.base (R := R) a)
  | @node f xs ctor arity children =>
    exact .inr ⟨f, .inl (.of_clear a.clear ctor), rfl, xs, (GeneratedModel.typed_iff (M := algebra sig R)).mpr ⟨arity, children⟩, rfl⟩

theorem generated {c : Choice} (a : Profile sig) (s : KSort) :
    Included ((algebra sig R).carrier s)
      ((algebra sig R).Generated (isGenerator sig c) (tokenBase sig (algebra sig R)) s) := by
  intro z hz P leafCase step
  change Built sig s z at hz
  induction hz with
  | token literal => exact leafCase _ _ (literal.base (R := R) a)
  | @node f xs ctor arity children ih =>
    exact step f (.inl (.of_clear a.clear ctor)) xs ((GeneratedModel.typed_iff (M := algebra sig R)).mpr ⟨arity, children⟩) ih _ rfl

theorem functional (f : Operation) : (algebra sig R).Functional f :=
  ⟨fun xs _ => ⟨Value.node f.head xs, rfl⟩,
    fun _ _ _ _ hy hz => Eq.trans hy (Eq.symm hz)⟩

theorem injective (f : Operation) : (algebra sig R).Injective f := by
  intro xs ys _ _ z hx hy
  change z = Value.node f.head xs at hx
  change z = Value.node f.head ys at hy
  exact (Value.node.inj (hx.symm.trans hy)).2

theorem disjointHeads (f g : Operation) (ne : f.head ≠ g.head) :
    (algebra sig R).Disjoint f g := by
  rintro v ⟨xs, _, hx⟩ ⟨ys, _, hy⟩
  change v = Value.node f.head xs at hx
  change v = Value.node g.head ys at hy
  exact ne (Value.node.inj (hx.symm.trans hy)).1

theorem disjoint (f g : Operation) (ne : f.head.name ≠ g.head.name) :
    (algebra sig R).Disjoint f g :=
  disjointHeads f g (fun eq => ne (congrArg Head.name eq))

/-- Both one-layer coverage and finite generation hold under every
    reading, even when a configuration contains primitive data. -/
theorem attributes (a : Profile sig) (c : Choice) : AttributeLaws sig c (algebra sig R) where
  presentation := Presentation.of_clear a.clear
  algebraic := Rulings.Algebra.of_clear a.clear
  functionBoundAt := fun _ f _ _ => (functional (sig := sig) (R := R) f).2
  totalBound := fun _ f _ _ _ => (functional (sig := sig) (R := R) f).1
  ctorTotal := fun _ f _ _ => (functional (sig := sig) (R := R) f).1
  ctorCount := fun _ f _ _ _ => functional f
  functional := fun _ f _ _ _ => PacketModel.functional f
  uniqueOutput := fun _ f _ _ _ => functional f
  injective := fun _ f _ _ _ => PacketModel.injective f
  constructorTotal := fun _ f _ => (functional (sig := sig) (R := R) f).1
  monoAt := fun f _ _ => injective f
  apartAt := fun f g _ _ _ _ ne _ => disjoint f g ne
  cover := fun f _ _ _ => PacketModel.cover a f.result
  finite := fun f _ _ _ _ => generated a f.result

end KoreLean.PacketModel
