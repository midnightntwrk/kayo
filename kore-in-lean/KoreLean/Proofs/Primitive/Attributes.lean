import KoreLean.Proofs.Primitive.Profile

namespace KoreLean.Primitive.Declarations

variable {kind : Kind} {sig : Signature} {f : Operation} {M : Model}

theorem noConstructor (a : Declarations kind sig) (ctor : isConstructor sig f) : False := by
  obtain ⟨d,decl,tag⟩ := ctor
  rw [(a.marks decl).1] at tag
  contradiction

theorem attributes (a : Declarations kind sig) (c : Choice)
    (functional : ∀ f, M.Functional f) : AttributeLaws sig c M where
  presentation := fun _ _ h => False.elim (a.noConstructor h.raw)
  algebraic := Rulings.Algebra.absent a.formless
  functionBoundAt := fun _ f _ _ => (functional f).2
  totalBound := fun _ f _ _ _ => (functional f).1
  ctorTotal := fun _ f _ _ => (functional f).1
  ctorCount := fun _ f _ _ _ => functional f
  functional := fun _ f _ _ _ => functional f
  uniqueOutput := fun _ f _ _ _ => functional f
  injective := by
    intro _ _ decl tag
    rw [(a.marks decl).2.1] at tag
    contradiction
  constructorTotal := fun _ f _ => (functional f).1
  monoAt := fun _ ctor => False.elim (a.noConstructor ctor.raw)
  apartAt := fun _ _ site =>
    False.elim (a.noConstructor (constructor_of_flat (fun _ _ => a.noEdge) site))
  cover := fun _ ctor => False.elim (a.noConstructor ctor.raw)
  finite := fun _ ctor => False.elim (a.noConstructor ctor.raw)

end KoreLean.Primitive.Declarations
