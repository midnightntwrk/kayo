import KoreLean.Rulings.Structural
import KoreLean.Proofs.Primitive.Attributes

namespace KoreLean.Primitive
open Builtin Rulings

variable {kind : Kind} {sig : Signature} {c : Choice} {M : Model}

theorem Declarations.notStable (a : Declarations kind sig) {d : SymbolDecl}
    (mem : d ∈ sig.declarations) : stableConstructor d = false := by
  have check := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp a.checked _ (Signature.mem_declarations.mp mem))).2
  simp [stableConstructor, (of_decide_eq_true check).1]

theorem Declarations.uncovered (a : Declarations kind sig) {s : KSort}
    (hit : Generation.covered sig s = true) : False := by
  obtain ⟨d,mem,ok⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hit).2
  simp [a.notStable mem] at ok

theorem Declarations.notFree (a : Declarations kind sig) {h : Head}
    (hit : Generation.free sig h = true) : False := by
  obtain ⟨d,lookup,marks⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp hit).1
  obtain ⟨_,pr⟩ := a.presents
  rcases ((pr.symbol _ _).mp lookup).1 with mem | ⟨l,r,mem⟩
  · have check := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp a.checked _ ((pr.text _).mpr mem))).2
    simp [(of_decide_eq_true check).1] at marks
  · exact a.noAlias d l r ((pr.text _).mpr mem)

theorem Declarations.structural (a : Declarations kind sig)
    (attr : AttributeLaws sig c M) (ite : Conditional.Laws sig c M) :
    Structural.Laws sig c M where
  images := by
    constructor
    · intro _ _ _ _ named
      exact False.elim ((show "KREFLECTION.printKORE" ∉ kind.keys by cases kind <;> decide)
        (a.supported named))
    · intro _ _ _ _ _ _ named
      exact False.elim ((show "SET.unit" ∉ kind.keys by cases kind <;> decide) (a.supported named))
  family := fun _ _ edge => False.elim (a.noEdge edge)
  cycle := fun _ _ edge => False.elim (a.noEdge edge)
  terms := fun _ _ edge => False.elim (a.noEdge edge)
  localCover := by
    intro _ s d mem sole
    simp [Collapse.sole, a.notStable mem] at sole
  lookup := fun _ dom => False.elim (a.absent dom (by cases kind <;> decide))
  partialMake := fun _ _ _ _ _ _ dom => False.elim (a.absent dom (by cases kind <;> decide))
  generation := {
    cover := fun _ _ _ hit => False.elim (a.uncovered hit)
    finite := fun _ _ _ _ hit => False.elim (a.uncovered hit)
    instances := fun _ _ _ _ _ _ hit => False.elim (a.notFree hit) }
  separation := {
    apart := fun _ _ _ edge => False.elim (a.noEdge edge)
    covered := fun _ _ edge => False.elim (a.noEdge edge)
    loose := fun _ _ _ _ _ decl _ _ _ _ _ ctor =>
      False.elim (a.noConstructor ⟨_,decl,ctor⟩) }
  algebra := attr.algebraic
  conditional := ite

end KoreLean.Primitive
