import KoreLean.Proofs.Generated.Finite
import KoreLean.Rulings.Structural
import KoreLean.Backend.Runtime
import KoreLean.Registry.Snapshot

namespace KoreLean.Rulings

abbrev Structural.deployed (priority : Choice → Formula → Option Nat) :=
  Structural.standard (Backend.runtime.registryStandard Registry.parameters priority)

end KoreLean.Rulings

namespace KoreLean.ModelCheck
open Rulings

abbrev baseP (p : Choice → Formula → Option Nat) :=
  Backend.runtime.registryStandard Registry.parameters p

def Deployable (p : Choice → Formula → Option Nat) (x : Request) : Prop :=
  ∃ M c u, ExtendsReadings c x.readings ∧
    (Frame.mk (baseP p) x.signature c M u).Lawful ∧ Structural.Laws x.signature c M

theorem liftP3 (p : Choice → Formula → Option Nat) {x : Request}
    (h : Deployable p x) : P3 (Structural.deployed p) x := by
  obtain ⟨M,c,u,ext,law,more⟩ := h
  exact ⟨M,c,u,ext,law.readings,
    ⟨law.text.sorted,law.text.sentences,law.text.aliases,law.text.attributes,
      law.text.units,law.text.injections,law.text.builtin,law.text.extra,more⟩,
    law.positive,law.closure⟩

theorem forgetStructural {p : Choice → Formula → Option Nat} {x : Request}
    (h : P3 (Structural.deployed p) x) : P3 (baseP p) x := by
  obtain ⟨M,c,u,ext,law⟩ := h
  exact ⟨M,c,u,ext,law.readings,
    ⟨law.text.sorted,law.text.sentences,law.text.aliases,law.text.attributes,
      law.text.units,law.text.injections,law.text.builtin,law.text.extra.1⟩,
    law.positive,law.closure⟩

end KoreLean.ModelCheck
