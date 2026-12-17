import KoreLean.Backend.Runtime
import KoreLean.Proofs.Generated.Collections
import KoreLean.Proofs.Generated.Octets
import KoreLean.Proofs.Generated.Radix
import KoreLean.Proofs.Generated.WordBytes
import KoreLean.Proofs.Generated.Buffer
import KoreLean.Proofs.Generated.Json

namespace KoreLean.Builtin.NoWorldHooks

theorem world {sig : Signature} {c : Choice} {M : Model} (h : NoWorldHooks sig) :
    World.Laws sig c M := by
  have no : World.domain sig = false := by
    unfold World.domain
    apply List.any_eq_false.mpr
    intro sentence mem
    cases sentence <;> simp [h.domain]
    exact h.noFree _ mem
  exact ⟨fun hit => False.elim (Bool.false_ne_true (no.symm.trans hit)),
    fun hit => False.elim (Bool.false_ne_true (no.symm.trans hit)),
    fun hit => False.elim (Bool.false_ne_true (no.symm.trans hit))⟩

end KoreLean.Builtin.NoWorldHooks

namespace KoreLean.Backend

theorem runtime_preserves : runtime.PreservesPlain :=
  fun sig c M absent index injections =>
    ⟨⟨⟨⟨⟨⟨collections_preserves sig c M absent index injections, absent.octets index⟩,
      absent.radix index⟩, absent.wordBytes index⟩, absent.buffer index⟩, absent.lists⟩,
      absent.json index, absent.world,
    fun _ _ _ _ _ dom => False.elim (absent.impossible dom),
    fun _ _ _ dom => False.elim (absent.impossible dom)⟩

end KoreLean.Backend
