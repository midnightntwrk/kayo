import KoreLean.Builtins.Collections.More
import KoreLean.Proofs.Generated.Hooks

namespace KoreLean.Builtin.NoSortHooks

variable {sig : Signature} {M : Model} {c : Choice}

theorem noLibrary (h : NoSortHooks sig) {k : Collections.Kind} {r : Collections.Roles}
    (g : Collections.More.Library sig M k r) : False :=
  h.impossible g.known.domain

theorem more (h : NoSortHooks sig) (index : HookIndex sig) :
    Collections.More.Laws sig c M where
  basic := h.collections index
  map :=
    { found := fun _ g => False.elim (h.noLibrary g)
      fallback := fun _ g => False.elim (h.noLibrary g)
      remove := fun _ g => False.elim (h.noLibrary g)
      update := fun _ g => False.elim (h.noLibrary g)
      keys := fun _ g => False.elim (h.noLibrary g) }
  merge := fun _ _ g => False.elim (h.noLibrary g)
  inclusion := fun _ _ g => False.elim (h.noLibrary g)

end KoreLean.Builtin.NoSortHooks
