import KoreLean.Builtins.Collections.Sequence
import KoreLean.Proofs.Generated.CollectionExtras

namespace KoreLean.Builtin.NoSortHooks

variable {sig : Signature} {M : Model} {c : Choice}

theorem sequence (h : NoSortHooks sig) (index : HookIndex sig) :
    Collections.Sequence.Laws sig c M where
  basic := h.collections index
  transforms :=
    { dedup := fun _ g => False.elim (h.noLibrary g)
      push := fun _ g => False.elim (h.noLibrary g) }
  ranges :=
    { make := fun _ g => False.elim (h.noLibrary g)
      range := fun _ g => False.elim (h.noLibrary g) }
  writes :=
    { getWord := fun _ g => False.elim (h.noLibrary g)
      updateWord := fun _ g => False.elim (h.noLibrary g)
      update := fun _ g => False.elim (h.noLibrary g)
      updateAll := fun _ g => False.elim (h.noLibrary g)
      fill := fun _ g => False.elim (h.noLibrary g) }

end KoreLean.Builtin.NoSortHooks
