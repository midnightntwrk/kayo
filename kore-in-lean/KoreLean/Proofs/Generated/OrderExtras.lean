import KoreLean.Builtins.Collections.Order
import KoreLean.Proofs.Generated.CollectionExtras

namespace KoreLean.Builtin.NoSortHooks

theorem order {sig : Signature} {M : Model} {c : Choice}
    (h : NoSortHooks sig) (index : HookIndex sig) : Collections.Order.Laws sig c M where
  basic := h.collections index
  listing := fun _ _ g => False.elim (h.noLibrary g)
  selection := fun _ =>
    { present := fun _ g => False.elim (h.noLibrary g)
      empty := fun _ g => False.elim (h.noLibrary g) }

end KoreLean.Builtin.NoSortHooks
