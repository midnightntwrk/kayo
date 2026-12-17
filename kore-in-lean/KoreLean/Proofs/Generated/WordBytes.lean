import KoreLean.Proofs.Generated.Hooks
import KoreLean.Builtins.WordBytes

namespace KoreLean.Builtin.NoSortHooks

theorem wordBytes {sig : Signature} {M : Model} {c : Choice}
    (h : NoSortHooks sig) (index : HookIndex sig) : WordBytes.Laws sig c M where
  basic := h.mint index
  bytes := h.interprets _ M
  convert := fun _ _ width => False.elim (h.noWidth width)
  length := fun _ _ width => False.elim (h.noWidth width)
  get := fun _ _ width => False.elim (h.noWidth width)
  missing := fun _ _ width => False.elim (h.noWidth width)
  edit := fun _ _ _ width => False.elim (h.noWidth width)
  replace := fun _ _ width => False.elim (h.noWidth width)

end KoreLean.Builtin.NoSortHooks
