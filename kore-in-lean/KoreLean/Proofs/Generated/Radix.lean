import KoreLean.Proofs.Generated.Hooks
import KoreLean.Builtins.Radix

namespace KoreLean.Builtin.NoSortHooks

theorem radix {sig : Signature} {M : Model} {c : Choice}
    (h : NoSortHooks sig) (index : HookIndex sig) : Radix.Laws sig c M where
  index := index
  ints := h.interprets _ M
  texts := h.interprets _ M
  stringBase := h.rule _
  baseString := h.rule _

end KoreLean.Builtin.NoSortHooks
