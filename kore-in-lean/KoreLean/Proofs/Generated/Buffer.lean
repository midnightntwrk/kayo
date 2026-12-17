import KoreLean.Rulings.Values
import KoreLean.Proofs.Generated.Hooks
import KoreLean.Builtins.Buffer

namespace KoreLean.Builtin.NoSortHooks

theorem buffer {sig : Signature} {M : Model}
    (h : NoSortHooks sig) (index : HookIndex sig) : Buffer.Laws sig M where
  index := index
  texts := h.interprets _ M
  values := fun _ _ src => False.elim (h.impossible src)

theorem lists {sig : Signature} {M : Model} (h : NoSortHooks sig) : Rulings.ListLaw sig M :=
  fun _ list => False.elim (h.impossible list)

end KoreLean.Builtin.NoSortHooks
