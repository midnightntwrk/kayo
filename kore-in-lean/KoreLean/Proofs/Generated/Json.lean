import KoreLean.Proofs.Generated.Hooks
import KoreLean.Builtins.Json

namespace KoreLean.Builtin.NoSortHooks

theorem json {sig : Signature} {c : Choice} {M : Model}
    (h : NoSortHooks sig) (index : HookIndex sig) : Json.Laws sig c M where
  index := index
  texts := h.interprets _ M
  parse := fun _ _ _ src => False.elim (h.impossible src)
  print := fun _ _ _ out => False.elim (h.impossible out)

end KoreLean.Builtin.NoSortHooks
