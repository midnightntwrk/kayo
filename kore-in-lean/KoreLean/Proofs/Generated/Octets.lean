import KoreLean.Proofs.Generated.Hooks
import KoreLean.Builtins.Octets

namespace KoreLean.Builtin.NoSortHooks

variable {sig : Signature} {M : Model} {c : Choice}

theorem words (h : NoSortHooks sig) (index : HookIndex sig) : Octets.WordLaws sig c M where
  index := index
  bytes := h.interprets _ M
  ints := h.interprets _ M
  put := fun _ _ _ _ _ _ out => False.elim (h.impossible out)
  read := fun _ _ _ _ _ _ out => False.elim (h.impossible out)

theorem byteOperations (h : NoSortHooks sig) (index : HookIndex sig) : Octets.Laws sig c M where
  index := index
  bytes := h.interprets _ M
  ints := h.interprets _ M
  texts := h.interprets _ M
  stringOfBytes := h.rule _
  bytesOfString := h.rule _
  hexadecimal := h.rule _
  padding := fun side => h.rule (Octets.pad side)
  replaceAt := h.rule _
  extensions := fun _ => h.rule _

theorem octets (h : NoSortHooks sig) (index : HookIndex sig) : octetsPlugin.spec sig c M :=
  ⟨h.words index,h.byteOperations index⟩

end KoreLean.Builtin.NoSortHooks
