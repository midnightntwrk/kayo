import KoreLean.Backend.Collections
import KoreLean.Proofs.Generated.SequenceExtras
import KoreLean.Proofs.Generated.OrderExtras
import KoreLean.Proofs.Generated.Finite

namespace KoreLean.Backend

theorem collections_preserves : collections.PreservesPlain :=
  fun sig c M absent index injections =>
    ⟨cli_preserves sig c M absent index injections, absent.more index, absent.sequence index,
      absent.order index⟩

end KoreLean.Backend
