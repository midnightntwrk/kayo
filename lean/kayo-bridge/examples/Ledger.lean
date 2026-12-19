import KayoBridge.Certificates
import examples.Examples

namespace KayoBridge.Certificates
open KoreLean KoreLean.Bridge KoreLean.Exec Exec.Ground

namespace Ledger
open Examples.CounterLedger

def graph : Certificate :=
  [⟨chart.encode (2, 0), ⟨[], [chart.encode (1, 1)]⟩⟩,
   ⟨chart.encode (1, 1), ⟨[], [chart.encode (0, 2)]⟩⟩,
   ⟨chart.encode (0, 2), ⟨[chart.encode (0, 2)], []⟩⟩]

theorem supported : supports request Chart.ty = true :=
  chart_supports chart (by decide +kernel)

theorem replay : check (step request) request.start graph = true := by
  unfold step pool
  rw [chart.checked.rewrites]
  decide +kernel

theorem reach : P4 Model.standard request (chart.encode (0, 2)) :=
  replay_p4 supported replay (by decide +kernel)

theorem finals : P2 Model.standard request [chart.encode (0, 2)] :=
  replay_p2 supported replay

end Ledger
end KayoBridge.Certificates
