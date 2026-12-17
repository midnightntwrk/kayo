import KoreLean.Registry

namespace KoreLean.SelfHost

/-- The K interface consumes full hypothesis identifiers, in input order.
    A key outside the registry has no corresponding hypothesis. Keep it
    visibly invalid even when the key itself looks like a catalogue id. -/
def hypothesis (ps : Registry.Table) (kv : String × String) : String :=
  match ps.find? (fun p => p.point.key == kv.1) with
  | none => "unknown:" ++ kv.1 ++ "#" ++ kv.2
  | some p => p.readingId kv.2

def hypotheses (ps : Registry.Table) (rs : Readings) := rs.map (hypothesis ps)

def readingPattern (rs : Readings) : Pat :=
  .app ⟨"readings", []⟩ ((hypotheses Registry.parameters rs).map Pat.lit)

end KoreLean.SelfHost
