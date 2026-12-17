import KoreLean.Registry.Correct
import KoreLean.Registry.Snapshot

namespace KoreLean.Registry

inductive Mode where
  | explicitOnly
  | fixed
  deriving Inhabited, DecidableEq, Repr

def Mode.expand (mode : Mode) (ps : Table) (rs : Readings) : Readings :=
  match mode with
  | .explicitOnly => rs
  | .fixed => withDefaults ps rs

/-- Check the resulting assignment, including defaults, before the model
    class or the executable is allowed to depend on it. The final accepts
    also guards against inconsistent data in a replacement registry. -/
def prepare (ps : Table) (mode : Mode) (rs : Readings) : Except String Readings :=
  let chosen := mode.expand ps rs
  if accepts ps chosen then .ok chosen
  else .error "unknown, repeated or inadmissible KORE reading"

theorem prepare_iff {ps : Table} {mode : Mode} {rs result : Readings} :
    prepare ps mode rs = .ok result ↔ result = mode.expand ps rs ∧ Valid ps result := by
  dsimp only [prepare]
  split
  next ok =>
    constructor
    · intro h
      have eq := Except.ok.inj h
      exact ⟨eq.symm, eq ▸ accepts_iff.mp ok⟩
    · exact fun h => congrArg Except.ok h.1.symm
  next bad =>
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨rfl, valid⟩
      exact False.elim (bad (accepts_iff.mpr valid))

theorem prepare_preserves {ps : Table} {mode : Mode} {rs result : Readings}
    (ok : prepare ps mode rs = .ok result) :
    ∀ k v, (k,v) ∈ rs → result.lookup k = some v := by
  obtain ⟨eq, valid⟩ := prepare_iff.mp ok
  intro k v h
  apply valid.lookup.mpr
  rw [eq]
  cases mode with
  | explicitOnly => exact h
  | fixed => exact List.mem_append_left _ h

end KoreLean.Registry
