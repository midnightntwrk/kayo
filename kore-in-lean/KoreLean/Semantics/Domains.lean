import KoreLean.Semantics

namespace KoreLean.Builtin

/-- The token relation may be partial or leave multiple readings of a spelling. -/
structure Domain where
  hook : String
  Carrier : Type
  literal : String → Carrier → Prop

structure Representation (d : Domain) (M : Model) (s : KSort) where
  encode : d.Carrier → M.Val
  injective : ∀ a b, encode a = encode b → a = b
  carrier : ∀ z, M.carrier s z ↔ ∃ a, encode a = z
  /-- Outside the literal language, the hook states nothing about the token (t405). -/
  tokens : ∀ t, (∃ a, d.literal t a) → ∀ z, M.token s t z ↔ ∃ a, d.literal t a ∧ encode a = z

def hasHook (attrs : Attrs) (key : String) : Bool :=
  (Builtin.hookStrings attrs).contains key

def Interprets (d : Domain) (sig : Signature) (M : Model) : Prop :=
  ∀ s, sig.sortOK [] s = true → domainName? sig s = some d.hook →
    Nonempty (Representation d M s)

abbrev booleans : Domain := ⟨"BOOL.Bool", Bool, fun t b => t = toString b⟩

theorem Representation.literal_iff {d : Domain} {M : Model} {s : KSort}
    (r : Representation d M s) {t : String} {v : d.Carrier}
    (valid : d.literal t v) (unique : ∀ a, d.literal t a → a = v) (z : M.Val) :
    M.token s t z ↔ r.encode v = z := by
  rw [r.tokens t ⟨v, valid⟩]
  constructor
  · rintro ⟨a, ha, h⟩
    rw [unique a ha] at h
    exact h
  · exact fun h => ⟨v, valid, h⟩

end KoreLean.Builtin
