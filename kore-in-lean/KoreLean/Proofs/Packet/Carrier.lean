import KoreLean.Proofs.Packet.Profile

namespace KoreLean.PacketModel
open Builtin

/-- Constructor application and primitive data inhabit disjoint variants.
    Different sorts of the same scalar kind can share a representation. -/
inductive Value where
  | number (n : Int)
  | bit (b : Bool)
  | text (v : String)
  | node (head : Head) (children : List Value)

/-- Preserve the specified language of literal spellings, including
    equivalent integer spellings outside the canonical execution subset. -/
def leaf (sig : Signature) (s : KSort) (word : String) (z : Value) : Prop :=
  match domainName? sig s with
  | none => False
  | some key =>
    if key = integers.hook then ∃ n, integers.literal word n ∧ Value.number n = z
    else if key = booleans.hook then ∃ b, booleans.literal word b ∧ Value.bit b = z
    else if key = strings.hook then ∃ v, strings.literal word v ∧ Value.text v = z
    else False

inductive Built (sig : Signature) : KSort → Value → Prop where
  | token {s word z} : leaf sig s word z → Built sig s z
  | node {f : Operation} {xs : List Value} :
      isConstructor sig f → f.args.length = xs.length →
      (∀ pair ∈ f.args.zip xs, Built sig pair.1 pair.2) →
      Built sig f.result (.node f.head xs)

def Seeded (sig : Signature) : Prop :=
  ∀ s, sig.sortOK [] s = true → ∃ z, Built sig s z

abbrev Steps := KSort → Value → Value → Prop

def algebra (sig : Signature) (R : Steps) : Model where
  Val := Value
  carrier := Built sig
  rel := fun h xs z => z = Value.node h xs
  token := leaf sig
  step := R

variable {sig : Signature} {s : KSort} {z : Value} {word : String} {R : Steps}

theorem leaf.domain (h : leaf sig s word z) : ∃ key, domainName? sig s = some key := by
  cases found : domainName? sig s with
  | none => simp [leaf, found] at h
  | some key => exact ⟨key, rfl⟩

theorem leaf.base (h : leaf sig s word z) (a : Profile sig) :
    tokenBase sig (algebra sig R) s z := by
  obtain ⟨_, found⟩ := h.domain
  obtain ⟨decl, mem, hooked, root⟩ := (a.domain found).2
  exact ⟨_, mem, decl, rfl, hooked, ⟨[], root⟩, word, h⟩

theorem number (found : domainName? sig s = some integers.hook) :
    leaf sig s word z ↔ ∃ n, integers.literal word n ∧ Value.number n = z := by
  rw [leaf, found] <;> rfl

theorem bit (found : domainName? sig s = some booleans.hook) :
    leaf sig s word z ↔ ∃ b, booleans.literal word b ∧ Value.bit b = z := by
  rw [leaf, found] <;> rfl

theorem text (found : domainName? sig s = some strings.hook) :
    leaf sig s word z ↔ ∃ v, strings.literal word v ∧ Value.text v = z := by
  rw [leaf, found] <;> rfl

/-- No extra values can enter a scalar carrier through a constructor.
    Every scalar value has at least one literal spelling. -/
theorem represents (a : Profile sig) {d : Domain} (hook : domainName? sig s = some d.hook)
    (encode : d.Carrier → Value) (inj : ∀ x y, encode x = encode y → x = y)
    (spell : ∀ v, ∃ t, d.literal t v)
    (meaning : ∀ t z, leaf sig s t z ↔ ∃ v, d.literal t v ∧ encode v = z) :
    Nonempty (Representation d (algebra sig R) s) := by
  refine ⟨⟨encode, inj, ?_, fun t _ z => meaning t z⟩⟩
  intro y
  constructor
  · intro built
    change Built sig s y at built
    cases built with
    | token literal =>
      obtain ⟨v, _, eq⟩ := (meaning _ _).mp literal
      exact ⟨v, eq⟩
    | node ctor _ _ =>
      rw [a.result ctor] at hook
      contradiction
  · rintro ⟨v, rfl⟩
    obtain ⟨t, good⟩ := spell v
    exact Built.token ((meaning t _).mpr ⟨v, good, rfl⟩)

theorem ints (a : Profile sig) : Interprets integers sig (algebra sig R) := by
  intro t _ hook
  exact represents (R := R) (d := integers) a hook Value.number (fun _ _ => Value.number.inj)
    (fun n => ⟨toString n, intToken?_repr n⟩) (fun _ _ => number hook)

theorem bools (a : Profile sig) : Interprets booleans sig (algebra sig R) := by
  intro t _ hook
  exact represents (R := R) (d := booleans) a hook Value.bit (fun _ _ => Value.bit.inj)
    (fun b => ⟨toString b, rfl⟩) (fun _ _ => bit hook)

theorem texts (a : Profile sig) : Interprets strings sig (algebra sig R) := by
  intro t _ hook
  exact represents (R := R) (d := strings) a hook Value.text (fun _ _ => Value.text.inj)
    (fun v => ⟨v, rfl⟩) (fun _ _ => text hook)

end KoreLean.PacketModel
