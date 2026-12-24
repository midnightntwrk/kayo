module

public import KayoPlausible

@[expose] public section
namespace KayoPlausible.Examples

structure TokenBank where
  balance : Nat
  recipient : Nat
  amount : Nat

namespace TokenBank

abbrev funded (s : TokenBank) : Prop := 0 < s.amount ∧ s.amount ≤ s.balance

def deposit (args : Nat × Nat × Nat) : { s // funded s } :=
  let (extra, spare, recipient) := args
  ⟨⟨extra + 1 + spare, recipient, extra + 1⟩, Nat.succ_pos _, Nat.le_add_right _ _⟩

instance : ArbitrarySuchThat funded where
  generate := (some ∘ deposit) <$> arbitrary
  shrink s :=
    let b := s.val
    (shrink (b.amount - 1, b.balance - b.amount, b.recipient)).map deposit

def transfer (inflate : Bool) (s : TokenBank) : Option TokenBank := do
  guard (s.amount ≤ s.balance)
  let credit := if inflate then 2 * s.amount else s.amount
  return { s with balance := s.balance - s.amount, recipient := s.recipient + credit }

def machine (inflate : Bool) : StepGen TokenBank (transfer inflate) where
  initial := (·.map Subtype.val) <$> (ArbitrarySuchThat.generate : Gen (Option { s // funded s }))
  shrinkInitial s :=
    if h : funded s then (shrink (α := { s // funded s }) ⟨s, h⟩).map Subtype.val else []

def supply (s : TokenBank) := s.balance + s.recipient

def render (s t : TokenBank) : String :=
  s!"balance = {s.balance}, recipient = {s.recipient}, amount = {s.amount}, supply {s.supply} → {t.supply}"

def conservation : Property :=
  (machine false).onReachable (fun s t => s.supply == t.supply) render

def inflation : Property :=
  (machine true).onStep (fun s t => some (s.supply == t.supply)) render

end TokenBank

structure Sm83 where
  a : UInt8
  f : UInt8
  pc : UInt16

namespace Sm83

def loadFlags (s : Sm83) : Option Sm83 :=
  some { s with f := s.a, pc := s.pc + 1 }

def registers (args : UInt8 × UInt8 × UInt16) : Sm83 :=
  ⟨args.1, args.2.1 <<< 4, args.2.2⟩

def machine : StepGen Sm83 loadFlags where
  initial := (some ∘ registers) <$> arbitrary
  shrinkInitial s := (shrink (s.a, s.f >>> 4, s.pc)).map registers

def flags : Property :=
  machine.invariant (fun s => s.f &&& 15 == 0)
    (fun s t => s!"a = {s.a}, pc = {s.pc}, f = {s.f} → {t.f}")

end Sm83

def mask (x : UInt64) := x &&& 255

def remainder : Property :=
  forAllWith arbitrary shrink (fun n => s!"n = {n}") (fun n : Int => n.tmod 256 >= 0)

def uncheckedAdd : Property :=
  forAllWith arbitrary
    (fun x => if x > 255 then x % 256 :: shrink x else shrink x)
    (fun x => s!"x = {x}") (fun x : Nat => x.toUInt8 + 1 > x.toUInt8)

structure Example where
  name : String
  law : Property
  expectedWitness : Option String := none

def examples : List Example := [
  { name := "TokenBank supply conservation", law := TokenBank.conservation },
  { name := "U8 masking idempotence", law := forAll fun x => mask (mask x) == mask x },
  { name := "Truncating division reconstruction"
    law := Testable.property (p := ∀ n d : Int, d ≠ 0 → n.tdiv d * d + n.tmod d = n) },
  { name := "TokenBank inflation", law := TokenBank.inflation
    expectedWitness := some "balance = 1, recipient = 0, amount = 1, supply 1 → 2" },
  { name := "Nonnegative truncating remainder", law := remainder
    expectedWitness := some "n = -1" },
  { name := "U8 unchecked addition", law := uncheckedAdd
    expectedWitness := some "x = 255" },
  { name := "Sm83 flags invariant", law := Sm83.flags
    expectedWitness := some "a = 1, pc = 0, f = 0 → 1" }
]

end KayoPlausible.Examples
