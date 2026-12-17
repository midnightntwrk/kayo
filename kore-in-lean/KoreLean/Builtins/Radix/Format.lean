import KoreLean.Builtins.Radix.Numeral

namespace KoreLean.Builtin.Radix

def letterCase : Point :=
  ⟨"base2string-letter-case","kk:t466-string-int-conversions-off-syntax"⟩

abbrev CaseOK (allow : String → Prop) (d : Char) : Prop :=
  (65 ≤ d.toNat ∧ d.toNat ≤ 90 → allow "uppercase") ∧
  (97 ≤ d.toNat ∧ d.toNat ≤ 122 → allow "lowercase")

abbrev Canonical (x : Int) (cs : List Char) : Prop :=
  cs.head? ≠ some '+' ∧ (cs.head? = some '-' ↔ x < 0) ∧
  ((digits cs).head? = some '0' → (digits cs).length = 1)

/-- This specification depends on the positional meaning, sign, first
    digit, and a single global choice of case. It does not prescribe
    an algorithm or a fuel budget. -/
def Writes (c : Choice) (r x : Int) (s : String) : Prop :=
  Reads r s x ∧ Canonical x s.toList ∧
    ∀ d ∈ s.toList, CaseOK (fun v => c letterCase.key = v) d

def letter (upper : Bool) (d : Nat) : Char :=
  Char.ofNat (if d < 10 then 48 + d else (if upper then 65 else 97) + (d - 10))

def render (r : Nat) (upper : Bool) : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel+1, n, acc =>
    let ds := letter upper (n % r) :: acc
    if n < r then ds else render r upper fuel (n / r) ds

def format (r x : Int) (upper : Bool) : String :=
  let ds := render r.toNat upper (x.natAbs.log2 + 1) x.natAbs []
  String.ofList (if x < 0 then '-' :: ds else ds)

abbrev Admitted (rs : Readings) (s : String) : Prop :=
  ∀ d ∈ s.toList, CaseOK (fun v => (letterCase.key,v) ∈ rs) d

theorem certified {rs : Readings} {c : Choice} {r x : Int} {s : String}
    (ext : ExtendsReadings c rs) (valid : parse r s = some x)
    (canonical : Canonical x s.toList) (policy : Admitted rs s) : Writes c r x s := by
  refine ⟨(parse_iff _ _ _).mp valid,canonical,?_⟩
  intro d hd
  have cs := policy d hd
  exact ⟨fun h => ext _ _ (cs.1 h),fun h => ext _ _ (cs.2 h)⟩

/-- Any successful format, even when no letter case is selected,
    round-trips under the parser. -/
theorem Writes.roundTrip {c : Choice} {r x : Int} {s : String}
    (valid : Writes c r x s) : parse r s = some x :=
  (parse_iff r s x).mpr valid.1

end KoreLean.Builtin.Radix
