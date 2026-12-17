import KoreLean.Builtins.ScalarProof.Tokens
import Init.Data.Rat.Basic
import Init.Data.Nat.Log2

/-! Catalogue stage1-kore-in-k-freeze, t90 (3). All rounding tests use exact rational
    numbers. This fragment covers positive finite magnitudes with at
    least two significand bits and two exponent bits. Thin formats,
    underflows to zero and overflows require separate cases. -/

namespace KoreLean.Builtin.BinaryFloat

structure Format where
  p : Nat
  e : Nat
  deriving DecidableEq, Repr

def formatOf (x : FPNumber) : Format := ⟨x.precision,x.exponentBits⟩

def Format.make (f : Format) (v : FPValue) : FPNumber := ⟨f.p,f.e,v⟩

def Format.minExponent (f : Format) : Int := 2 - (2 : Int) ^ (f.e - 1)
def Format.maxExponent (f : Format) : Int := (2 : Int) ^ (f.e - 1) - 1
def Format.base (f : Format) : Int := f.minExponent - Int.ofNat (f.p - 1)

structure Magnitude where
  m : Nat
  k : Int
  deriving DecidableEq, Repr

def Magnitude.value (a : Magnitude) : Rat := (a.m : Rat) * (2 : Rat)^a.k

abbrev Legal (f : Format) (a : Magnitude) : Prop :=
  1 < f.p ∧ 1 < f.e ∧ 0 < a.m ∧ a.m < 2 ^ f.p ∧
  f.base ≤ a.k ∧ a.k + Int.ofNat (f.p - 1) ≤ f.maxExponent ∧
  (a.k = f.base ∨ 2^(f.p-1) ≤ a.m)

/-- At a power of two the previous spacing is half of the next
    spacing, except at the bottom binade, where subnormals use the
    same spacing as the smallest normal. -/
def previousGap (f : Format) (a : Magnitude) : Rat :=
  if a.m = 2 ^ (f.p - 1) ∧ f.base < a.k then (2 : Rat)^(a.k - 1)
  else (2 : Rat)^a.k

def lower (f : Format) (a : Magnitude) : Rat := a.value - previousGap f a / 2
def upper (a : Magnitude) : Rat := a.value + (2 : Rat)^a.k / 2

/-- Nearest, with both midpoint ties belonging to the even candidate.
    The largest significand is odd, so the overflow threshold is excluded. -/
abbrev Nearest (f : Format) (q : Rat) (a : Magnitude) : Prop :=
  Legal f a ∧ 0 < q ∧
  ((lower f a < q ∧ q < upper a) ∨
    (a.m % 2 = 0 ∧ (q = lower f a ∨ q = upper a)))

def nearestNat (q : Rat) : Nat :=
  let n := q.num.natAbs
  let floor := n / q.den
  let twice := 2 * (n % q.den)
  if q.den < twice ∨ (q.den = twice ∧ floor % 2 = 1) then floor + 1 else floor

/-- A candidate based on the leading bit of the quotient. The final
    check is independent of the quotient estimate and carry logic. -/
def candidate (f : Format) (q : Rat) : Magnitude :=
  let trial := Int.ofNat q.num.natAbs.log2 - Int.ofNat q.den.log2
  let top := if q < (2 : Rat)^trial then trial - 1 else trial
  let unit := max top f.minExponent - Int.ofNat (f.p - 1)
  let m := nearestNat (q / (2 : Rat)^unit)
  if m = 2 ^ f.p then ⟨m / 2,unit + 1⟩ else ⟨m,unit⟩

/-- Resource limit for constructing the grid, including on the literal
    recognition path. Conversion and overflow fallbacks can be stricter. -/
abbrev Format.bounded (f : Format) : Prop := f.p ≤ 16384 ∧ f.e ≤ 18

def nearest? (f : Format) (q : Rat) : Option Magnitude :=
  if f.bounded then
    let a := candidate f q
    if Nearest f q a then some a else none
  else none

theorem nearest_sound {f : Format} {q : Rat} {a : Magnitude}
    (ok : nearest? f q = some a) : Nearest f q a := by
  simp only [nearest?] at ok
  split at ok <;> try contradiction
  split at ok
  next accepted => exact (Option.some.inj ok) ▸ accepted
  next => contradiction

def magnitude? : FPValue → Option Rat
  | .finite _ m k => some (Magnitude.value ⟨m,k⟩)
  | _ => none

def number? : FPValue → Option Rat
  | .finite neg m k =>
    let q := Magnitude.value ⟨m,k⟩
    some (if neg then -q else q)
  | _ => none

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

def forms : Point := ⟨"float-literal-forms","kk:t90-float-literal-forms"⟩
def zeroSign : Point := ⟨"float-zero-literal-sign","kk:t290-float-literal-neg-zero"⟩
def nanSign : Point := ⟨"float-nan-literal-identity","kk:t90-float-literal-forms"⟩
def infinityOrder : Point := ⟨"float-infinity-token-order","kk:t144-float-comparisons"⟩
def aboveLiteral : Point :=
  ⟨"float-literal-above-range","kk:t90-float-literal-forms"⟩
def arithmetic : Point :=
  ⟨"float-inexact-arithmetic-rounding","kk:t804-float-inexact-arithmetic"⟩
def conversion : Point :=
  ⟨"float-inexact-conversion","kk:t142-float-inexact-rounding"⟩
def thinData : Point :=
  ⟨"float-thin-format-finite-data","kk:t525-float-bounds-no-positive-datum"⟩

inductive Form where
  | both | productions | prose

def Form.allowed : Form → Choice → Prop
  | .both, _ => True
  | .productions, c => c forms.key = "productions" ∨ c forms.key = "either-form-value"
  | .prose, c => c forms.key = "prose-form" ∨ c forms.key = "either-form-value"

def Form.enabled : Form → Readings → Bool
  | .both, _ => true
  | .productions, rs => rs.contains (forms.key,"productions") || rs.contains (forms.key,"either-form-value")
  | .prose, rs => rs.contains (forms.key,"prose-form") || rs.contains (forms.key,"either-form-value")

theorem Form.enabled_sound {rs : Readings} {c : Choice} {form : Form}
    (ext : ExtendsReadings c rs) (ok : form.enabled rs = true) : form.allowed c := by
  cases form with
  | both => exact True.intro
  | productions | prose =>
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact .inl (ext _ _ (List.contains_iff_mem.mp h))
    · exact .inr (ext _ _ (List.contains_iff_mem.mp h))

def unsigned? (t : String) : Option Nat :=
  if t.contains '_' then none else t.toNat?

def splitSuffix? (t : String) : Option (String × Format) := do
  let body := t.map fun c => if c = 'P' then 'p' else if c = 'X' then 'x' else c
  match body.splitOn "p" with
  | [s] =>
    if s.endsWith 'f' || s.endsWith 'F' then return ((s.dropEnd 1).copy,⟨24,8⟩)
    if s.endsWith 'd' || s.endsWith 'D' then return ((s.dropEnd 1).copy,⟨53,11⟩)
    return (s,⟨53,11⟩)
  | [s,fmt] =>
    let [p,e] := fmt.splitOn "x" | none
    let n ← unsigned? p
    let m ← unsigned? e
    return (s,⟨n,m⟩)
  | _ => none

def suffix? (t : String) : Option (String × Format) := do
  let (s,f) ← splitSuffix? t
  guard (f.p > 0 ∧ f.e > 0)
  return (s,f)

/-- A power of ten is computed only inside this bound. A literal
    further out is left unread. -/
abbrev exponentLimit : Nat := 100000

def splitExponent? (t : String) : Option (String × Int) := do
  match (t.map (fun c => if c = 'E' then 'e' else c)).splitOn "e" with
  | [s] => return (s,0)
  | [s,e] =>
    let n ← intToken? e
    return (s,n)
  | _ => none

def exponent? (t : String) : Option (String × Int) := do
  let (s,n) ← splitExponent? t
  guard (n.natAbs ≤ exponentLimit)
  return (s,n)

/-- Common forms require no reading. A signed mantissa without an
    integer part belongs only to the prose grammar. Absence of a point
    is admitted only by the production. -/
def decimalParts? (t : String) : Option (Form × Bool × Nat × Int × Nat) := do
  let negative := t.startsWith '-'
  let signed := negative || t.startsWith '+'
  let unsigned := if signed then (t.drop 1).copy else t
  let (mantissa, e) ← splitExponent? unsigned
  match mantissa.splitOn "." with
  | [s] =>
    let n ← unsigned? s
    return (.productions, negative, n, e, 0)
  | [a,b] =>
    let n ← unsigned? (a ++ b)
    let form := if signed && a.isEmpty then Form.prose else .both
    return (form, negative, n, e, b.length)
  | _ => none

def decimal? (t : String) : Option (Form × Bool × Rat) := do
  let (form,neg,n,e,places) ← decimalParts? t
  guard (e.natAbs ≤ exponentLimit ∧ places ≤ exponentLimit)
  return (form, neg, (n : Rat) * (10 : Rat)^(e - Int.ofNat places))

def invalidSyntax (t : String) : Bool :=
  match splitSuffix? t with
  | none => true
  | some (body,_) =>
    match body with
    | "NaN" | "Infinity" | "+Infinity" | "-Infinity" => false
    | _ => (decimalParts? body).isNone

/-- The finite datum with every significand bit set at the top exponent. -/
def largest (f : Format) : Magnitude := ⟨2^f.p - 1, f.maxExponent - Int.ofNat (f.p - 1)⟩

/-- t525 (3) under ieee-encoding. With one bit of precision the positive
    finite data are the powers of two at the normal exponents, and none
    is subnormal. A rational strictly between the midpoints around one
    of them names it. A tie at one bit of precision is not ruled (t141). -/
abbrev ThinNearest (f : Format) (q : Rat) (k : Int) : Prop :=
  f.p = 1 ∧ 1 < f.e ∧ f.minExponent ≤ k ∧ k ≤ f.maxExponent ∧
  (if k = f.minExponent then (2 : Rat)^k / 2 else 3 * (2 : Rat)^k / 4) < q ∧
  q < 3 * (2 : Rat)^k / 2

def thinNearest? (f : Format) (q : Rat) : Option Int :=
  let trial := Int.ofNat q.num.natAbs.log2 - Int.ofNat q.den.log2
  [trial - 1, trial, trial + 1].find? fun k => decide (ThinNearest f q k)

theorem thinNearest_sound {f : Format} {q : Rat} {k : Int}
    (ok : thinNearest? f q = some k) : ThinNearest f q k :=
  of_decide_eq_true (List.find?_some (p := fun k => decide (ThinNearest f q k)) ok)

/-- The operation graph alone need not distinguish concrete data. A
    theory using Float literals in its sentences observes their identity.
    Include sort parameters that can become Float at instantiation.
    KEQUAL and the collection algebras can also observe identity directly
    when Float itself is the K or KItem carrier of a request. -/
def observesLiterals (sig : Signature) : Bool :=
  domainName? sig (.app "SortK" []) == some "FLOAT.Float" ||
  domainName? sig (.app "SortKItem" []) == some "FLOAT.Float" ||
  sig.axioms.any fun f => !f.body.every fun
    | .dv s t => (s.ground && domainName? sig s != some "FLOAT.Float") || invalidSyntax t
    | _ => true

def identityPoint : FPValue → Option (Point × String)
  | .nan => some (nanSign, "one-positive-nan")
  | .finite _ 0 _ => some (zeroSign, "written-sign")
  | _ => none

def Identified (c : Choice) (x : FPNumber) : Prop :=
  ∀ p v, identityPoint x.value = some (p,v) → c p.key = v

def identified (rs : Readings) (x : FPNumber) : Bool :=
  (identityPoint x.value).all fun (p,v) => rs.contains (p.key,v)

theorem identified_sound {c : Choice} {rs : Readings} {x : FPNumber}
    (ext : ExtendsReadings c rs) (ok : identified rs x = true) : Identified c x := by
  intro p v hit
  simp only [identified, hit, Option.all, List.contains_iff_mem] at ok
  exact ext _ _ ok

inductive Raw where
  | decimal (form : Form) (negative : Bool) (q : Rat)
  | scaled (form : Form) (negative : Bool) (n : Nat) (scale : Int)
  | nan
  | infinity (negative : Bool)

def lexical (t : String) : Option (Format × Raw) := do
  let (body, f) ← suffix? t
  match body with
  | "NaN" => return (f,.nan)
  | "Infinity" | "+Infinity" => return (f,.infinity false)
  | "-Infinity" => return (f,.infinity true)
  | _ =>
    let (form,neg,n,e,places) ← decimalParts? body
    let scale := e - Int.ofNat places
    if e.natAbs ≤ exponentLimit ∧ places ≤ exponentLimit then
      return (f,.decimal form neg ((n : Rat) * (10 : Rat)^scale))
    else return (f,.scaled form neg n scale)

theorem validSyntax {t : String} {f : Format} {raw : Raw}
    (ok : lexical t = some (f,raw)) : invalidSyntax t = false := by
  unfold lexical at ok
  obtain ⟨⟨s,g⟩,hs,body⟩ := CheckedCall.bind_some ok
  unfold suffix? at hs
  obtain ⟨⟨u,h⟩,splitAt,rest⟩ := CheckedCall.bind_some hs
  obtain ⟨_,out⟩ := CheckedCall.guard_some rest
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (u,h) = (s,g) from Option.some.inj out)
  simp only at body
  unfold invalidSyntax
  simp only [splitAt]
  split <;> try rfl
  split at body <;> try contradiction
  obtain ⟨_,parts,_⟩ := CheckedCall.bind_some body
  rw [parts]
  rfl

/-- An input descriptor records the written sign of a zero, not a
    decision about its model sign. Only sign-sensitive graphs use t290. -/
def Describes (choice : Choice) (f : Format) : Raw → FPNumber → Prop
  | .nan, x => x = f.make .nan
  | .infinity neg, x => choice infinityOrder.key = "ends" ∧ x = f.make (.infinity neg)
  | .scaled form neg n scale, x =>
    form.allowed choice ∧ 1 < f.p ∧ 1 < f.e ∧
    ((n = 0 ∨ (scale < 0 ∧ Int.ofNat (n.log2 + 1) + scale < f.base)) ∧
      x = f.make (.finite neg 0 0) ∨
      (n ≠ 0 ∧ f.maxExponent < scale ∧ choice aboveLiteral.key = "overflow-to-infinity" ∧
        choice infinityOrder.key = "ends" ∧ x = f.make (.infinity neg)))
  | .decimal form neg q, x =>
    form.allowed choice ∧
    ((q = 0 ∧ x = f.make (.finite neg 0 0)) ∨
      (∃ a : Magnitude, Nearest f q a ∧ x = f.make (.finite neg a.m a.k)) ∨
      (1 < f.p ∧ 1 < f.e ∧ 0 < q ∧ q ≤ (2 : Rat)^f.base / 2 ∧ x = f.make (.finite neg 0 0)) ∨
      (Legal f (largest f) ∧ upper (largest f) ≤ q ∧
        choice aboveLiteral.key = "overflow-to-infinity" ∧ choice infinityOrder.key = "ends" ∧
        x = f.make (.infinity neg)) ∨
      (choice thinData.key = "ieee-encoding" ∧
        ∃ k : Int, ThinNearest f q k ∧ x = f.make (.finite neg 1 k)))

def Reads (choice : Choice) (t : String) (x : FPNumber) : Prop :=
  ∃ f raw, lexical t = some (f,raw) ∧ Describes choice f raw x

def decode (rs : Readings) (f : Format) : Raw → Option FPNumber
  | .nan => some (f.make .nan)
  | .infinity neg =>
    if (infinityOrder.key,"ends") ∈ rs then some (f.make (.infinity neg)) else none
  | .scaled form neg n scale =>
    if form.enabled rs = true ∧ 1 < f.p ∧ 1 < f.e then
      if n = 0 ∨ (scale < 0 ∧ Int.ofNat (n.log2 + 1) + scale < f.base) then
        some (f.make (.finite neg 0 0))
      else if n ≠ 0 ∧ f.maxExponent < scale ∧ (aboveLiteral.key,"overflow-to-infinity") ∈ rs ∧
          (infinityOrder.key,"ends") ∈ rs then some (f.make (.infinity neg))
      else none
    else none
  | .decimal form neg q =>
    if form.enabled rs then
      if q = 0 then some (f.make (.finite neg 0 0))
      else match nearest? f q with
        | some a => some (f.make (.finite neg a.m a.k))
        | none =>
          match (if (thinData.key,"ieee-encoding") ∈ rs then thinNearest? f q else none) with
          | some k => some (f.make (.finite neg 1 k))
          | none =>
            if f.p ≤ 16384 ∧ f.e ≤ 17 then
              if 1 < f.p ∧ 1 < f.e ∧ 0 < q ∧ q ≤ (2 : Rat)^f.base / 2 then
                some (f.make (.finite neg 0 0))
              else if Legal f (largest f) ∧ upper (largest f) ≤ q ∧
                  (aboveLiteral.key,"overflow-to-infinity") ∈ rs ∧ (infinityOrder.key,"ends") ∈ rs then
                some (f.make (.infinity neg))
              else none
            else none
    else none

/-- Conversion and identity observers can sometimes classify an extreme
    scale by inequalities alone, without constructing a power of ten. -/
def Raw.extreme : Raw → Bool
  | .scaled .. => true
  | _ => false

def parseWithScale? (allowScale : Bool) (rs : Readings) (t : String) : Option FPNumber := do
  let (f,raw) ← lexical t
  if f.bounded && (allowScale || !raw.extreme) then decode rs f raw else none

theorem parseWithScale_sound {allowScale : Bool} {choice : Choice} {rs : Readings} {t : String} {x : FPNumber}
    (ext : ExtendsReadings choice rs) (ok : parseWithScale? allowScale rs t = some x) : Reads choice t x := by
  unfold parseWithScale? at ok
  obtain ⟨⟨f,raw⟩, lex, good⟩ := CheckedCall.bind_some ok
  change (if f.bounded && (allowScale || !raw.extreme) then decode rs f raw else none) = some x at good
  split at good <;> try contradiction
  refine ⟨f, raw, lex, ?_⟩
  cases raw with
  | nan => exact (Option.some.inj good).symm
  | infinity neg =>
    rw [decode] at good
    split at good
    next active => exact ⟨ext _ _ active, (Option.some.inj good).symm⟩
    next => contradiction
  | scaled form neg n scale =>
    rw [decode] at good
    split at good
    next ok =>
      refine ⟨Form.enabled_sound ext ok.1,ok.2.1,ok.2.2,?_⟩
      split at good
      next tiny => exact .inl ⟨tiny,(Option.some.inj good).symm⟩
      next =>
        split at good
        next big => exact .inr ⟨big.1,big.2.1,ext _ _ big.2.2.1,ext _ _ big.2.2.2,
          (Option.some.inj good).symm⟩
        next => contradiction
    next => contradiction
  | decimal form neg q =>
    rw [decode] at good
    split at good
    next enabled =>
      refine ⟨Form.enabled_sound ext enabled, ?_⟩
      split at good
      next zero => exact Or.inl ⟨zero, (Option.some.inj good).symm⟩
      next =>
        split at good
        next a rounded =>
          exact Or.inr (Or.inl ⟨a, nearest_sound rounded, (Option.some.inj good).symm⟩)
        next =>
          split at good
          next k thin =>
            split at thin
            next active =>
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ext _ _ active, k, thinNearest_sound thin,
                (Option.some.inj good).symm⟩)))
            next => contradiction
          next =>
            split at good
            next =>
              split at good
              next tiny =>
                exact Or.inr (Or.inr (Or.inl ⟨tiny.1, tiny.2.1, tiny.2.2.1, tiny.2.2.2,
                  (Option.some.inj good).symm⟩))
              next =>
                split at good
                next large =>
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨large.1, large.2.1, ext _ _ large.2.2.1,
                    ext _ _ large.2.2.2, (Option.some.inj good).symm⟩)))
                next => contradiction
            next => contradiction
    next => contradiction

/-- Preserve the exponent limit for the ordinary literal reader. -/
def parse? := parseWithScale? false

theorem parse_sound {choice : Choice} {rs : Readings} {t : String} {x : FPNumber}
    (ext : ExtendsReadings choice rs) (ok : parse? rs t = some x) : Reads choice t x :=
  parseWithScale_sound (allowScale := false) ext ok

end KoreLean.Builtin.BinaryFloat
