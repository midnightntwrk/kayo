import KoreLean.Builtins.Float.Special

/-! Closed fixed-point enclosures of the elementary functions over `Int`.
    A value `n` at scale `w` stands for `n / 2^w`. Every division rounds
    once, and each sum widens its result by a bound on the accumulated
    rounding and on the omitted tail. No host float is consulted. -/

namespace KoreLean.Builtin.BinaryFloat.Ziv

structure Iv where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq, Inhabited

def floorShift (x : Int) (s : Nat) : Int := x >>> s
def ceilShift (x : Int) (s : Nat) : Int := -((-x) >>> s)
def floorDiv (a b : Int) : Int := Int.fdiv a b
def ceilDiv (a b : Int) : Int := -(Int.fdiv (-a) b)

def one (w : Nat) : Int := (2 : Int) ^ w

namespace Iv

def point (n : Int) : Iv := ⟨n,n⟩
def neg (a : Iv) : Iv := ⟨-a.hi,-a.lo⟩
def add (a b : Iv) : Iv := ⟨a.lo + b.lo,a.hi + b.hi⟩
def sub (a b : Iv) : Iv := ⟨a.lo - b.hi,a.hi - b.lo⟩

def scale (n : Int) (a : Iv) : Iv :=
  if 0 ≤ n then ⟨n * a.lo,n * a.hi⟩ else ⟨n * a.hi,n * a.lo⟩

def half (a : Iv) : Iv := ⟨floorShift a.lo 1,ceilShift a.hi 1⟩

def narrow (a : Iv) (s : Nat) : Iv := ⟨floorShift a.lo s,ceilShift a.hi s⟩

def mul (a b : Iv) (w : Nat) : Iv :=
  let p := a.lo * b.lo
  let q := a.lo * b.hi
  let r := a.hi * b.lo
  let s := a.hi * b.hi
  ⟨floorShift (min (min p q) (min r s)) w,ceilShift (max (max p q) (max r s)) w⟩

def divPos (a b : Iv) (w : Nat) : Option Iv :=
  if 0 < b.lo then
    let n := a.lo * one w
    let m := a.hi * one w
    some ⟨min (floorDiv n b.lo) (floorDiv n b.hi),max (ceilDiv m b.lo) (ceilDiv m b.hi)⟩
  else none

def div (a b : Iv) (w : Nat) : Option Iv :=
  if 0 < b.lo then divPos a b w
  else if b.hi < 0 then divPos a.neg b.neg w
  else none

def sqrt (a : Iv) (w : Nat) : Option Iv :=
  if 0 ≤ a.lo then
    some ⟨Int.ofNat (a.lo.toNat * 2 ^ w).sqrt,Int.ofNat ((a.hi.toNat * 2 ^ w).sqrt + 1)⟩
  else none

end Iv

/-- The dyadic `±m * 2^k` at scale `w`. -/
def scaled (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Iv :=
  let s := k + Int.ofNat w
  let v : Iv :=
    if 0 ≤ s then Iv.point (Int.ofNat (m * 2 ^ s.toNat))
    else ⟨floorShift (Int.ofNat m) (-s).toNat,ceilShift (Int.ofNat m) (-s).toNat⟩
  if negative then v.neg else v

def ln2Sum (fuel k p s : Nat) : Nat × Nat × Nat :=
  match fuel with
  | 0 => (s,p,k)
  | fuel + 1 => if p = 0 then (s,p,k) else ln2Sum fuel (k + 1) (p / 9) (s + p / (2 * k + 1))

/-- `ln 2 = 2 * atanh(1/3)`. Each term lies within three units below
    its real value, and the tail is at most `9/8` of its first term. -/
def ln2 (w : Nat) : Iv :=
  let (s,p,k) := ln2Sum (w + 2) 0 (2 * 2 ^ w / 3) 0
  ⟨Int.ofNat s,Int.ofNat (s + 3 * k + 2 * p + 3)⟩

def atanInvSum (q : Nat) (fuel k p : Nat) (s : Int) : Int × Nat × Nat :=
  match fuel with
  | 0 => (s,p,k)
  | fuel + 1 =>
    if p = 0 then (s,p,k)
    else
      let t := Int.ofNat (p / (2 * k + 1))
      atanInvSum q fuel (k + 1) (p / (q * q)) (if k % 2 = 0 then s + t else s - t)

/-- `atan(1/q)` at an integer `q` of at least two, an alternating sum. -/
def atanInv (q w : Nat) : Iv :=
  let (s,p,k) := atanInvSum q (w + 2) 0 (2 ^ w / q) 0
  let e := Int.ofNat (3 * k + p + 3)
  ⟨s - e,s + e⟩

/-- Machin: `pi = 16 * atan(1/5) - 4 * atan(1/239)`. -/
def pi (w : Nat) : Iv := ((atanInv 5 w).scale 16).sub ((atanInv 239 w).scale 4)

def expSum (r : Int) (w : Nat) (fuel k : Nat) (t s : Int) : Int × Int × Nat :=
  match fuel with
  | 0 => (s,t,k)
  | fuel + 1 =>
    if t = 0 then (s,t,k)
    else
      let next := floorDiv (t * r) (Int.ofNat (k + 1) * one w)
      expSum r w fuel (k + 1) next (s + next)

/-- `exp` at a point of magnitude at most one. The term of index `k`
    carries at most `k` units of rounding, and the tail is at most
    twice the first omitted term. -/
def expPoint (r : Int) (w : Nat) : Option Iv :=
  if r.natAbs ≤ 2 ^ w then
    let (s,t,k) := expSum r w (w + 8) 0 (one w) (one w)
    let e := Int.ofNat ((k + 1) * (k + 1) + 2 * (t.natAbs + k) + 2)
    some ⟨s - e,s + e⟩
  else none

def oddSum (r w : Nat) (fuel k t : Nat) (s : Int) : Int × Nat × Nat :=
  match fuel with
  | 0 => (s,t,k)
  | fuel + 1 =>
    if t = 0 then (s,t,k)
    else
      let next := t * r * r / ((2 * k + 2) * (2 * k + 3) * 2 ^ (2 * w))
      oddSum r w fuel (k + 1) next (if k % 2 = 0 then s - Int.ofNat next else s + Int.ofNat next)

def evenSum (r w : Nat) (fuel k t : Nat) (s : Int) : Int × Nat × Nat :=
  match fuel with
  | 0 => (s,t,k)
  | fuel + 1 =>
    if t = 0 then (s,t,k)
    else
      let next := t * r * r / ((2 * k + 1) * (2 * k + 2) * 2 ^ (2 * w))
      evenSum r w fuel (k + 1) next (if k % 2 = 0 then s - Int.ofNat next else s + Int.ofNat next)

/-- `sin` at a point of `[0, 1]`: alternating with decreasing terms. -/
def sinNat (r w : Nat) : Iv :=
  let (s,t,k) := oddSum r w (w + 8) 0 r (Int.ofNat r)
  let e := Int.ofNat (2 * (k + 1) + t + 4)
  ⟨s - e,s + e⟩

/-- `cos` at a point of `[0, 1]`. -/
def cosNat (r w : Nat) : Iv :=
  let (s,t,k) := evenSum r w (w + 8) 0 (2 ^ w) (one w)
  let e := Int.ofNat (2 * (k + 1) + t + 4)
  ⟨s - e,s + e⟩

def sinPoint (r : Int) (w : Nat) : Iv :=
  if 0 ≤ r then sinNat r.toNat w else (sinNat (-r).toNat w).neg

/-- On `[-1, 1]` the sine increases and the cosine is even and
    decreases with the magnitude of its argument. -/
def sinIv (r : Iv) (w : Nat) : Iv := ⟨(sinPoint r.lo w).lo,(sinPoint r.hi w).hi⟩

def cosIv (r : Iv) (w : Nat) : Iv :=
  let a := cosNat r.lo.natAbs w
  let b := cosNat r.hi.natAbs w
  if 0 ≤ r.lo then ⟨b.lo,a.hi⟩
  else if r.hi ≤ 0 then ⟨a.lo,b.hi⟩
  else ⟨min a.lo b.lo,one w⟩

def powerSum (alternate : Bool) (u w : Nat) (fuel k p : Nat) (s : Int) : Int × Nat × Nat :=
  match fuel with
  | 0 => (s,p,k)
  | fuel + 1 =>
    if p = 0 then (s,p,k)
    else
      let t := Int.ofNat (p / (2 * k + 1))
      powerSum alternate u w fuel (k + 1) (p * u * u / 2 ^ (2 * w))
        (if alternate && k % 2 = 1 then s - t else s + t)

/-- `atan` at a point of `[0, 1/2]`. -/
def atanNat (u w : Nat) : Option Iv :=
  if 2 * u ≤ 2 ^ w then
    let (s,p,k) := powerSum true u w (w + 8) 0 u 0
    let e := Int.ofNat (3 * (k + 1) + p + 4)
    some ⟨s - e,s + e⟩
  else none

/-- `atanh` at a point of `[0, 1/4]`: positive terms, and a tail of at
    most `16/15` of its first term. -/
def atanhNat (u w : Nat) : Option Iv :=
  if 4 * u ≤ 2 ^ w then
    let (s,p,k) := powerSum false u w (w + 8) 0 u 0
    some ⟨s - 1,s + Int.ofNat (3 * (k + 1) + 2 * p + 4)⟩
  else none

def atanhPoint (u : Int) (w : Nat) : Option Iv :=
  if 0 ≤ u then atanhNat u.toNat w else (atanhNat (-u).toNat w).map Iv.neg

def halve (u : Iv) (w : Nat) : Option Iv := do
  let root ← ((Iv.point (one w)).add (u.mul u w)).sqrt w
  u.divPos ((Iv.point (one w)).add root) w

/-- `atan(u) = 2 * atan(u / (1 + sqrt(1 + u^2)))`, three times, on a
    part of `[0, 1]`. The arctangent increases. -/
def atanUnit (u : Iv) (w : Nat) : Option Iv := do
  guard (0 ≤ u.lo ∧ u.hi ≤ one w)
  let a ← halve u w
  let b ← halve a w
  let c ← halve b w
  guard (0 ≤ c.lo)
  let low ← atanNat c.lo.toNat w
  let high ← atanNat c.hi.toNat w
  return Iv.scale 8 ⟨low.lo,high.hi⟩

def atanPos (u : Iv) (w : Nat) : Option Iv :=
  if u.hi ≤ one w then atanUnit u w
  else if one w ≤ u.lo then do
    let inverse ← (Iv.point (one w)).divPos u w
    let a ← atanUnit inverse w
    return (pi w).half.sub a
  else do
    let low ← atanUnit ⟨u.lo,one w⟩ w
    let inverse ← (Iv.point (one w)).divPos ⟨one w,u.hi⟩ w
    let a ← atanUnit inverse w
    return ⟨low.lo,((pi w).half.sub a).hi⟩

structure Enclosure where
  lo : Rat
  hi : Rat
  bounded : Bool
  deriving Repr, DecidableEq, Inhabited

def Enclosure.ofIv (a : Iv) (shift : Int) : Enclosure :=
  ⟨(a.lo : Rat) * (2 : Rat)^shift,(a.hi : Rat) * (2 : Rat)^shift,true⟩

def wide (a : Iv) (w : Nat) : Enclosure := .ofIv a (-Int.ofNat w)

/-- `e^x` exceeds `2^x` at a positive `x`. Beyond `2^17` the bound is
    past every format of at most 17 exponent bits and 1024 of precision. -/
def exp (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure :=
  let top := Int.ofNat m.log2 + k
  if 17 ≤ top then
    if negative then some ⟨0,(2 : Rat)^(-(131072 : Int)),true⟩
    else some ⟨(2 : Rat)^(131072 : Int),(2 : Rat)^(131072 : Int),false⟩
  else
    let x := scaled negative m k w
    let log := ln2 w
    let n := floorDiv (2 * x.lo + log.lo) (2 * log.lo)
    let r := x.sub (log.scale n)
    do
      let low ← expPoint r.lo w
      let high ← expPoint r.hi w
      guard (0 < low.lo)
      return .ofIv ⟨low.lo,high.hi⟩ (n - Int.ofNat w)

/-- Reduction modulo `pi/2` at enough bits for the operand's integer
    part. Returns the sine and the cosine. -/
def sinCos (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option (Iv × Iv) :=
  let top := Int.ofNat m.log2 + k
  if 16384 < top then none
  else
    let wide := w + (top + 1).toNat + 4
    let x := scaled negative m k wide
    let quarter := (pi wide).half
    let n := if top < -1 then 0 else floorDiv (2 * x.lo + quarter.lo) (2 * quarter.lo)
    let r := (x.sub (quarter.scale n)).narrow (wide - w)
    if r.lo.natAbs ≤ 2 ^ w ∧ r.hi.natAbs ≤ 2 ^ w then
      let s := sinIv r w
      let c := cosIv r w
      match n % 4 with
      | 0 => some (s,c)
      | 1 => some (c,s.neg)
      | 2 => some (s.neg,c.neg)
      | _ => some (c.neg,s)
    else none

def sin (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure :=
  (sinCos negative m k w).map fun r => wide r.1 w

def cos (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure :=
  (sinCos negative m k w).map fun r => wide r.2 w

def tan (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure := do
  let (s,c) ← sinCos negative m k w
  return wide (← s.div c w) w

def atan (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure := do
  let a ← atanPos (scaled false m k w) w
  return wide (if negative then a.neg else a) w

/-- `ln x = e * ln 2 + 2 * atanh((f - 1) / (f + 1))` at `x = f * 2^e`
    with `f` in `[3/4, 3/2)`. The operand one has the exact value zero
    and is not enclosed here. -/
def log (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure :=
  if negative ∨ m = 0 ∨ (0 ≤ -k ∧ m = 2 ^ (-k).toNat) then none
  else
    let top := Int.ofNat m.log2 + k
    let e := if 3 * 2 ^ m.log2 ≤ 2 * m then top + 1 else top
    let f := scaled false m (k - e) w
    do
      let z ← (f.sub (Iv.point (one w))).divPos (f.add (Iv.point (one w))) w
      let low ← atanhPoint z.lo w
      let high ← atanhPoint z.hi w
      return wide ((Iv.scale 2 ⟨low.lo,high.hi⟩).add ((ln2 w).scale e)) w

def unitMagnitude (m : Nat) (k : Int) : Ordering :=
  if 0 ≤ k then compare (m * 2 ^ k.toNat) 1 else compare m (2 ^ (-k).toNat)

/-- `asin x = atan(x / sqrt((1 - x) * (1 + x)))` inside the unit
    interval, and a quarter turn at its ends. -/
def asin (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure :=
  match unitMagnitude m k with
  | .gt => none
  | .eq =>
    let quarter := (pi w).half
    some (wide (if negative then quarter.neg else quarter) w)
  | .lt => do
    let x := scaled false m k w
    let unit := Iv.point (one w)
    let root ← ((unit.sub x).mul (unit.add x) w).sqrt w
    let a ← atanPos (← x.divPos root w) w
    return wide (if negative then a.neg else a) w

/-- `acos x = 2 * atan(sqrt((1 - x) / (1 + x)))` above minus one, and
    a half turn there. The operand one has the exact value zero and is
    not enclosed here. -/
def acos (negative : Bool) (m : Nat) (k : Int) (w : Nat) : Option Enclosure :=
  match unitMagnitude m k with
  | .gt => none
  | .eq => if negative then some (wide (pi w) w) else none
  | .lt => do
    let x := scaled negative m k w
    let unit := Iv.point (one w)
    let root ← (← (unit.sub x).divPos (unit.add x) w).sqrt w
    return wide (Iv.scale 2 (← atanPos root w)) w

/-- The angle of a point with a positive ordinate `my * 2^ky` and an
    abscissa `mx * 2^kx` that is not negative. -/
def angle (my : Nat) (ky : Int) (mx : Nat) (kx : Int) (w : Nat) : Option Enclosure :=
  if my = 0 then none
  else if mx = 0 then some (wide (pi w).half w)
  else
    let s := Int.ofNat w + ky - kx
    let n : Int := Int.ofNat (if 0 ≤ s then my * 2 ^ s.toNat else my)
    let d : Int := Int.ofNat (if 0 ≤ s then mx else mx * 2 ^ (-s).toNat)
    (atanPos ⟨floorDiv n d,ceilDiv n d⟩ w).map fun a => wide a w

end KoreLean.Builtin.BinaryFloat.Ziv

namespace KoreLean.Builtin.BinaryFloat

inductive Elementary where
  | exp | sin | cos | atan | log | tan | asin | acos
  deriving DecidableEq

namespace Elementary

def key : Elementary → String
  | .exp => "FLOAT.exp"
  | .sin => "FLOAT.sin"
  | .cos => "FLOAT.cos"
  | .atan => "FLOAT.atan"
  | .log => "FLOAT.log"
  | .tan => "FLOAT.tan"
  | .asin => "FLOAT.asin"
  | .acos => "FLOAT.acos"

/-- t725 speaks of the four total operations at every format, and
    t824 of the other four at binary64. -/
def total : Elementary → Bool
  | .exp | .sin | .cos | .atan => true
  | _ => false

def point (op : Elementary) : Point :=
  if op.total then ⟨"float-exp-sin-cos-atan-rounding","kk:t725-float-exp-sin-cos-atan"⟩
  else ⟨"float-transcendental-rounding","kk:t824-float-log-tan-asin-acos-operands"⟩

def enclose (op : Elementary) (negative : Bool) (m : Nat) (k : Int) (w : Nat) :
    Option Ziv.Enclosure :=
  match op with
  | .exp => Ziv.exp negative m k w
  | .sin => Ziv.sin negative m k w
  | .cos => Ziv.cos negative m k w
  | .atan => Ziv.atan negative m k w
  | .log => Ziv.log negative m k w
  | .tan => Ziv.tan negative m k w
  | .asin => Ziv.asin negative m k w
  | .acos => Ziv.acos negative m k w

end Elementary

def logInfinity : Point :=
  ⟨"float-log-infinity","kk:t848-float-log-tan-asin-acos-special-operands"⟩
def angleOrder : Point := ⟨"atan2-argument-order","kk:t532-float-atan2"⟩
def angleRounding : Point := ⟨"float-atan2-irrational-rounding","kk:t532-float-atan2"⟩
def powInexact : Point := ⟨"float-pow-inexact-rounding","kk:t845-float-pow-inexact"⟩

/-- Every real of the enclosure rounds to the datum. Rounding is
    monotone, so the two ends decide it. A value at or above the
    overflow threshold is the infinity, and one of at most half the
    least positive datum the zero. -/
inductive Bracketed (c : Choice) (f : Format) (e : Ziv.Enclosure) : FPNumber → Prop where
  | finite {a : Magnitude} : e.bounded = true → (0 < e.lo ∨ e.hi < 0) →
      Nearest f e.lo.abs a → Nearest f e.hi.abs a →
      Bracketed c f e (f.make (.finite (decide (e.lo < 0)) a.m a.k))
  | overflow {a : Magnitude} : Bound.extremal .largest f a → upper a ≤ e.lo →
      c infinityOrder.key = "ends" → Bracketed c f e (f.make (.infinity false))
  | tiny : e.bounded = true → 0 ≤ e.lo → e.hi ≤ (2 : Rat)^f.base / 2 → 1 < f.p → 1 < f.e →
      c zeroSign.key = "written-sign" → Bracketed c f e (zero f false)

/-- t535, t826 and t845. The power `b^(n/d)` of a positive base is the
    positive real whose `d`-th power is `b^n`. -/
def PowRounded (inexact : Prop) (f : Format) (b : Rat) (n d : Nat) (negative : Bool)
    (x : FPNumber) : Prop :=
  ∃ a : Magnitude, Legal f a ∧ 0 < d ∧
    (a.value ^ d = b ^ n ∨
      (inexact ∧ 0 < lower f a ∧ (lower f a) ^ d < b ^ n ∧ b ^ n < (upper a) ^ d)) ∧
    x = f.make (.finite negative a.m a.k)

end KoreLean.Builtin.BinaryFloat
