import KoreLean.Builtins.Float.Elementary

namespace KoreLean.Builtin.BinaryFloat

inductive Binary where
  | add | sub | mul | div
  deriving DecidableEq

def Binary.key : Binary → String
  | .add => "FLOAT.add"
  | .sub => "FLOAT.sub"
  | .mul => "FLOAT.mul"
  | .div => "FLOAT.div"

def Binary.exact (op : Binary) (x y : Rat) : Rat :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

def sumSign : Point := ⟨"float-zero-result-sign", "kk:t143-float-special-operands"⟩
def zeroDivisor : Point := ⟨"float-zero-divisor", "kk:t143-float-special-operands"⟩

def negativeZero : FPValue → Bool
  | .finite true 0 _ => true
  | _ => false

/-- Subtraction changes the sign of the second addend. Exact cancellation
    of nonzero operands always uses positive zero. -/
def negativeSum (op : Binary) (x y : FPValue) : Bool :=
  negativeZero x && match y with
    | .finite sign 0 _ => if op = .sub then !sign else sign
    | _ => false

def dividendSign : FPValue → Option Bool
  | .finite _ 0 _ | .nan => none
  | .finite b _ _ | .infinity b => some b

def divisorPick (x : FPValue) : String :=
  if (dividendSign x).isSome then "signed-limits" else "nan-and-negative-zero"

inductive Unary where
  | neg | abs | floor | ceil | trunc
  deriving DecidableEq

def Unary.key : Unary → String
  | .neg => "FLOAT.neg"
  | .abs => "FLOAT.abs"
  | .floor => "FLOAT.floor"
  | .ceil => "FLOAT.ceil"
  | .trunc => "FLOAT.trunc"

def Unary.exact (op : Unary) (x : Rat) : Rat :=
  match op with
  | .neg => -x
  | .abs => x.abs
  | .floor => x.floor
  | .ceil => x.ceil
  | .trunc => if x < 0 then (x.ceil : Rat) else (x.floor : Rat)

/-- A nonzero finite answer. An exact answer does not depend on a
    reading. Inexact ones require the corresponding rounding choice. -/
def Rounded (inexact : Prop) (f : Format) (q : Rat) (x : FPNumber) : Prop :=
  ∃ a : Magnitude, Nearest f q.abs a ∧ (q.abs = a.value ∨ inexact) ∧
    x = f.make (.finite (decide (q < 0)) a.m a.k)

def infiniteOperand : Point :=
  ⟨"float-arith-infinite-operand","kk:t849-float-arith-infinite-operand"⟩
def infiniteDivisor : Point :=
  ⟨"float-arith-infinite-divisor","kk:t849-float-arith-infinite-operand"⟩
def floorInfinity : Point := ⟨"float-floor-infinity","kk:t143-float-special-operands"⟩
def selectInfinity : Point :=
  ⟨"float-max-min-infinite-operand","kk:t846-float-max-min-special-operands"⟩
def rootInexact : Point := ⟨"float-root-inexact-rounding","kk:t843-float-root-inexact"⟩
def rootZero : Point := ⟨"float-root-zero-sign","kk:t819-float-root-off-domain"⟩
def rootInfinity : Point :=
  ⟨"float-root-infinite-operand","kk:t844-float-root-special-operands"⟩
def remZero : Point :=
  ⟨"float-rem-zero-result-sign","kk:t809-float-rem-special-operands"⟩
def remInfinity : Point :=
  ⟨"float-rem-infinite-divisor","kk:t809-float-rem-special-operands"⟩

/-- t849 (3), (4). The end a sum or difference with an infinite term
    tends to. Opposite ends are the point indeterminate. -/
def sumLimit? (op : Binary) : FPValue → FPValue → Option Bool
  | .infinity a, .finite _ _ _ => some a
  | .finite _ _ _, .infinity b => some (if op = .sub then !b else b)
  | .infinity a, .infinity b =>
    if a = (if op = .sub then !b else b) then some a else none
  | _, _ => none

/-- t849 (3), (4). A zero factor, a zero divisor and an infinite
    divisor belong to other points. -/
def productLimit? (op : Product) : FPValue → FPValue → Option Bool
  | .infinity a, .finite b m _ => if m = 0 then none else some (a ^^ b)
  | .finite a m _, .infinity b => if op = .mul ∧ m ≠ 0 then some (a ^^ b) else none
  | .infinity a, .infinity b => if op = .mul then some (a ^^ b) else none
  | _, _ => none

def infinite : FPValue → Bool
  | .infinity _ => true
  | _ => false

def zeroValue : FPValue → Bool
  | .finite _ 0 _ => true
  | _ => false

def Select.above : Select → Numeric → Numeric → Prop
  | .larger, a, b => b.below a
  | .smaller, a, b => a.below b

instance (op : Select) (a b : Numeric) : Decidable (op.above a b) := by
  cases op <;> unfold Select.above <;> infer_instance

/-- t522 and t843. The positive root lies strictly between the two
    rounding boundaries of the datum. A midpoint is never a root of a
    datum at a degree above one, so no tie arises. -/
def RootRounded (inexact : Prop) (f : Format) (q : Rat) (n : Nat) (x : FPNumber) : Prop :=
  ∃ a : Magnitude, Legal f a ∧ 0 < n ∧
    (a.value ^ n = q.abs ∨
      (inexact ∧ 0 < lower f a ∧ (lower f a) ^ n < q.abs ∧ q.abs < (upper a) ^ n)) ∧
    x = f.make (.finite (decide (q < 0)) a.m a.k)

/-- t146. At a quotient halfway between two integers the even one. -/
def NearestInteger (q : Rat) (n : Int) : Prop :=
  (q - (n : Rat)).abs < (1 : Rat)/2 ∨ ((q - (n : Rat)).abs = (1 : Rat)/2 ∧ n % 2 = 0)

def arithNaN : Point := ⟨"float-arith-nan-operand","kk:t837-float-arith-nan-operand"⟩
def absNaN : Point := ⟨"float-abs-nan","kk:t143-float-special-operands"⟩
def negNaN : Point := ⟨"float-neg-nan","kk:t143-float-special-operands"⟩
def remNaN : Point := ⟨"float-rem-nan-operand","kk:t809-float-rem-special-operands"⟩
def remDivisor : Point := ⟨"float-rem-zero-divisor","kk:t809-float-rem-special-operands"⟩
def remDividend : Point :=
  ⟨"float-rem-infinite-dividend","kk:t809-float-rem-special-operands"⟩
def indeterminate : Point :=
  ⟨"float-arith-indeterminate","kk:t849-float-arith-infinite-operand"⟩
def zeroTimesInfinity : Point :=
  ⟨"float-zero-times-infinity","kk:t849-float-arith-infinite-operand"⟩
def selectNaN : Point :=
  ⟨"float-max-min-nan-operand","kk:t846-float-max-min-special-operands"⟩
def rootNaN : Point := ⟨"float-root-nan-operand","kk:t844-float-root-special-operands"⟩
def roundNaN : Point := ⟨"float-round-nan-operand","kk:t847-float-round-special-operands"⟩
def functionNaN : Point :=
  ⟨"float-transcendental-nan-operand","kk:t848-float-log-tan-asin-acos-special-operands"⟩
def mixedFormats : Point := ⟨"float-arith-mixed-formats","kk:t145-float-arith-two-formats"⟩
def formatField : Point :=
  ⟨"float-format-nonpositive-field","kk:t442-float-nonpositive-format-field"⟩
def minOffDomain : Point :=
  ⟨"float-min-value-off-domain","kk:t525-float-bounds-no-positive-datum"⟩

def Data.format? : Data → Option Format
  | .fp x => some (formatOf x)
  | .spread (.anyNaN f) => some f
  | _ => none

def Data.isNaN : Data → Bool
  | .fp x => decide (x.value = .nan)
  | .spread (.anyNaN _) => true
  | _ => false

/-- Two operands of one format, one of them a NaN. -/
abbrev NaNPair (a b : Data) (f : Format) : Prop :=
  a.format? = some f ∧ b.format? = some f ∧ (a.isNaN = true ∨ b.isNaN = true)

/-- The answer a reading gives where it names a NaN of the format or none. -/
abbrev NaNOrNone (c : Choice) (p : Point) (yes no : String) (f : Format) (k : Spread) : Prop :=
  (c p.key = yes ∧ k = .nan f) ∨ (c p.key = no ∧ k = .none)

def arithKeys : List String := ["FLOAT.add","FLOAT.sub","FLOAT.mul","FLOAT.div","FLOAT.pow"]
def mixedKeys : List String :=
  ["FLOAT.add","FLOAT.sub","FLOAT.mul","FLOAT.div","FLOAT.rem","FLOAT.pow","FLOAT.atan2"]
def integralKeys : List String := ["FLOAT.floor","FLOAT.ceil","FLOAT.trunc"]

/-- Rows whose answer names no single datum: none, a NaN of a format,
    or a zero of unstated sign. Each holds under its reading only. -/
inductive Unnamed (c : Choice) : String → List Data → Spread → Prop where
  | arith {key : String} {a b : Data} {f k} : key ∈ arithKeys → NaNPair a b f →
      ((c arithNaN.key = "nan-propagates" ∨
          (c arithNaN.key = "unit-power-one" ∧ key ≠ "FLOAT.pow")) ∧ k = .nan f ∨
        c arithNaN.key = "nan-no-value" ∧ k = .none) →
      Unnamed c key [a,b] k
  | abs {a : Data} {f} : a.format? = some f → a.isNaN = true → c absNaN.key = "abs-nan" →
      Unnamed c "FLOAT.abs" [a] (.nan f)
  | neg {a : Data} {f} : a.format? = some f → a.isNaN = true → c negNaN.key = "neg-nan" →
      Unnamed c "FLOAT.neg" [a] (.nan f)
  | remNaN {a b : Data} {f k} : NaNPair a b f →
      NaNOrNone c remNaN "nan-operand-nan" "nan-operand-no-value" f k →
      Unnamed c "FLOAT.rem" [a,b] k
  | remZero {x y : FPNumber} {s m i t j k} : x.value = .finite s m i → y.value = .finite t 0 j →
      formatOf x = formatOf y →
      NaNOrNone c remDivisor "zero-divisor-nan" "zero-divisor-no-value" (formatOf x) k →
      Unnamed c "FLOAT.rem" [.fp x,.fp y] k
  | remInfinite {x y : FPNumber} {s k} : x.value = .infinity s → y.value ≠ .nan →
      zeroValue y.value = false →
      formatOf x = formatOf y → c infinityOrder.key = "ends" →
      NaNOrNone c remDividend "infinite-dividend-nan" "infinite-dividend-no-value" (formatOf x) k →
      Unnamed c "FLOAT.rem" [.fp x,.fp y] k
  | remDivisor {x y : FPNumber} {s m i t} : x.value = .finite s m i → y.value = .infinity t →
      formatOf x = formatOf y → c infinityOrder.key = "ends" →
      c remInfinity.key = "infinite-divisor-no-value" →
      Unnamed c "FLOAT.rem" [.fp x,.fp y] .none
  | indeterminate (op : Binary) {x y : FPNumber} :
      infinite x.value = true → infinite y.value = true → formatOf x = formatOf y →
      ((op = .add ∨ op = .sub) ∧ sumLimit? op x.value y.value = none ∨ op = .div) →
      c infinityOrder.key = "ends" → c indeterminate.key = "indeterminate-nan" →
      Unnamed c op.key [.fp x,.fp y] (.nan (formatOf x))
  | zeroTimesInfinity {x y : FPNumber} :
      (zeroValue x.value = true ∧ infinite y.value = true ∨
        infinite x.value = true ∧ zeroValue y.value = true) → formatOf x = formatOf y →
      c infinityOrder.key = "ends" → c zeroTimesInfinity.key = "indeterminate-nan" →
      Unnamed c "FLOAT.mul" [.fp x,.fp y] (.nan (formatOf x))
  | zeroDivisor {x y : FPNumber} {s m i t j} : x.value = .finite s m i → y.value = .finite t 0 j →
      formatOf x = formatOf y →
      (c zeroDivisor.key = "per-case" ∧ m = 0 ∨ c zeroDivisor.key = "nan-and-negative-zero") →
      Unnamed c "FLOAT.div" [.fp x,.fp y] (.nan (formatOf x))
  | select (op : Select) {a b : Data} {f k} : NaNPair a b f →
      NaNOrNone c selectNaN "nan-propagates" "nan-no-value" f k →
      Unnamed c op.key [a,b] k
  | root {a : Data} {f k} (n : Int) : a.format? = some f → a.isNaN = true → 0 < n →
      NaNOrNone c rootNaN "nan-propagates" "nan-no-value" f k →
      Unnamed c "FLOAT.root" [a,.int n] k
  | round {a : Data} {f k} (p e : Int) : a.format? = some f → a.isNaN = true → 0 < p → 0 < e →
      NaNOrNone c roundNaN "nan-propagates" "nan-no-value" ⟨p.toNat,e.toNat⟩ k →
      Unnamed c "FLOAT.round" [a,.int p,.int e] k
  | function (op : Elementary) {a : Data} {k} : op.total = false →
      a.format? = some ⟨53,11⟩ → a.isNaN = true →
      NaNOrNone c functionNaN "nan-propagates" "nan-no-value" ⟨53,11⟩ k →
      Unnamed c op.key [a] k
  | bound (op : Bound) (p e : Int) : (p ≤ 0 ∨ e ≤ 0) → c formatField.key = "no-value" →
      Unnamed c op.key [.int p,.int e] .none
  | integer (n p e : Int) : (p ≤ 0 ∨ e ≤ 0) → c formatField.key = "no-value" →
      Unnamed c "FLOAT.int2float" [.int n,.int p,.int e] .none
  | roundField {a : Data} (p e : Int) : a.format? ≠ none → (p ≤ 0 ∨ e ≤ 0) →
      c formatField.key = "no-value" →
      Unnamed c "FLOAT.round" [a,.int p,.int e] .none
  | thinMin : c minOffDomain.key = "no-value" →
      Unnamed c "FLOAT.minValue" [.int 1,.int 1] .none
  | totalZero (op : Elementary) {x : FPNumber} {s i} : (op = .sin ∨ op = .atan) →
      x.value = .finite s 0 i → c zeroSign.key = "written-sign" →
      c op.point.key = "nearest-even" →
      Unnamed c op.key [.fp x] (.zero (formatOf x))
  | functionZero (op : Elementary) {x : FPNumber} {a : Rat} :
      ((op = .tan ∨ op = .asin) ∧ a = 0 ∨ (op = .log ∨ op = .acos) ∧ a = 1) →
      number? x.value = some a → formatOf x = ⟨53,11⟩ → c zeroSign.key = "written-sign" →
      c op.point.key = "nearest-even" →
      Unnamed c op.key [.fp x] (.zero (formatOf x))
  | integral (op : Unary) {x : FPNumber} {a : Rat} : op.key ∈ integralKeys →
      number? x.value = some a → op.exact a = 0 → c zeroSign.key = "written-sign" →
      Unnamed c op.key [.fp x] (.zero (formatOf x))
  | angle {first second y x : FPNumber} {s i mx kx} :
      ((c angleOrder.key = "ordinate-first" ∧ y = first ∧ x = second) ∨
       (c angleOrder.key = "abscissa-first" ∧ x = first ∧ y = second)) →
      y.value = .finite s 0 i → x.value = .finite false mx kx → mx ≠ 0 →
      formatOf x = formatOf y → c zeroSign.key = "written-sign" →
      Unnamed c "FLOAT.atan2" [.fp first,.fp second] (.zero (formatOf y))

/-- t145. An operand brought into another format keeps its value. -/
def Moved (x : FPNumber) (f : Format) (z : FPNumber) : Prop :=
  formatOf z = f ∧ match x.value with
    | .finite s m k => (m = 0 ∧ z.value = .finite s 0 0) ∨
        ∃ a : Magnitude, Legal f a ∧ a.value = Magnitude.value ⟨m,k⟩ ∧
          z.value = .finite s a.m a.k
    | v => z.value = v

def inputPrecision : Point :=
  ⟨"floatformat-input-precision","kk:t472-floatformat-mpfr-precision"⟩
def exponentDigits : Point :=
  ⟨"floatformat-exponent-digits","kk:t472-floatformat-mpfr-precision"⟩
def printedZeroSign : Point :=
  ⟨"floatformat-negative-zero-sign","kk:t472-floatformat-mpfr-precision"⟩

/-- t470. No string with another character, and not the empty string,
    is in Float's syntax under either reading of t90. -/
def literalChars : List Char := "0123456789.+-eEfFdDpPxXNaIinty".toList

def offSyntax (t : String) : Bool :=
  t.isEmpty || t.toList.any (fun ch => !literalChars.contains ch)

/-- The least number of decimal digits whose power reaches `2^p`. -/
def decimalDigits (p : Nat) : Nat :=
  go p 0
where
  go : Nat → Nat → Nat
    | 0, d => d
    | fuel + 1, d => if 2 ^ p ≤ 10 ^ d then d else go fuel (d + 1)

/-- t472 (4). The digits `N` and exponent `E` of a positive value at
    `D` digits after the point, rounded to nearest with ties to even. -/
def Scientific (D : Nat) (q : Rat) (N : Nat) (E : Int) : Prop :=
  (q = 0 ∧ N = 0 ∧ E = 0) ∨
  ∃ e : Int, ∃ M : Int, (10 : Rat)^e ≤ q ∧ q < (10 : Rat)^(e + 1) ∧
    NearestInteger (q / (10 : Rat)^(e - (D : Int))) M ∧
    ((M < (10 : Int)^(D + 1) ∧ (N : Int) = M ∧ E = e) ∨
     (M = (10 : Int)^(D + 1) ∧ N = 10 ^ D ∧ E = e + 1))

def padLeft (n : Nat) (s : String) : String :=
  String.ofList (List.replicate (n - s.length) '0') ++ s

def scientificText (negative upper : Bool) (D N : Nat) (E : Int) : String :=
  let digits := padLeft (D + 1) (toString N)
  (if negative then "-" else "") ++ (digits.take 1).copy ++ "." ++ (digits.drop 1).copy ++
    (if upper then "E" else "e") ++ (if E < 0 then "-" else "+") ++ padLeft 2 (toString E.natAbs)

/-- The conversion letters this graph speaks of, lower or upper case. -/
def letter? (fmt : String) : Option Bool :=
  match fmt with
  | "%Re" | "%Rf" | "%Rg" | "%Ra" => some false
  | "%RE" | "%RF" | "%RG" | "%RA" => some true
  | _ => none

/-- t472 and t90 (3). Text answers of floatFormat without flags,
    width or precision. -/
inductive Formatted (c : Choice) : FPNumber → String → String → Prop where
  | nan {x : FPNumber} {fmt : String} {upper : Bool} : x.value = .nan →
      c nanSign.key = "one-positive-nan" → letter? fmt = some upper →
      Formatted c x fmt (if upper then "NAN" else "nan")
  | infinity {x : FPNumber} {fmt : String} {upper b : Bool} : x.value = .infinity b →
      c infinityOrder.key = "ends" → letter? fmt = some upper →
      Formatted c x fmt ((if b then "-" else "") ++ if upper then "INF" else "inf")
  | hexZero {x : FPNumber} {fmt : String} {s : Bool} {k : Int} :
      x.value = .finite s 0 k → (fmt = "%Ra" ∨ fmt = "%RA") →
      c zeroSign.key = "written-sign" → (s = false ∨ c printedZeroSign.key = "negative-sign") →
      Formatted c x fmt ((if s then "-" else "") ++ if fmt = "%RA" then "0X0P+0" else "0x0p+0")
  | scientific {x : FPNumber} {fmt : String} {upper s : Bool} {m : Nat} {k : Int} {N : Nat} {E : Int} :
      x.value = .finite s m k → (fmt = "%Re" ∧ upper = false ∨ fmt = "%RE" ∧ upper = true) →
      c inputPrecision.key = "own-precision" → c exponentDigits.key = "two-digit" →
      (m ≠ 0 ∨ c zeroSign.key = "written-sign" ∧ (s = false ∨ c printedZeroSign.key = "negative-sign")) →
      Scientific (decimalDigits x.precision) (Magnitude.value ⟨m,k⟩) N E →
      Formatted c x fmt (scientificText s upper (decimalDigits x.precision) N E)

/-- t140, t142, t144, t247, t804. Graphs concern mathematical operands.
    In particular, equality of exact results never calls the literal
    reader, printer, classifier or nearest-candidate generator. -/
inductive Graph (c : Choice) : String → List Data → Data → Prop where
  | special {key xs result} : Special c key xs result → Graph c key xs result
  | conversionOf {key xs result} : Conversion c key xs result → Graph c key xs result
  | observation {key : String} {x d} :
      Observation c key x d → Graph c key [.fp x] d
  | compare (op : Compare) (x y : FPNumber) {b : Bool} :
      (b = true ↔ op.holds (numeric x.value) (numeric y.value)) →
      Graph c op.key [.fp x,.fp y] (.bool b)
  | sumZero (op : Binary) {x y : FPNumber} {a b : Rat} :
      (op = .add ∨ op = .sub) → number? x.value = some a → number? y.value = some b →
      formatOf x = formatOf y → op.exact a b = 0 → c zeroSign.key = "written-sign" →
      c sumSign.key = "per-case" →
      Graph c op.key [.fp x,.fp y] (.fp (zero (formatOf x) (negativeSum op x.value y.value)))
  | divideZero {x y : FPNumber} {a b k} :
      dividendSign x.value = some a → y.value = .finite b 0 k → formatOf x = formatOf y →
      c zeroSign.key = "written-sign" → c infinityOrder.key = "ends" →
      (c zeroDivisor.key = "per-case" ∨ c zeroDivisor.key = "signed-limits") →
      Graph c "FLOAT.div" [.fp x,.fp y] (.fp ((formatOf x).make (.infinity (a ^^ b))))
  | binary (op : Binary) {x y : FPNumber} {a b : Rat} {z : FPNumber} :
      number? x.value = some a → number? y.value = some b →
      formatOf x = formatOf y → (op = .div → b ≠ 0) →
      Rounded (c arithmetic.key = "nearest-even") (formatOf x) (op.exact a b) z →
      Graph c op.key [.fp x,.fp y] (.fp z)
  | unary (op : Unary) {x : FPNumber} {a : Rat} {z : FPNumber} :
      number? x.value = some a → Rounded False (formatOf x) (op.exact a) z →
      Graph c op.key [.fp x] (.fp z)
  | integer (n p e : Int) {z : FPNumber} : 1 < p → 1 < e →
      Rounded (c conversion.key = "nearest-even") ⟨p.toNat,e.toNat⟩ (n : Rat) z →
      Graph c "FLOAT.int2float" [.int n,.int p,.int e] (.fp z)
  | round (x : FPNumber) (p e : Int) {a : Rat} {z : FPNumber} :
      number? x.value = some a → 1 < p → 1 < e →
      Rounded (c conversion.key = "nearest-even") ⟨p.toNat,e.toNat⟩ a z →
      Graph c "FLOAT.round" [.fp x,.int p,.int e] (.fp z)
  | infiniteSum (op : Binary) {x y : FPNumber} {s : Bool} :
      (op = .add ∨ op = .sub) → formatOf x = formatOf y →
      sumLimit? op x.value y.value = some s → c infinityOrder.key = "ends" →
      c infiniteOperand.key = "infinity-limit" →
      Graph c op.key [.fp x,.fp y] (.fp ((formatOf x).make (.infinity s)))
  | infiniteProduct (op : Product) {x y : FPNumber} {s : Bool} :
      formatOf x = formatOf y → productLimit? op x.value y.value = some s →
      c infinityOrder.key = "ends" → c infiniteOperand.key = "infinity-limit" →
      Graph c op.key [.fp x,.fp y] (.fp ((formatOf x).make (.infinity s)))
  | infiniteDivisor {x y : FPNumber} {a b m k out} :
      x.value = .finite a m k → y.value = .infinity b → formatOf x = formatOf y →
      c infinityOrder.key = "ends" → c zeroSign.key = "written-sign" →
      ((c infiniteDivisor.key = "limit-signed-zero" ∧ out = (a ^^ b)) ∨
       (c infiniteDivisor.key = "limit-positive-zero" ∧ out = false)) →
      Graph c "FLOAT.div" [.fp x,.fp y] (.fp (zero (formatOf x) out))
  | floorInfinity {x : FPNumber} {b} : x.value = .infinity b →
      c infinityOrder.key = "ends" → c floorInfinity.key = "signed-limits" →
      Graph c "FLOAT.floor" [.fp x] (.fp ((formatOf x).make (.infinity b)))
  | selectInfinity (op : Select) {x y z : FPNumber} :
      (infinite x.value = true ∨ infinite y.value = true) → x.value ≠ .nan → y.value ≠ .nan →
      formatOf x = formatOf y → c infinityOrder.key = "ends" →
      c selectInfinity.key = "order-extends" →
      (zeroValue z.value = false ∨ c zeroSign.key = "written-sign") →
      ((op.above (numeric x.value) (numeric y.value) ∧ z = x) ∨
       (op.above (numeric y.value) (numeric x.value) ∧ z = y) ∨ (x = y ∧ z = x)) →
      Graph c op.key [.fp x,.fp y] (.fp z)
  | root (x : FPNumber) (n : Int) {a : Rat} {z : FPNumber} :
      number? x.value = some a → a ≠ 0 → 0 < n → (0 < a ∨ n % 2 = 1) →
      RootRounded (c rootInexact.key = "nearest-even") (formatOf x) a n.toNat z →
      Graph c "FLOAT.root" [.fp x,.int n] (.fp z)
  | rootZero (x : FPNumber) (n : Int) {b k out} : x.value = .finite b 0 k → 0 < n →
      c zeroSign.key = "written-sign" →
      ((c rootZero.key = "operand-sign" ∧ out = b) ∨
       (c rootZero.key = "exact-value-sign" ∧ out = false)) →
      Graph c "FLOAT.root" [.fp x,.int n] (.fp (zero (formatOf x) out))
  | rootInfinity (x : FPNumber) (n : Int) {b} : x.value = .infinity b → 0 < n →
      (b = false ∨ n % 2 = 1) → c infinityOrder.key = "ends" →
      c rootInfinity.key = "infinity-limit" →
      Graph c "FLOAT.root" [.fp x,.int n] (.fp ((formatOf x).make (.infinity b)))
  | rem {x y z : FPNumber} {a b : Rat} (n : Int) :
      number? x.value = some a → number? y.value = some b → formatOf x = formatOf y →
      b ≠ 0 → NearestInteger (a / b) n → a - (n : Rat) * b ≠ 0 →
      Rounded False (formatOf x) (a - (n : Rat) * b) z →
      Graph c "FLOAT.rem" [.fp x,.fp y] (.fp z)
  | remZero {x y : FPNumber} {a b : Rat} (n : Int) {s m k out} :
      x.value = .finite s m k → number? x.value = some a → number? y.value = some b →
      formatOf x = formatOf y → b ≠ 0 → NearestInteger (a / b) n →
      a - (n : Rat) * b = 0 → c zeroSign.key = "written-sign" →
      ((c remZero.key = "dividend-sign" ∧ out = s) ∨
       (c remZero.key = "positive-zero" ∧ out = false)) →
      Graph c "FLOAT.rem" [.fp x,.fp y] (.fp (zero (formatOf x) out))
  | remInfinity {x y : FPNumber} {s m k b} :
      x.value = .finite s m k → y.value = .infinity b → formatOf x = formatOf y →
      (m ≠ 0 ∨ c zeroSign.key = "written-sign") → c infinityOrder.key = "ends" →
      c remInfinity.key = "infinite-divisor-dividend" →
      Graph c "FLOAT.rem" [.fp x,.fp y] (.fp x)
  | elementary (op : Elementary) {x z : FPNumber} {neg m k} {w : Nat} {e : Ziv.Enclosure} :
      x.value = .finite neg m k → m ≠ 0 → (op.total = true ∨ formatOf x = ⟨53,11⟩) →
      op.enclose neg m k w = some e → Bracketed c (formatOf x) e z →
      c op.point.key = "nearest-even" → Graph c op.key [.fp x] (.fp z)
  | unit (op : Elementary) {x : FPNumber} {b k} {a : Magnitude} :
      x.value = .finite b 0 k → (op = .exp ∨ op = .cos) → Legal (formatOf x) a →
      a.value = 1 → Graph c op.key [.fp x] (.fp ((formatOf x).make (.finite false a.m a.k)))
  | logInfinity {x : FPNumber} : x.value = .infinity false → formatOf x = ⟨53,11⟩ →
      c infinityOrder.key = "ends" → c logInfinity.key = "infinity-limit" →
      Graph c "FLOAT.log" [.fp x] (.fp ((formatOf x).make (.infinity false)))
  | angle {first second y x z : FPNumber} {my ky mx kx} {w : Nat} {e : Ziv.Enclosure} :
      ((c angleOrder.key = "ordinate-first" ∧ y = first ∧ x = second) ∨
       (c angleOrder.key = "abscissa-first" ∧ x = first ∧ y = second)) →
      y.value = .finite false my ky → x.value = .finite false mx kx → my ≠ 0 →
      formatOf x = formatOf y → Ziv.angle my ky mx kx w = some e →
      Bracketed c (formatOf y) e z → c angleRounding.key = "nearest-even" →
      Graph c "FLOAT.atan2" [.fp first,.fp second] (.fp z)
  | pow {x y z : FPNumber} {a g : Rat} :
      number? x.value = some a → number? y.value = some g → formatOf x = formatOf y →
      0 < g → (0 < a ∨ (a < 0 ∧ g.den = 1)) →
      PowRounded (c powInexact.key = "nearest-even") (formatOf x) a.abs g.num.toNat g.den
        (decide (a < 0) && decide (g.num % 2 = 1)) z →
      Graph c "FLOAT.pow" [.fp x,.fp y] (.fp z)
  | integralAbove (op : Unary) {x : FPNumber} {a : Rat} {max : Magnitude} {out : FPValue} :
      (op = .floor ∨ op = .ceil) → number? x.value = some a →
      Bound.extremal .largest (formatOf x) max → upper max ≤ (op.exact a).abs →
      ((c aboveRange.key = "overflow-to-infinity" ∧ c infinityOrder.key = "ends" ∧
          out = .infinity (decide (op.exact a < 0))) ∨
       (c aboveRange.key = "nearest-finite" ∧
          out = .finite (decide (op.exact a < 0)) max.m max.k)) →
      Graph c op.key [.fp x] (.fp ((formatOf x).make out))

  | unnamed {key xs k} : Unnamed c key xs k → Graph c key xs (.spread k)
  | nanTest (f : Format) : Graph c "FLOAT.isNaN" [.spread (.anyNaN f)] (.bool true)
  | nanFirst (op : Compare) (f : Format) {b : Data} : b.format? ≠ none →
      Graph c op.key [.spread (.anyNaN f),b] (.bool false)
  | nanSecond (op : Compare) (x : FPNumber) (f : Format) :
      Graph c op.key [.fp x,.spread (.anyNaN f)] (.bool false)
  | string2float {t : String} {x : FPNumber} : Reads c t x → x.value ≠ .nan →
      (zeroValue x.value = false ∨ c zeroSign.key = "written-sign") →
      Graph c "STRING.string2float" [.text t] (.fp x)
  | namedNaN {t : String} {f : Format} : lexical t = some (f,.nan) →
      c nanSign.key = "one-positive-nan" →
      Graph c "STRING.string2float" [.text t] (.fp (f.make .nan))
  | string2nan {t : String} {f : Format} : lexical t = some (f,.nan) →
      Graph c "STRING.string2float" [.text t] (.spread (.nan f))
  | offSyntax {t : String} : offSyntax t = true →
      Graph c "STRING.string2float" [.text t] (.spread .none)
  | floatFormat {x : FPNumber} {fmt t : String} : Formatted c x fmt t →
      Graph c "STRING.floatFormat" [.fp x,.text fmt] (.text t)
  | mixed {key : String} {x y u v : FPNumber} {d e : Data} {k : Spread} : key ∈ mixedKeys →
      formatOf x ≠ formatOf y → Moved y (formatOf x) v → Moved x (formatOf y) u →
      Graph c key [.fp x,.fp v] d → Graph c key [.fp u,.fp y] e →
      d ≠ .spread .none → e ≠ .spread .none →
      ((c mixedFormats.key = "some-value" ∧ k = .some) ∨
        (c mixedFormats.key = "no-value" ∧ k = .none)) →
      Graph c key [.fp x,.fp y] (.spread k)

end KoreLean.Builtin.BinaryFloat
