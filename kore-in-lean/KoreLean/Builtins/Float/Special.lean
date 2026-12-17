import KoreLean.Builtins.Float.Literals
import Init.Data.Rat.Lemmas

namespace KoreLean.Builtin.BinaryFloat

/-- An answer that names no single datum: no value at all, one Float the
    text does not name, one NaN of a format whose datum no sentence names,
    or one zero of a format whose sign no sentence states. An operand that
    is such a NaN reads as anyNaN, which no graph answers. -/
inductive Spread where
  | none
  | some
  | nan (f : Format)
  | zero (f : Format)
  | anyNaN (f : Format)
  deriving DecidableEq, Repr

inductive Data where
  | fp (x : FPNumber)
  | int (i : Int)
  | bool (b : Bool)
  | text (t : String)
  | spread (k : Spread)
  deriving DecidableEq, Repr

/-- t144. This is numerical equality, not identity at SortFloat.
    A NaN is unordered even with itself. Signed zeros compare equal.
    Infinity tokens can only reach these rules through the ends reading. -/
inductive Numeric where
  | nan | negInf | posInf | finite (x : Rat)

def numeric : FPValue → Numeric
  | .nan => .nan
  | .infinity true => .negInf
  | .infinity false => .posInf
  | .finite neg m k =>
    let q := Magnitude.value ⟨m,k⟩
    .finite (if neg then -q else q)

def Numeric.same : Numeric → Numeric → Prop
  | .finite x, .finite y => x = y
  | .negInf, .negInf | .posInf, .posInf => True
  | _, _ => False

def Numeric.below : Numeric → Numeric → Prop
  | .finite x, .finite y => x < y
  | .negInf, .finite _ | .negInf, .posInf | .finite _, .posInf => True
  | _, _ => False

instance (x y : Numeric) : Decidable (x.same y) := by
  cases x <;> cases y <;> unfold Numeric.same <;> infer_instance

instance (x y : Numeric) : Decidable (x.below y) := by
  cases x <;> cases y <;> unfold Numeric.below <;> infer_instance

inductive Compare where
  | eq | lt | le | gt | ge

def Compare.key : Compare → String
  | .eq => "FLOAT.eq"
  | .lt => "FLOAT.lt"
  | .le => "FLOAT.le"
  | .gt => "FLOAT.gt"
  | .ge => "FLOAT.ge"

def Compare.holds (op : Compare) (x y : Numeric) : Prop :=
  match op with
  | .eq => x.same y
  | .lt => x.below y
  | .le => x.below y ∨ x.same y
  | .gt => y.below x
  | .ge => y.below x ∨ x.same y

instance (op : Compare) (x y : Numeric) : Decidable (op.holds x y) := by
  cases op <;> unfold Compare.holds <;> infer_instance

def exponentValue : Point := ⟨"float-exponent-value","kk:t728-float-exponent"⟩
def subnormal : Point := ⟨"float-exponent-subnormal","kk:t825-float-exponent-subnormal"⟩

/-- Observations whose values do not require materializing a new float. -/
inductive Observation (choice : Choice) : String → FPNumber → Data → Prop where
  | precision (x : FPNumber) : Observation choice "FLOAT.precision" x (.int x.precision)
  | bits (x : FPNumber) : Observation choice "FLOAT.exponentBits" x (.int x.exponentBits)
  | isnan (x : FPNumber) :
      Observation choice "FLOAT.isNaN" x (.bool (decide (x.value = .nan)))
  | sign {x : FPNumber} {b m k} : x.value = .finite b m k →
      (m ≠ 0 ∨ choice zeroSign.key = "written-sign") → Observation choice "FLOAT.sign" x (.bool b)
  | infSign {x : FPNumber} {b} : x.value = .infinity b → choice infinityOrder.key = "ends" →
      Observation choice "FLOAT.sign" x (.bool b)
  | nanSignBit {x : FPNumber} : x.value = .nan → choice nanSign.key = "one-positive-nan" →
      Observation choice "FLOAT.sign" x (.bool false)
  | normal {x : FPNumber} {b m k} : x.value = .finite b m k → 2^(x.precision-1) ≤ m →
      choice exponentValue.key = "exponent" →
      Observation choice "FLOAT.exponent" x (.int (k + Int.ofNat (x.precision-1)))
  | field {x : FPNumber} {b m k} : x.value = .finite b m k → 2^(x.precision-1) ≤ m →
      choice exponentValue.key = "field" → Observation choice "FLOAT.exponent" x
        (.int (k + Int.ofNat (x.precision-1) + (formatOf x).maxExponent))
  | tinyField {x : FPNumber} {b m k} : x.value = .finite b m k → m < 2^(x.precision-1) →
      choice exponentValue.key = "field" →
      (m = 0 ∨ choice subnormal.key = "field") →
      Observation choice "FLOAT.exponent" x (.int 0)
  | tinyMin {x : FPNumber} {b m k} : x.value = .finite b m k → 0 < m → m < 2^(x.precision-1) →
      choice exponentValue.key = "exponent" → choice subnormal.key = "exponent-emin" →
      Observation choice "FLOAT.exponent" x (.int (formatOf x).minExponent)
  | tinyLeading {x : FPNumber} {b m k} : x.value = .finite b m k → 0 < m → m < 2^(x.precision-1) →
      choice exponentValue.key = "exponent" → choice subnormal.key = "exponent-leading-bit" →
      Observation choice "FLOAT.exponent" x (.int (k + Int.ofNat m.log2))

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

theorem pow2_le {i j : Int} (h : i ≤ j) : (2 : Rat)^i ≤ (2 : Rat)^j := by
  have step : ∀ n : Nat, (2 : Rat)^i ≤ (2 : Rat)^(i + (n : Int)) := by
    intro n
    induction n with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero]
      exact Rat.le_refl
    | succ n ih =>
      rw [Int.natCast_succ,← Int.add_assoc,Rat.zpow_add_one (show (2 : Rat) ≠ 0 by decide)]
      have up := Rat.mul_le_mul_of_nonneg_left (show (1 : Rat) ≤ 2 by decide)
        (Rat.zpow_nonneg (n := i + (n : Int)) (show (0 : Rat) ≤ 2 by decide))
      rw [Rat.mul_one] at up
      exact Rat.le_trans ih up
  have bound := step (j - i).toNat
  rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr h),Int.add_comm i,Int.sub_add_cancel] at bound
  exact bound

theorem Magnitude.mono {a b : Magnitude} (m : a.m ≤ b.m) (k : a.k ≤ b.k) :
    a.value ≤ b.value :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr m)
    (Rat.zpow_nonneg (n := a.k) (show (0 : Rat) ≤ 2 by decide)))
    (Rat.mul_le_mul_of_nonneg_left (pow2_le k) Rat.natCast_nonneg)

inductive Bound where
  | largest | smallest

namespace Bound

def key : Bound → String
  | .largest => "FLOAT.maxValue"
  | .smallest => "FLOAT.minValue"

/-- The smallest positive datum is subnormal. The largest
    finite datum has all significand bits set. -/
def magnitude (f : Format) : Bound → Magnitude
  | .largest => ⟨2^f.p - 1, f.maxExponent - Int.ofNat (f.p - 1)⟩
  | .smallest => ⟨1,f.base⟩

def extremal (op : Bound) (f : Format) (a : Magnitude) : Prop :=
  Legal f a ∧ ∀ b, Legal f b →
    match op with
    | .largest => b.value ≤ a.value
    | .smallest => a.value ≤ b.value

theorem extremal_of_legal (op : Bound) (f : Format) (ok : Legal f (magnitude f op)) :
    op.extremal f (magnitude f op) := by
  refine ⟨ok,?_⟩
  intro b legal
  obtain ⟨_,_,pos,fit,base,top,_⟩ := legal
  cases op with
  | largest =>
    exact Magnitude.mono (a := b) (b := magnitude f .largest)
      (Nat.le_sub_one_of_lt fit) (Int.le_sub_right_of_add_le top)
  | smallest =>
    exact Magnitude.mono (a := magnitude f .smallest) (b := b) pos base

end Bound
end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

/-- A strict half-unit window leaves midpoint ties out. Shifting
    by a half turns the window into an open unit interval. -/
abbrev Window (q : Rat) (n : Int) : Prop :=
  (n : Rat) < q + (1 : Rat)/2 ∧ q + (1 : Rat)/2 < ((n+1 : Int) : Rat)

theorem window_floor {q : Rat} {n : Int} (ok : Window q n) : (q + (1 : Rat)/2).floor = n :=
  Int.le_antisymm (Int.le_of_lt_add_one (Rat.floor_lt_iff.mpr ok.2))
    (Rat.le_floor_iff.mpr (Rat.le_of_lt ok.1))

theorem window_unique {q : Rat} {n m : Int} (a : Window q n) (b : Window q m) : n = m :=
  (window_floor a).symm.trans (window_floor b)

def aboveRange : Point := ⟨"rat2float-above-range","kk:t537-rat2float-nearest"⟩

def zero (f : Format) (neg : Bool) : FPNumber := f.make (.finite neg 0 0)

/-- t537 and t827. Regular and subnormal nonzero data use the same
    tie rule. At exactly half the smallest positive datum, zero wins.
    The sign of a zero token has to be available to express the answer. -/
inductive FromRat (c : Choice) (f : Format) (q : Rat) : FPNumber → Prop where
  | finite {a : Magnitude} : Nearest f q.abs a →
      FromRat c f q (f.make (.finite (decide (q < 0)) a.m a.k))
  | tiny : q.abs ≤ (2 : Rat)^f.base / 2 → c zeroSign.key = "written-sign" →
      FromRat c f q (zero f (decide (q < 0)))
  | saturate {a : Magnitude} : Bound.extremal .largest f a →
      upper a ≤ q.abs → c aboveRange.key = "nearest-finite" →
      FromRat c f q (f.make (.finite (decide (q < 0)) a.m a.k))
  | overflow {a : Magnitude} : Bound.extremal .largest f a →
      upper a ≤ q.abs → c aboveRange.key = "overflow-to-infinity" →
      c infinityOrder.key = "ends" →
      FromRat c f q (f.make (.infinity (decide (q < 0))))

inductive Select where
  | larger | smaller

def Select.key : Select → String
  | .larger => "FLOAT.max"
  | .smaller => "FLOAT.min"

def Select.precedes : Select → Rat → Rat → Prop
  | .larger, a, b => b < a
  | .smaller, a, b => a < b

instance (op : Select) (a b : Rat) : Decidable (op.precedes a b) := by
  cases op <;> unfold Select.precedes <;> infer_instance

/-- t523, t814 and t821. Retain the chosen operand's own format.
    Equal numerical values in distinct formats do not select a datum.
    A zero result needs a sign-preserving result spelling. -/
def Selected (op : Select) (c : Choice) (x y z : FPNumber) : Prop :=
  ∃ a b, number? x.value = some a ∧ number? y.value = some b ∧
    ((a ≠ 0 ∧ b ≠ 0) ∨ c zeroSign.key = "written-sign") ∧
    ((op.precedes a b ∧ z = x) ∨ (op.precedes b a ∧ z = y) ∨ (x = y ∧ z = x))

/-- The same interpretation describes all literals and operations.
    These cases extend the graph used by BinaryFloat.Realizes. -/
inductive Conversion (c : Choice) : String → List Data → Data → Prop where
  | toInt {x : FPNumber} {q : Rat} {n : Int} :
      number? x.value = some q → Window q n →
      Conversion c "FLOAT.float2int" [.fp x] (.int n)
  | rational (n d p e : Int) {x : FPNumber} : d ≠ 0 → 1 < p → 1 < e →
      FromRat c ⟨p.toNat,e.toNat⟩ ((n : Rat) / (d : Rat)) x →
      Conversion c "FLOAT.rat2float" [.int n,.int d,.int p,.int e] (.fp x)
  | bound (op : Bound) (p e : Int) {a : Magnitude} : 1 < p → 1 < e →
      op.extremal ⟨p.toNat,e.toNat⟩ a →
      Conversion c op.key [.int p,.int e] (.fp ⟨p.toNat,e.toNat,.finite false a.m a.k⟩)
  | select (op : Select) {x y z : FPNumber} : Selected op c x y z →
      Conversion c op.key [.fp x,.fp y] (.fp z)

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

def absZero : Point := ⟨"float-abs-zero","kk:t143-float-special-operands"⟩
def negZero : Point := ⟨"float-neg-zero","kk:t143-float-special-operands"⟩
def absInfinity : Point := ⟨"float-abs-infinity","kk:t143-float-special-operands"⟩
def negInfinity : Point := ⟨"float-neg-infinity","kk:t143-float-special-operands"⟩
def roundZero : Point := ⟨"float-round-zero-sign","kk:t143-float-special-operands"⟩
def roundInf : Point := ⟨"float-round-infinite-operand","kk:t847-float-round-special-operands"⟩
def productZero : Point := ⟨"float-zero-product-sign","kk:t143-float-special-operands"⟩

inductive Product where
  | mul | div
  deriving DecidableEq

def Product.key : Product → String
  | .mul => "FLOAT.mul"
  | .div => "FLOAT.div"

abbrev Product.exactZero (op : Product) (m n : Nat) : Prop :=
  (op = .mul ∧ (m = 0 ∨ n = 0)) ∨ (op = .div ∧ m = 0 ∧ n ≠ 0)

/-- t143 explicitly gives the sign for --Float applied to positive
    binary64 zero. This case is independent of the negation policy. -/
abbrev Example (x : FPNumber) (sign : Bool) : Prop :=
  x.precision = 53 ∧ x.exponentBits = 11 ∧ sign = false

/-- All constructors producing zero require t290 for their emitted
    token. NaN propagation alone would not identify the NaN datum. -/
inductive Special (c : Choice) : String → List Data → Data → Prop where
  | integer (p e : Int) : 1 < p → 1 < e → c zeroSign.key = "written-sign" →
      Special c "FLOAT.int2float" [.int 0,.int p,.int e] (.fp (zero ⟨p.toNat,e.toNat⟩ false))
  | abs {x : FPNumber} {b k out} : x.value = .finite b 0 k → c zeroSign.key = "written-sign" →
      ((c absZero.key = "abs-positive-zero" ∧ out = false) ∨
       (c absZero.key = "keeps-zero" ∧ out = b)) →
      Special c "FLOAT.abs" [.fp x] (.fp (zero (formatOf x) out))
  | neg {x : FPNumber} {b k out} : x.value = .finite b 0 k → c zeroSign.key = "written-sign" →
      (((Example x b ∨ c negZero.key = "neg-flip-zero") ∧ out = !b) ∨
       (¬Example x b ∧ c negZero.key = "neg-keeps-zero" ∧ out = b)) →
      Special c "FLOAT.neg" [.fp x] (.fp (zero (formatOf x) out))
  | absInf {x : FPNumber} {b} : x.value = .infinity b → c infinityOrder.key = "ends" →
      c absInfinity.key = "abs-infinity" →
      Special c "FLOAT.abs" [.fp x] (.fp ((formatOf x).make (.infinity false)))
  | negInf {x : FPNumber} {b} : x.value = .infinity b → c infinityOrder.key = "ends" →
      c negInfinity.key = "neg-infinity" →
      Special c "FLOAT.neg" [.fp x] (.fp ((formatOf x).make (.infinity (!b))))
  | round (p e : Int) {x : FPNumber} {b k out} : 1 < p → 1 < e →
      x.value = .finite b 0 k → c zeroSign.key = "written-sign" →
      ((c roundZero.key = "exact-value-sign" ∧ out = false) ∨
       (c roundZero.key = "round-keeps-zero" ∧ out = b)) →
      Special c "FLOAT.round" [.fp x,.int p,.int e] (.fp (zero ⟨p.toNat,e.toNat⟩ out))
  | roundInfinity (p e : Int) {x : FPNumber} {b} : 0 < p → 0 < e →
      x.value = .infinity b → c infinityOrder.key = "ends" → c roundInf.key = "infinity-kept" →
      Special c "FLOAT.round" [.fp x,.int p,.int e] (.fp ⟨p.toNat,e.toNat,.infinity b⟩)
  | zeroProduct (op : Product) {x y : FPNumber} {a b m n i j out} :
      x.value = .finite a m i → y.value = .finite b n j →
      formatOf x = formatOf y → op.exactZero m n → c zeroSign.key = "written-sign" →
      ((c productZero.key = "exact-value-sign" ∧ out = false) ∨
       (c productZero.key = "operand-signs" ∧ out = (a ^^ b))) →
      Special c op.key [.fp x,.fp y] (.fp (zero (formatOf x) out))

end KoreLean.Builtin.BinaryFloat
