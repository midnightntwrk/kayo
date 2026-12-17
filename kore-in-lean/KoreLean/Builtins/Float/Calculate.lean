import KoreLean.Builtins.Float.Graph

namespace KoreLean.Builtin.BinaryFloat

abbrev Answer (rs : Readings) (key : String) (args : List Data) :=
  Option { d : Data // ∀ c, ExtendsReadings c rs → Graph c key args d }

def sign (rs : Readings) (x : FPNumber) : Answer rs "FLOAT.sign" [.fp x] :=
  match h : x.value with
  | .nan =>
    if active : (nanSign.key,"one-positive-nan") ∈ rs then
      some ⟨.bool false, fun _ ext => .observation (.nanSignBit h (ext _ _ active))⟩
    else none
  | .infinity neg =>
    if active : (infinityOrder.key,"ends") ∈ rs then
      some ⟨.bool neg, fun _ ext => .observation (.infSign h (ext _ _ active))⟩
    else none
  | .finite neg m _ =>
    if ok : m ≠ 0 ∨ (zeroSign.key,"written-sign") ∈ rs then
      some ⟨.bool neg, fun _ ext =>
        .observation (.sign h (ok.imp_right (fun selected => ext _ _ selected)))⟩
    else none

def exponent (rs : Readings) (x : FPNumber) : Answer rs "FLOAT.exponent" [.fp x] :=
  match h : x.value with
  | .finite _ m k =>
    if normal : 2^(x.precision-1) ≤ m then
      if active : (exponentValue.key,"exponent") ∈ rs then
        some ⟨.int (k + Int.ofNat (x.precision-1)),
          fun _ ext => .observation (.normal h normal (ext _ _ active))⟩
      else if active : (exponentValue.key,"field") ∈ rs then
        some ⟨.int (k + Int.ofNat (x.precision-1) + (formatOf x).maxExponent),
          fun _ ext => .observation (.field h normal (ext _ _ active))⟩
      else none
    else
      have small := Nat.lt_of_not_ge normal
      if field : (exponentValue.key,"field") ∈ rs ∧ (m = 0 ∨ (subnormal.key,"field") ∈ rs) then
        some ⟨.int 0, fun _ ext => .observation (.tinyField h small (ext _ _ field.1)
          (field.2.imp_right (fun active => ext _ _ active)))⟩
      else if ok : 0 < m ∧ (exponentValue.key,"exponent") ∈ rs then
        if active : (subnormal.key,"exponent-emin") ∈ rs then
          some ⟨.int (formatOf x).minExponent, fun _ ext =>
            .observation (.tinyMin h ok.1 small (ext _ _ ok.2) (ext _ _ active))⟩
        else if active : (subnormal.key,"exponent-leading-bit") ∈ rs then
          some ⟨.int (k + Int.ofNat m.log2), fun _ ext =>
            .observation (.tinyLeading h ok.1 small (ext _ _ ok.2) (ext _ _ active))⟩
        else none
      else none
  | _ => none

def comparison (rs : Readings) (op : Compare) (x y : FPNumber) :
    Answer rs op.key [.fp x,.fp y] :=
  some ⟨.bool (decide (op.holds (numeric x.value) (numeric y.value))),
    fun _ _ => .compare op x y (by rw [decide_eq_true_eq])⟩

def rounded (rs : Readings) (f : Format) (q : Rat) (policy : Option Point) :
    Option { z : FPNumber // ∀ c, ExtendsReadings c rs →
      Rounded (∃ p, policy = some p ∧ c p.key = "nearest-even") f q z } :=
  match found : nearest? f q.abs with
  | none => none
  | some a =>
    if exactValue : q.abs = a.value then
      some ⟨f.make (.finite (decide (q < 0)) a.m a.k),
        fun _ _ => ⟨a, nearest_sound found, Or.inl exactValue, rfl⟩⟩
    else
      let p := policy.getD arithmetic
      if active : policy = some p ∧ (p.key,"nearest-even") ∈ rs then
        some ⟨f.make (.finite (decide (q < 0)) a.m a.k),
          fun _ ext => ⟨a, nearest_sound found, Or.inr ⟨p,active.1,ext _ _ active.2⟩, rfl⟩⟩
      else none

theorem Rounded.map {P Q : Prop} {f : Format} {q : Rat} {x : FPNumber}
    (h : Rounded P f q x) (step : P → Q) : Rounded Q f q x := by
  obtain ⟨a,nearest,active,rfl⟩ := h
  exact ⟨a, nearest, active.imp_right step, rfl⟩

theorem selectedPolicy {c : Choice} {p : Point}
    (h : ∃ t, some p = some t ∧ c t.key = "nearest-even") : c p.key = "nearest-even" := by
  obtain ⟨_,eq,ok⟩ := h
  rw [Option.some.inj eq]
  exact ok

def binary (rs : Readings) (op : Binary) (x y : FPNumber) :
    Answer rs op.key [.fp x,.fp y] :=
  match hx : number? x.value, hy : number? y.value with
  | some a, some b =>
    if sum : (op = .add ∨ op = .sub) ∧ formatOf x = formatOf y ∧ op.exact a b = 0 ∧
        (zeroSign.key,"written-sign") ∈ rs ∧ (sumSign.key,"per-case") ∈ rs then
      some ⟨.fp (zero (formatOf x) (negativeSum op x.value y.value)), fun _ ext =>
        .sumZero op sum.1 hx hy sum.2.1 sum.2.2.1 (ext _ _ sum.2.2.2.1) (ext _ _ sum.2.2.2.2)⟩
    else if ok : formatOf x = formatOf y ∧ (op = .div → b ≠ 0) then do
      let z ← rounded rs (formatOf x) (op.exact a b) (some arithmetic)
      return ⟨.fp z.val, fun c ext => .binary op hx hy ok.1 ok.2
        ((z.property c ext).map selectedPolicy)⟩
    else none
  | _, _ => none

def unary (rs : Readings) (op : Unary) (x : FPNumber) : Answer rs op.key [.fp x] :=
  match hx : number? x.value with
  | some a => do
    let z ← rounded rs (formatOf x) (op.exact a) none
    return ⟨.fp z.val, fun c ext => .unary op hx
      ((z.property c ext).map (by rintro ⟨_, impossible,_⟩; contradiction))⟩
  | none => none

def integer (rs : Readings) (i p e : Int) :
    Answer rs "FLOAT.int2float" [.int i,.int p,.int e] :=
  if ok : 1 < p ∧ 1 < e then do
    let z ← rounded rs ⟨p.toNat,e.toNat⟩ (i : Rat) (some conversion)
    return ⟨.fp z.val, fun c ext => .integer i p e ok.1 ok.2
      ((z.property c ext).map selectedPolicy)⟩
  else none

def round (rs : Readings) (x : FPNumber) (p e : Int) :
    Answer rs "FLOAT.round" [.fp x,.int p,.int e] :=
  match hx : number? x.value with
  | some a =>
    if ok : 1 < p ∧ 1 < e then do
      let z ← rounded rs ⟨p.toNat,e.toNat⟩ a (some conversion)
      return ⟨.fp z.val, fun c ext => .round x p e hx ok.1 ok.2
        ((z.property c ext).map selectedPolicy)⟩
    else none
  | none => none

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

/-- Keep format-driven exponents and decimal printing bounded in
    this host. Standard IEEE binary16 through binary128 fit. -/
abbrev Sized (p e : Int) : Prop := 1 < p ∧ 1 < e ∧ p ≤ 16384 ∧ e ≤ 16

def toInteger (rs : Readings) (x : FPNumber) : Answer rs "FLOAT.float2int" [.fp x] :=
  match val : number? x.value with
  | none => none
  | some q =>
    let n := (q + (1 : Rat)/2).floor
    if close : Window q n then
      some ⟨.int n,fun _ _ => .conversionOf (.toInt val close)⟩
    else none

def fromRat (rs : Readings) (f : Format) (q : Rat) :
    Option { x : FPNumber // ∀ c, ExtendsReadings c rs → FromRat c f q x } :=
  if f.bounded then
    match found : nearest? f q.abs with
    | some a =>
      some ⟨f.make (.finite (decide (q < 0)) a.m a.k),
        fun _ _ => .finite (nearest_sound found)⟩
    | none =>
      if tiny : q.abs ≤ (2 : Rat)^f.base / 2 ∧ (zeroSign.key,"written-sign") ∈ rs then
        some ⟨zero f (decide (q < 0)),fun _ ext => .tiny tiny.1 (ext _ _ tiny.2)⟩
      else
        let max := Bound.magnitude f .largest
        if large : Legal f max ∧ upper max ≤ q.abs then
          have hi := Bound.extremal_of_legal .largest f large.1
          if finite : (aboveRange.key,"nearest-finite") ∈ rs then
            some ⟨f.make (.finite (decide (q < 0)) max.m max.k),
              fun _ ext => .saturate hi large.2 (ext _ _ finite)⟩
          else if inf : (aboveRange.key,"overflow-to-infinity") ∈ rs ∧
              (infinityOrder.key,"ends") ∈ rs then
            some ⟨f.make (.infinity (decide (q < 0))),
              fun _ ext => .overflow hi large.2 (ext _ _ inf.1) (ext _ _ inf.2)⟩
          else none
        else none
  else none

def rational (rs : Readings) (n d p e : Int) :
    Answer rs "FLOAT.rat2float" [.int n,.int d,.int p,.int e] :=
  if ok : d ≠ 0 ∧ Sized p e then do
    let x ← fromRat rs ⟨p.toNat,e.toNat⟩ ((n : Rat) / (d : Rat))
    return ⟨.fp x.val, fun c ext =>
      .conversionOf (.rational n d p e ok.1 ok.2.1 ok.2.2.1 (x.property c ext))⟩
  else none

def bound (rs : Readings) (op : Bound) (p e : Int) :
    Answer rs op.key [.int p,.int e] :=
  if ok : Sized p e then
    let f : Format := ⟨p.toNat,e.toNat⟩
    let a := Bound.magnitude f op
    if legal : Legal f a then
      some ⟨.fp (f.make (.finite false a.m a.k)),fun _ _ =>
        .conversionOf (.bound op p e ok.1 ok.2.1 (Bound.extremal_of_legal op f legal))⟩
    else none
  else none

def select (rs : Readings) (op : Select) (x y : FPNumber) :
    Answer rs op.key [.fp x,.fp y] :=
  match hx : number? x.value, hy : number? y.value with
  | some a, some b =>
    if zeroOK : (a ≠ 0 ∧ b ≠ 0) ∨ (zeroSign.key,"written-sign") ∈ rs then
      let z := if op.precedes b a then y else x
      if ok : (op.precedes a b ∧ z = x) ∨ (op.precedes b a ∧ z = y) ∨ (x = y ∧ z = x) then
        some ⟨.fp z,fun _ ext => .conversionOf (.select op
          ⟨a,b,hx,hy,zeroOK.imp_right (fun h => ext _ _ h),ok⟩)⟩
      else none
    else none
  | _, _ => none

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

/-- For all ordinary finite cases, fall back to the rational
    operation. Other special operands cannot enter those graphs. -/
def absEndpoint (rs : Readings) (x : FPNumber) : Answer rs "FLOAT.abs" [.fp x] :=
  match h : x.value with
  | .finite b 0 _ =>
    if sign : (zeroSign.key,"written-sign") ∈ rs then
      if pos : (absZero.key,"abs-positive-zero") ∈ rs then
        some ⟨.fp (zero (formatOf x) false),fun _ ext =>
          .special (.abs h (ext _ _ sign) (.inl ⟨ext _ _ pos,rfl⟩))⟩
      else if keep : (absZero.key,"keeps-zero") ∈ rs then
        some ⟨.fp (zero (formatOf x) b),fun _ ext =>
          .special (.abs h (ext _ _ sign) (.inr ⟨ext _ _ keep,rfl⟩))⟩
      else none
    else none
  | .infinity _ =>
    if inf : (infinityOrder.key,"ends") ∈ rs ∧ (absInfinity.key,"abs-infinity") ∈ rs then
      some ⟨.fp ((formatOf x).make (.infinity false)),fun _ ext =>
        .special (.absInf h (ext _ _ inf.1) (ext _ _ inf.2))⟩
    else none
  | _ => unary rs .abs x

def negEndpoint (rs : Readings) (x : FPNumber) : Answer rs "FLOAT.neg" [.fp x] :=
  match h : x.value with
  | .finite b 0 _ =>
    if sign : (zeroSign.key,"written-sign") ∈ rs then
      if flip : Example x b ∨ (negZero.key,"neg-flip-zero") ∈ rs then
        some ⟨.fp (zero (formatOf x) (!b)),fun _ ext =>
          .special (.neg h (ext _ _ sign) (.inl
            ⟨flip.imp_right (fun sel => ext _ _ sel),rfl⟩))⟩
      else if keep : (negZero.key,"neg-keeps-zero") ∈ rs then
        some ⟨.fp (zero (formatOf x) b),fun _ ext =>
          .special (.neg h (ext _ _ sign) (.inr
            ⟨fun ex => flip (.inl ex),ext _ _ keep,rfl⟩))⟩
      else none
    else none
  | .infinity b =>
    if inf : (infinityOrder.key,"ends") ∈ rs ∧ (negInfinity.key,"neg-infinity") ∈ rs then
      some ⟨.fp ((formatOf x).make (.infinity (!b))),fun _ ext =>
        .special (.negInf h (ext _ _ inf.1) (ext _ _ inf.2))⟩
    else none
  | _ => unary rs .neg x

def intEndpoint (rs : Readings) (n p e : Int) :
    Answer rs "FLOAT.int2float" [.int n,.int p,.int e] :=
  if ok : n = 0 ∧ 1 < p ∧ 1 < e ∧ (zeroSign.key,"written-sign") ∈ rs then
    some ⟨.fp (zero ⟨p.toNat,e.toNat⟩ false),fun _ ext => by
      rw [ok.1]
      exact .special (.integer p e ok.2.1 ok.2.2.1 (ext _ _ ok.2.2.2))⟩
  else integer rs n p e

def roundEndpoint (rs : Readings) (x : FPNumber) (p e : Int) :
    Answer rs "FLOAT.round" [.fp x,.int p,.int e] :=
  match h : x.value with
  | .finite b 0 _ =>
    if ok : 1 < p ∧ 1 < e ∧ (zeroSign.key,"written-sign") ∈ rs then
      if pos : (roundZero.key,"exact-value-sign") ∈ rs then
        some ⟨.fp (zero ⟨p.toNat,e.toNat⟩ false),fun _ ext =>
          .special (.round p e ok.1 ok.2.1 h (ext _ _ ok.2.2) (.inl ⟨ext _ _ pos,rfl⟩))⟩
      else if keep : (roundZero.key,"round-keeps-zero") ∈ rs then
        some ⟨.fp (zero ⟨p.toNat,e.toNat⟩ b),fun _ ext =>
          .special (.round p e ok.1 ok.2.1 h (ext _ _ ok.2.2) (.inr ⟨ext _ _ keep,rfl⟩))⟩
      else none
    else none
  | .infinity b =>
    if ok : 0 < p ∧ 0 < e ∧ (infinityOrder.key,"ends") ∈ rs ∧
        (roundInf.key,"infinity-kept") ∈ rs then
      some ⟨.fp ⟨p.toNat,e.toNat,.infinity b⟩,fun _ ext =>
        .special (.roundInfinity p e ok.1 ok.2.1 h (ext _ _ ok.2.2.1) (ext _ _ ok.2.2.2))⟩
    else none
  | _ => round rs x p e

def ordinaryProduct (rs : Readings) (x y : FPNumber) :
    (op : Product) → Answer rs op.key [.fp x,.fp y]
  | .mul => binary rs .mul x y
  | .div => binary rs .div x y

def productEndpoint (rs : Readings) (op : Product) (x y : FPNumber) :
    Answer rs op.key [.fp x,.fp y] :=
  match hx : x.value, hy : y.value with
  | .finite a m _, .finite b n _ =>
    if ok : formatOf x = formatOf y ∧ op.exactZero m n ∧
        (zeroSign.key,"written-sign") ∈ rs then
      if pos : (productZero.key,"exact-value-sign") ∈ rs then
        some ⟨.fp (zero (formatOf x) false),fun _ ext =>
          .special (.zeroProduct op hx hy ok.1 ok.2.1 (ext _ _ ok.2.2)
            (.inl ⟨ext _ _ pos,rfl⟩))⟩
      else if signs : (productZero.key,"operand-signs") ∈ rs then
        some ⟨.fp (zero (formatOf x) (a ^^ b)),fun _ ext =>
          .special (.zeroProduct op hx hy ok.1 ok.2.1 (ext _ _ ok.2.2)
            (.inr ⟨ext _ _ signs,rfl⟩))⟩
      else none
    else
      ordinaryProduct rs x y op
  | _, _ => none

/-- At a zero or NaN dividend t143 leaves the NaN datum unnamed.
    A literal result would require evidence identifying that datum. -/
def divide (rs : Readings) (x y : FPNumber) : Answer rs "FLOAT.div" [.fp x,.fp y] :=
  match hy : y.value with
  | .finite b 0 _ =>
    if divisorPick x.value == "nan-and-negative-zero" then none
    else match hx : dividendSign x.value with
    | none => none
    | some a =>
      if ok : formatOf x = formatOf y ∧ (zeroSign.key,"written-sign") ∈ rs ∧
          (infinityOrder.key,"ends") ∈ rs ∧ ((zeroDivisor.key,"per-case") ∈ rs ∨
            (zeroDivisor.key,"signed-limits") ∈ rs) then
        some ⟨.fp ((formatOf x).make (.infinity (a ^^ b))), fun _ ext =>
          .divideZero hx hy ok.1 (ext _ _ ok.2.1) (ext _ _ ok.2.2.1)
            (ok.2.2.2.imp (fun h => ext _ _ h) (fun h => ext _ _ h))⟩
      else none
  | _ => productEndpoint rs .div x y

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

def firstAnswer {rs : Readings} {key : String} {args : List Data}
    (a b : Answer rs key args) : Answer rs key args :=
  match a with
  | some v => some v
  | none => b

def infiniteSum (rs : Readings) (op : Binary) (x y : FPNumber) :
    Answer rs op.key [.fp x,.fp y] :=
  match h : sumLimit? op x.value y.value with
  | some s =>
    if ok : (op = .add ∨ op = .sub) ∧ formatOf x = formatOf y ∧
        (infinityOrder.key,"ends") ∈ rs ∧ (infiniteOperand.key,"infinity-limit") ∈ rs then
      some ⟨.fp ((formatOf x).make (.infinity s)), fun _ ext =>
        .infiniteSum op ok.1 ok.2.1 h (ext _ _ ok.2.2.1) (ext _ _ ok.2.2.2)⟩
    else none
  | none => none

def infiniteProduct (rs : Readings) (op : Product) (x y : FPNumber) :
    Answer rs op.key [.fp x,.fp y] :=
  match h : productLimit? op x.value y.value with
  | some s =>
    if ok : formatOf x = formatOf y ∧ (infinityOrder.key,"ends") ∈ rs ∧
        (infiniteOperand.key,"infinity-limit") ∈ rs then
      some ⟨.fp ((formatOf x).make (.infinity s)), fun _ ext =>
        .infiniteProduct op ok.1 h (ext _ _ ok.2.1) (ext _ _ ok.2.2)⟩
    else none
  | none => none

def infiniteQuotient (rs : Readings) (x y : FPNumber) : Answer rs "FLOAT.div" [.fp x,.fp y] :=
  match hx : x.value, hy : y.value with
  | .finite a _ _, .infinity b =>
    if ok : formatOf x = formatOf y ∧ (infinityOrder.key,"ends") ∈ rs ∧
        (zeroSign.key,"written-sign") ∈ rs then
      if signed : (infiniteDivisor.key,"limit-signed-zero") ∈ rs then
        some ⟨.fp (zero (formatOf x) (a ^^ b)), fun _ ext =>
          .infiniteDivisor hx hy ok.1 (ext _ _ ok.2.1) (ext _ _ ok.2.2)
            (.inl ⟨ext _ _ signed,rfl⟩)⟩
      else if positive : (infiniteDivisor.key,"limit-positive-zero") ∈ rs then
        some ⟨.fp (zero (formatOf x) false), fun _ ext =>
          .infiniteDivisor hx hy ok.1 (ext _ _ ok.2.1) (ext _ _ ok.2.2)
            (.inr ⟨ext _ _ positive,rfl⟩)⟩
      else none
    else none
  | _, _ => none

def integralAbove (rs : Readings) (op : Unary) (x : FPNumber) : Answer rs op.key [.fp x] :=
  match hx : number? x.value with
  | none => none
  | some a =>
    let f := formatOf x
    let max := Bound.magnitude f .largest
    if ok : (op = .floor ∨ op = .ceil) ∧ Legal f max ∧ upper max ≤ (op.exact a).abs then
      have top := Bound.extremal_of_legal .largest f ok.2.1
      if inf : (aboveRange.key,"overflow-to-infinity") ∈ rs ∧ (infinityOrder.key,"ends") ∈ rs then
        some ⟨.fp (f.make (.infinity (decide (op.exact a < 0)))), fun _ ext =>
          .integralAbove op ok.1 hx top ok.2.2 (.inl ⟨ext _ _ inf.1,ext _ _ inf.2,rfl⟩)⟩
      else if finite : (aboveRange.key,"nearest-finite") ∈ rs then
        some ⟨.fp (f.make (.finite (decide (op.exact a < 0)) max.m max.k)), fun _ ext =>
          .integralAbove op ok.1 hx top ok.2.2 (.inr ⟨ext _ _ finite,rfl⟩)⟩
      else none
    else none

def integral (rs : Readings) (op : Unary) (x : FPNumber) : Answer rs op.key [.fp x] :=
  firstAnswer (unary rs op x) (integralAbove rs op x)

def floorEndpoint (rs : Readings) (x : FPNumber) : Answer rs "FLOAT.floor" [.fp x] :=
  match h : x.value with
  | .infinity b =>
    if ok : (infinityOrder.key,"ends") ∈ rs ∧ (floorInfinity.key,"signed-limits") ∈ rs then
      some ⟨.fp ((formatOf x).make (.infinity b)), fun _ ext =>
        .floorInfinity h (ext _ _ ok.1) (ext _ _ ok.2)⟩
    else none
  | _ => integral rs .floor x

def selectInfinite (rs : Readings) (op : Select) (x y : FPNumber) :
    Answer rs op.key [.fp x,.fp y] :=
  let z := if op.above (numeric y.value) (numeric x.value) then y else x
  if ok : (infinite x.value = true ∨ infinite y.value = true) ∧ x.value ≠ .nan ∧
      y.value ≠ .nan ∧ formatOf x = formatOf y ∧ (infinityOrder.key,"ends") ∈ rs ∧
      (selectInfinity.key,"order-extends") ∈ rs ∧
      (zeroValue z.value = false ∨ (zeroSign.key,"written-sign") ∈ rs) ∧
      ((op.above (numeric x.value) (numeric y.value) ∧ z = x) ∨
       (op.above (numeric y.value) (numeric x.value) ∧ z = y) ∨ (x = y ∧ z = x)) then
    some ⟨.fp z, fun _ ext => .selectInfinity op ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1
      (ext _ _ ok.2.2.2.2.1) (ext _ _ ok.2.2.2.2.2.1)
      (ok.2.2.2.2.2.2.1.imp_right (fun h => ext _ _ h)) ok.2.2.2.2.2.2.2⟩
  else none

end KoreLean.Builtin.BinaryFloat
