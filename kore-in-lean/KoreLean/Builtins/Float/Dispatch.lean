import KoreLean.Builtins.Float.Calculate

namespace KoreLean.Builtin.BinaryFloat

def rootBits (n target : Nat) : Nat → Nat → Nat
  | 0, r => r
  | i + 1, r =>
    let next := r + 2 ^ i
    rootBits n target i (if next ^ n ≤ target then next else r)

/-- An estimate. Its consumer checks the root bounds independently. -/
def floorRoot (n target : Nat) : Nat := rootBits n target (target.log2 / n + 1) 0

abbrev rootLimit : Nat := 131072
abbrev powLimit : Nat := 131072

def rootUnit (f : Format) (m : Nat) (k : Int) (n : Nat) : Int :=
  min
    ((Int.ofNat (m.log2 + 1) + k) / Int.ofNat n
      - Int.ofNat (f.p + 2))
    (k / Int.ofNat n)

def dyadicFits (m : Nat) (k : Int) (limit : Nat) : Bool :=
  decide (m.log2 + 1 + k.natAbs ≤ limit)

def candidateFits
    (f : Format) (m : Nat) (k : Int) (n : Nat) : Bool :=
  if n = 0 then false else
  let u := rootUnit f m k n
  let shift := k - Int.ofNat n * u
  decide (
    f.bounded ∧
    0 ≤ shift ∧
    m.log2 + 1 + shift.toNat ≤ rootLimit ∧
    u.natAbs + f.p + 4 ≤ rootLimit ∧
    (u - 1).natAbs + f.p + 4 ≤ rootLimit ∧
    n * (f.p + 6) ≤ rootLimit)

def rootCandidate?
    (f : Format) (m : Nat) (k : Int) (n : Nat) :
    Option Magnitude := do
  guard (candidateFits f m k n)
  let unit := rootUnit f m k n
  let shift := (k - Int.ofNat n * unit).toNat
  let target := m * 2 ^ shift
  let r := floorRoot n target
  let q : Rat :=
    if r ^ n = target then
      (r : Rat) * (2 : Rat)^unit
    else
      ((2 * r + 1 : Nat) : Rat) * (2 : Rat)^(unit - 1)
  return candidate f q

def finiteFits : FPValue → Bool
  | .finite _ m k => dyadicFits m k rootLimit
  | _ => true

def poweredFits (m : Nat) (k : Int) (n : Nat) : Bool :=
  decide (
    n * (m.log2 + 1 + k.natAbs) ≤ powLimit)

def comparisonFits
    (f : Format) (a : Magnitude) (n : Nat) : Bool :=
  decide (
    n * (max f.p (a.m.log2 + 1) + a.k.natAbs + 4)
      ≤ rootLimit)

theorem candidateFits_bounds
    {f : Format} {m n : Nat} {k : Int}
    (h : candidateFits f m k n = true) :
    let u := rootUnit f m k n
    0 < n ∧
    0 ≤ k - Int.ofNat n * u ∧
    m.log2 + 1 + (k - Int.ofNat n * u).toNat ≤ rootLimit ∧
    u.natAbs ≤ rootLimit ∧
    (u - 1).natAbs ≤ rootLimit := by
  unfold candidateFits at h
  split at h
  · contradiction
  dsimp only at h
  obtain ⟨_, lo, hi, left, right, _⟩ := of_decide_eq_true h
  exact ⟨by omega, lo, hi, by omega, by omega⟩

theorem one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ, ih, Rat.one_mul]

private theorem bernoulli (n : Nat) {d : Rat} (pos : 0 ≤ d) :
    1 + (n : Rat) * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => simp [Rat.add_zero]
  | succ n ih =>
    have one : (0 : Rat) ≤ 1 := by decide
    have prod := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) pos
    rw [Rat.pow_succ]
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_right ih (Rat.add_nonneg one pos))
    rw [Rat.natCast_add, Rat.add_mul, Rat.mul_add, Rat.mul_one,
      Rat.add_mul, Rat.one_mul, ← Rat.add_assoc]
    simp only [Rat.natCast_ofNat, Rat.one_mul, Rat.add_assoc, Rat.add_le_add_left]
    simpa only [Rat.add_zero] using
      (Rat.add_le_add_left (c := d)).mpr (Rat.mul_nonneg prod pos)

private theorem aboveOne (n : Nat) {q u : Rat} (one : 1 ≤ u)
    (small : q < 1 + (n : Rat) * (u - 1)) : q < u ^ n := by
  have h := bernoulli n ((Rat.le_iff_sub_nonneg _ _).mp one)
  rw [Rat.add_comm 1 (u - 1), Rat.sub_add_cancel] at h
  exact Rat.not_le.mp fun le => Rat.not_le.mpr small (Rat.le_trans h le)

private theorem belowOne (n : Nat) {q l : Rat} (pos : 0 < l) (small : l ≤ 1) (big : 1 < q) :
    l ^ n < q := by
  have le : l ^ n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Rat.pow_succ]
      have h := Rat.mul_le_mul_of_nonneg_right ih (Rat.le_of_lt pos)
      rw [Rat.one_mul] at h
      exact Rat.le_trans h small
  exact Rat.not_le.mp fun ge => Rat.not_le.mpr big (Rat.le_trans ge le)

def rootFinite (rs : Readings) (x : FPNumber) (n : Int) (m : Nat) (k : Int) :
    Answer rs "FLOAT.root" [.fp x,.int n] :=
  if !finiteFits x.value || !(decide (formatOf x).bounded) then none else
  match hx : number? x.value with
  | none => none
  | some q =>
    let f := formatOf x
    let unit := candidate f 1
    if one : q.abs = 1 ∧ 0 < n ∧ (0 < q ∨ n % 2 = 1) ∧ Legal f unit ∧ unit.value = 1 then
      have nonzero : q ≠ 0 := fun zero => by rw [zero] at one; exact absurd one.1 (by decide)
      some ⟨.fp (f.make (.finite (decide (q < 0)) unit.m unit.k)), fun _ _ =>
        .root x n hx nonzero one.2.1 one.2.2.1 ⟨unit, one.2.2.2.1, by omega,
          .inl (by rw [one.2.2.2.2, one_pow, one.1]), rfl⟩⟩
    else if near : q ≠ 0 ∧ 0 < n ∧ (0 < q ∨ n % 2 = 1) ∧ Legal f unit ∧
        0 < lower f unit ∧ lower f unit ≤ 1 ∧ 1 < q.abs ∧ 1 ≤ upper unit ∧
        q.abs < 1 + (n.toNat : Rat) * (upper unit - 1) ∧
        (rootInexact.key,"nearest-even") ∈ rs then
      some ⟨.fp (f.make (.finite (decide (q < 0)) unit.m unit.k)), fun _ ext => by
        obtain ⟨nz,positive,sign,legal,lo,small,big,hi,bound,mode⟩ := near
        exact .root x n hx nz positive sign ⟨unit,legal,by omega,
          .inr ⟨ext _ _ mode,lo,belowOne _ lo small big,aboveOne _ hi bound⟩,rfl⟩⟩
    else if ok : q ≠ 0 ∧ 0 < n ∧ (0 < q ∨ n % 2 = 1) ∧ n.toNat * (f.p + 6) ≤ rootLimit then
      match rootCandidate? f m k n.toNat with
      | none => none
      | some a =>
      if !comparisonFits f a n.toNat then none else
      if exact : Legal f a ∧ 0 < n.toNat ∧ a.value ^ n.toNat = q.abs then
        some ⟨.fp (f.make (.finite (decide (q < 0)) a.m a.k)), fun _ _ =>
          .root x n hx ok.1 ok.2.1 ok.2.2.1 ⟨a,exact.1,exact.2.1,.inl exact.2.2,rfl⟩⟩
      else if near : Legal f a ∧ 0 < n.toNat ∧ 0 < lower f a ∧
          (lower f a) ^ n.toNat < q.abs ∧ q.abs < (upper a) ^ n.toNat ∧
          (rootInexact.key,"nearest-even") ∈ rs then
        some ⟨.fp (f.make (.finite (decide (q < 0)) a.m a.k)), fun _ ext =>
          .root x n hx ok.1 ok.2.1 ok.2.2.1 ⟨a,near.1,near.2.1,
            .inr ⟨ext _ _ near.2.2.2.2.2,near.2.2.1,near.2.2.2.1,near.2.2.2.2.1⟩,rfl⟩⟩
      else none
    else none

def root (rs : Readings) (x : FPNumber) (n : Int) : Answer rs "FLOAT.root" [.fp x,.int n] :=
  match h : x.value with
  | .finite b 0 _ =>
    if ok : 0 < n ∧ (zeroSign.key,"written-sign") ∈ rs then
      if keep : (rootZero.key,"operand-sign") ∈ rs then
        some ⟨.fp (zero (formatOf x) b), fun _ ext =>
          .rootZero x n h ok.1 (ext _ _ ok.2) (.inl ⟨ext _ _ keep,rfl⟩)⟩
      else if pos : (rootZero.key,"exact-value-sign") ∈ rs then
        some ⟨.fp (zero (formatOf x) false), fun _ ext =>
          .rootZero x n h ok.1 (ext _ _ ok.2) (.inr ⟨ext _ _ pos,rfl⟩)⟩
      else none
    else none
  | .finite _ m k => rootFinite rs x n m k
  | .infinity b =>
    if ok : 0 < n ∧ (b = false ∨ n % 2 = 1) ∧ (infinityOrder.key,"ends") ∈ rs ∧
        (rootInfinity.key,"infinity-limit") ∈ rs then
      some ⟨.fp ((formatOf x).make (.infinity b)), fun _ ext =>
        .rootInfinity x n h ok.1 ok.2.1 (ext _ _ ok.2.2.1) (ext _ _ ok.2.2.2)⟩
    else none
  | .nan => none

def nearestInteger (q : Rat) : Int :=
  let n := (q + (1 : Rat)/2).floor
  if (q - (n : Rat)).abs = (1 : Rat)/2 ∧ n % 2 ≠ 0 then n - 1 else n

instance (q : Rat) (n : Int) : Decidable (NearestInteger q n) := by
  unfold NearestInteger; infer_instance

def remainder (rs : Readings) (x y : FPNumber) : Answer rs "FLOAT.rem" [.fp x,.fp y] :=
  match hv : x.value, hw : y.value with
  | .finite s m _, .infinity _ =>
    if ok : formatOf x = formatOf y ∧ (m ≠ 0 ∨ (zeroSign.key,"written-sign") ∈ rs) ∧
        (infinityOrder.key,"ends") ∈ rs ∧
        (remInfinity.key,"infinite-divisor-dividend") ∈ rs then
      some ⟨.fp x, fun _ ext => .remInfinity hv hw ok.1
        (ok.2.1.imp_right (fun h => ext _ _ h)) (ext _ _ ok.2.2.1) (ext _ _ ok.2.2.2)⟩
    else none
  | .finite s _ _, .finite _ _ _ =>
    match hx : number? x.value, hy : number? y.value with
    | some a, some b =>
      let n := nearestInteger (a / b)
      if ok : formatOf x = formatOf y ∧ b ≠ 0 ∧ NearestInteger (a / b) n then
        if none : a - (n : Rat) * b = 0 then
          if sign : (zeroSign.key,"written-sign") ∈ rs then
            if keep : (remZero.key,"dividend-sign") ∈ rs then
              some ⟨.fp (zero (formatOf x) s), fun _ ext =>
                .remZero n hv hx hy ok.1 ok.2.1 ok.2.2 none (ext _ _ sign)
                  (.inl ⟨ext _ _ keep,rfl⟩)⟩
            else if pos : (remZero.key,"positive-zero") ∈ rs then
              some ⟨.fp (zero (formatOf x) false), fun _ ext =>
                .remZero n hv hx hy ok.1 ok.2.1 ok.2.2 none (ext _ _ sign)
                  (.inr ⟨ext _ _ pos,rfl⟩)⟩
            else Option.none
          else Option.none
        else do
          let z ← rounded rs (formatOf x) (a - (n : Rat) * b) Option.none
          return ⟨.fp z.val, fun c ext => .rem n hx hy ok.1 ok.2.1 ok.2.2 none
            ((z.property c ext).map (by rintro ⟨_, impossible,_⟩; contradiction))⟩
      else Option.none
    | _, _ => Option.none
  | _, _ => none

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

abbrev Enclosed (rs : Readings) (f : Format) (e : Ziv.Enclosure) :=
  { z : FPNumber // ∀ c, ExtendsReadings c rs → Bracketed c f e z }

def bracketFinite (rs : Readings) (f : Format) (e : Ziv.Enclosure) : Option (Enclosed rs f e) :=
  match low : nearest? f e.lo.abs, high : nearest? f e.hi.abs with
  | some a, some b =>
    if ok : e.bounded = true ∧ (0 < e.lo ∨ e.hi < 0) ∧ b = a then
      some ⟨f.make (.finite (decide (e.lo < 0)) a.m a.k), fun _ _ =>
        .finite ok.1 ok.2.1 (nearest_sound low) (ok.2.2 ▸ nearest_sound high)⟩
    else none
  | _, _ => none

def bracket (rs : Readings) (f : Format) (e : Ziv.Enclosure) : Option (Enclosed rs f e) :=
  match bracketFinite rs f e with
  | some z => some z
  | none =>
    let max := Bound.magnitude f .largest
    if large : Legal f max ∧ upper max ≤ e.lo ∧ (infinityOrder.key,"ends") ∈ rs then
      some ⟨f.make (.infinity false), fun _ ext =>
        .overflow (Bound.extremal_of_legal .largest f large.1) large.2.1 (ext _ _ large.2.2)⟩
    else if small : e.bounded = true ∧ 0 ≤ e.lo ∧ e.hi ≤ (2 : Rat)^f.base / 2 ∧ 1 < f.p ∧
        1 < f.e ∧ (zeroSign.key,"written-sign") ∈ rs then
      some ⟨zero f false, fun _ ext => .tiny small.1 small.2.1 small.2.2.1 small.2.2.2.1
        small.2.2.2.2.1 (ext _ _ small.2.2.2.2.2)⟩
    else none

abbrev Refined (rs : Readings) (f : Format) (eval : Nat → Option Ziv.Enclosure) :=
  { z : FPNumber // ∀ c, ExtendsReadings c rs →
      ∃ w e, eval w = some e ∧ Bracketed c f e z }

/-- Ziv's strategy: widen the working precision until both ends of
    the enclosure round to one datum. -/
def refine (rs : Readings) (f : Format) (eval : Nat → Option Ziv.Enclosure) (base : Nat) :
    List Nat → Option (Refined rs f eval)
  | [] => none
  | guard :: rest =>
    match found : eval (base + guard) with
    | some e =>
      match bracket rs f e with
      | some z => some ⟨z.val, fun c ext => ⟨_,e,found,z.property c ext⟩⟩
      | none => refine rs f eval base rest
    | none => refine rs f eval base rest

def guards : List Nat := [44,88,176,352,704,1408,2816,4096]

abbrev Boxed (f : Format) : Prop := f.p ≤ 1024 ∧ f.e ≤ 17

/-- The result is near the operand where the function is odd with a
    unit slope at zero, so a small operand needs its own bits. -/
def Elementary.slack (op : Elementary) (m : Nat) (k : Int) : Nat :=
  match op with
  | .sin | .tan | .atan | .asin => (-(Int.ofNat m.log2 + k)).toNat
  | _ => 0

def elementary (rs : Readings) (op : Elementary) (x : FPNumber) : Answer rs op.key [.fp x] :=
  let f := formatOf x
  match h : x.value with
  | .finite _ 0 _ =>
    let a := candidate f 1
    if ok : (op = .exp ∨ op = .cos) ∧ Legal f a ∧ a.value = 1 then
      some ⟨.fp (f.make (.finite false a.m a.k)), fun _ _ => .unit op h ok.1 ok.2.1 ok.2.2⟩
    else none
  | .finite neg m k =>
    if ok : m ≠ 0 ∧ (op.total = true ∨ f = ⟨53,11⟩) ∧ Boxed f ∧
        (op.point.key,"nearest-even") ∈ rs then do
      let z ← refine rs f (op.enclose neg m k) (f.p + op.slack m k) guards
      return ⟨.fp z.val, fun c ext =>
        let ⟨_,_,enclosed,rounds⟩ := z.property c ext
        .elementary op h ok.1 ok.2.1 enclosed rounds (ext _ _ ok.2.2.2)⟩
    else none
  | .infinity false =>
    if ok : op = .log ∧ f = ⟨53,11⟩ ∧ (infinityOrder.key,"ends") ∈ rs ∧
        (logInfinity.key,"infinity-limit") ∈ rs then
      some ⟨.fp (f.make (.infinity false)), fun _ ext => by
        rw [ok.1]
        exact .logInfinity h ok.2.1 (ext _ _ ok.2.2.1) (ext _ _ ok.2.2.2)⟩
    else none
  | _ => none

def angleOf (rs : Readings) (first second y x : FPNumber)
    (order : ∀ c, ExtendsReadings c rs →
      (c angleOrder.key = "ordinate-first" ∧ y = first ∧ x = second) ∨
      (c angleOrder.key = "abscissa-first" ∧ x = first ∧ y = second)) :
    Answer rs "FLOAT.atan2" [.fp first,.fp second] :=
  match hy : y.value, hx : x.value with
  | .finite false my ky, .finite false mx kx =>
    let f := formatOf y
    if ok : my ≠ 0 ∧ formatOf x = formatOf y ∧ Boxed f ∧
        (angleRounding.key,"nearest-even") ∈ rs then do
      let slack := (Int.ofNat mx.log2 + kx - (Int.ofNat my.log2 + ky)).toNat
      let z ← refine rs f (Ziv.angle my ky mx kx) (f.p + slack) guards
      return ⟨.fp z.val, fun c ext =>
        let ⟨_,_,enclosed,rounds⟩ := z.property c ext
        .angle (order c ext) hy hx ok.1 ok.2.1 enclosed rounds (ext _ _ ok.2.2.2)⟩
    else none
  | _, _ => none

def angle (rs : Readings) (first second : FPNumber) :
    Answer rs "FLOAT.atan2" [.fp first,.fp second] :=
  if ordinate : (angleOrder.key,"ordinate-first") ∈ rs then
    angleOf rs first second first second fun _ ext => .inl ⟨ext _ _ ordinate,rfl,rfl⟩
  else if abscissa : (angleOrder.key,"abscissa-first") ∈ rs then
    angleOf rs first second second first fun _ ext => .inr ⟨ext _ _ abscissa,rfl,rfl⟩
  else none

def power (rs : Readings) (x y : FPNumber) : Answer rs "FLOAT.pow" [.fp x,.fp y] :=
  if !finiteFits x.value || !finiteFits y.value ||
      !(decide (formatOf x).bounded) || !(decide (formatOf y).bounded) then none else
  match x.value with
  | .finite _ m k =>
    match hx : number? x.value, hy : number? y.value with
    | some a, some g =>
      let f := formatOf x
      let n := g.num.toNat
      let d := g.den
      let negative := decide (a < 0) && decide (g.num % 2 = 1)
      if ok : formatOf x = formatOf y ∧ 0 < g ∧ (0 < a ∨ (a < 0 ∧ g.den = 1)) ∧
          n * (m.log2 + 1) ≤ powLimit ∧ d * (f.p + 6) ≤ powLimit then
        if !poweredFits m k n then none else
        match rootCandidate? f (m ^ n) (k * Int.ofNat n) d with
        | none => none
        | some c =>
        if !comparisonFits f c d then none else
        if exact : Legal f c ∧ 0 < d ∧ c.value ^ d = a.abs ^ n then
          some ⟨.fp (f.make (.finite negative c.m c.k)), fun _ _ =>
            .pow hx hy ok.1 ok.2.1 ok.2.2.1 ⟨c,exact.1,exact.2.1,.inl exact.2.2,rfl⟩⟩
        else if near : Legal f c ∧ 0 < d ∧ 0 < lower f c ∧ (lower f c) ^ d < a.abs ^ n ∧
            a.abs ^ n < (upper c) ^ d ∧ (powInexact.key,"nearest-even") ∈ rs then
          some ⟨.fp (f.make (.finite negative c.m c.k)), fun _ ext =>
            .pow hx hy ok.1 ok.2.1 ok.2.2.1 ⟨c,near.1,near.2.1,
              .inr ⟨ext _ _ near.2.2.2.2.2,near.2.2.1,near.2.2.2.1,near.2.2.2.2.1⟩,rfl⟩⟩
        else none
      else none
    | _, _ => none
  | _ => none

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

def atKey {rs : Readings} {args : List Data} {requested actual : String}
    (eq : requested = actual) (value : Answer rs actual args) : Answer rs requested args :=
  value.map fun a => ⟨a.val, fun c ext => by rw [eq]; exact a.property c ext⟩

def calculateOne (rs : Readings) (key : String) (x : FPNumber) : Answer rs key [.fp x] :=
  if eq : key = "FLOAT.precision" then
    atKey eq (some ⟨.int x.precision, fun _ _ => .observation (.precision x)⟩)
  else if eq : key = "FLOAT.exponentBits" then
    atKey eq (some ⟨.int x.exponentBits, fun _ _ => .observation (.bits x)⟩)
  else if eq : key = "FLOAT.isNaN" then
    atKey eq (some ⟨.bool (decide (x.value = .nan)), fun _ _ => .observation (.isnan x)⟩)
  else if eq : key = "FLOAT.sign" then atKey eq (sign rs x)
  else if eq : key = "FLOAT.exponent" then atKey eq (exponent rs x)
  else if eq : key = "FLOAT.float2int" then atKey eq (toInteger rs x)
  else if eq : key = "FLOAT.abs" then atKey eq (absEndpoint rs x)
  else if eq : key = "FLOAT.neg" then atKey eq (negEndpoint rs x)
  else if eq : key = "FLOAT.floor" then atKey eq (floorEndpoint rs x)
  else
    let ops : List Unary := [.ceil,.trunc]
    match found : ops.find? (fun op : Unary => key == op.key) with
    | some op =>
      have matched := List.find?_some found
      atKey (eq_of_beq matched) (integral rs op x)
    | none =>
      let functions : List Elementary := [.exp,.sin,.cos,.atan,.log,.tan,.asin,.acos]
      match found : functions.find? (fun op : Elementary => key == op.key) with
      | some op =>
        have matched := List.find?_some found
        atKey (eq_of_beq matched) (elementary rs op x)
      | none => none

def calculateTwo (rs : Readings) (key : String) (x y : FPNumber) :
    Answer rs key [.fp x,.fp y] :=
  if eq : key = "FLOAT.max" then
    atKey eq (firstAnswer (select rs .larger x y) (selectInfinite rs .larger x y))
  else if eq : key = "FLOAT.min" then
    atKey eq (firstAnswer (select rs .smaller x y) (selectInfinite rs .smaller x y))
  else if eq : key = "FLOAT.mul" then
    atKey eq (firstAnswer (productEndpoint rs .mul x y) (infiniteProduct rs .mul x y))
  else if eq : key = "FLOAT.div" then
    atKey eq (firstAnswer (divide rs x y)
      (firstAnswer (infiniteProduct rs .div x y) (infiniteQuotient rs x y)))
  else if eq : key = "FLOAT.rem" then atKey eq (remainder rs x y)
  else if eq : key = "FLOAT.atan2" then atKey eq (angle rs x y)
  else if eq : key = "FLOAT.pow" then atKey eq (power rs x y)
  else
    let tests : List Compare := [.eq,.lt,.le,.gt,.ge]
    match found : tests.find? (fun op : Compare => key == op.key) with
    | some op =>
      have matched := List.find?_some found
      atKey (eq_of_beq matched) (comparison rs op x y)
    | none =>
      let ops : List Binary := [.add,.sub]
      match found : ops.find? (fun op : Binary => key == op.key) with
      | some op =>
        have matched := List.find?_some found
        atKey (eq_of_beq matched) (firstAnswer (binary rs op x y) (infiniteSum rs op x y))
      | none => none

def calculate (rs : Readings) (key : String) : (args : List Data) → Answer rs key args
  | [.fp x] => calculateOne rs key x
  | [.fp x,.fp y] => calculateTwo rs key x y
  | [.int p,.int e] =>
    if eq : key = "FLOAT.maxValue" then atKey eq (bound rs .largest p e)
    else if eq : key = "FLOAT.minValue" then atKey eq (bound rs .smallest p e)
    else none
  | [.int n,.int d,.int p,.int e] =>
    if eq : key = "FLOAT.rat2float" then atKey eq (rational rs n d p e) else none
  | [.int n,.int p,.int e] =>
    if eq : key = "FLOAT.int2float" then atKey eq (intEndpoint rs n p e) else none
  | [.fp x,.int p,.int e] =>
    if eq : key = "FLOAT.round" then atKey eq (roundEndpoint rs x p e) else none
  | [.fp x,.int n] =>
    if eq : key = "FLOAT.root" then atKey eq (root rs x n) else none
  | _ => none

end KoreLean.Builtin.BinaryFloat
