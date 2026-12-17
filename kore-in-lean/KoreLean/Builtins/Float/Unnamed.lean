import KoreLean.Builtins.Float.Dispatch

namespace KoreLean.Builtin.BinaryFloat

abbrev Unread (rs : Readings) (key : String) (args : List Data) :=
  Option { k : Spread // ∀ c, ExtendsReadings c rs → Unnamed c key args k }

def Unread.cast {rs : Readings} {args : List Data} {requested actual : String}
    (eq : requested = actual) (u : Unread rs actual args) : Unread rs requested args :=
  u.map fun a => ⟨a.val, fun c ext => by rw [eq]; exact a.property c ext⟩

theorem found_key {α : Type} {l : List α} {key : String} {name : α → String} {op : α}
    (found : l.find? (fun o => key == name o) = some op) : key = name op := by
  have matched := List.find?_some found
  exact eq_of_beq matched

def firstUnread {rs : Readings} {key : String} {args : List Data}
    (a b : Unread rs key args) : Unread rs key args :=
  match a with
  | some v => some v
  | none => b

def nanOrNone (rs : Readings) (p : Point) (yes no : String) (f : Format) :
    Option { k : Spread // ∀ c, ExtendsReadings c rs → NaNOrNone c p yes no f k } :=
  if h : (p.key,yes) ∈ rs then some ⟨.nan f, fun _ ext => .inl ⟨ext _ _ h,rfl⟩⟩
  else if h : (p.key,no) ∈ rs then some ⟨.none, fun _ ext => .inr ⟨ext _ _ h,rfl⟩⟩
  else none

def pairNaN (rs : Readings) (key : String) (a b : Data) : Unread rs key [a,b] :=
  match ha : a.format?, hb : b.format? with
  | some f, some g =>
    if same : g = f ∧ (a.isNaN = true ∨ b.isNaN = true) then
      have pair : NaNPair a b f := ⟨ha, same.1 ▸ hb, same.2⟩
      if arith : key ∈ arithKeys then
        if h : (arithNaN.key,"nan-propagates") ∈ rs ∨
            ((arithNaN.key,"unit-power-one") ∈ rs ∧ key ≠ "FLOAT.pow") then
          some ⟨.nan f, fun _ ext => .arith arith pair
            (.inl ⟨h.imp (ext _ _) (fun h => ⟨ext _ _ h.1, h.2⟩), rfl⟩)⟩
        else if h : (arithNaN.key,"nan-no-value") ∈ rs then
          some ⟨.none, fun _ ext => .arith arith pair (.inr ⟨ext _ _ h, rfl⟩)⟩
        else none
      else if eq : key = "FLOAT.rem" then
        Unread.cast eq ((nanOrNone rs remNaN "nan-operand-nan" "nan-operand-no-value" f).map
          fun k => ⟨k.val, fun c ext => .remNaN pair (k.property c ext)⟩)
      else if eq : key = "FLOAT.max" then
        Unread.cast eq ((nanOrNone rs selectNaN "nan-propagates" "nan-no-value" f).map
          fun k => ⟨k.val, fun c ext => .select .larger pair (k.property c ext)⟩)
      else if eq : key = "FLOAT.min" then
        Unread.cast eq ((nanOrNone rs selectNaN "nan-propagates" "nan-no-value" f).map
          fun k => ⟨k.val, fun c ext => .select .smaller pair (k.property c ext)⟩)
      else none
    else none
  | _, _ => none

def oneNaN (rs : Readings) (key : String) (a : Data) : Unread rs key [a] :=
  match ha : a.format? with
  | none => none
  | some f =>
    if nan : a.isNaN = true then
      if h : key = "FLOAT.abs" ∧ (absNaN.key,"abs-nan") ∈ rs then
        Unread.cast h.1 (some ⟨.nan f, fun _ ext => .abs ha nan (ext _ _ h.2)⟩)
      else if h : key = "FLOAT.neg" ∧ (negNaN.key,"neg-nan") ∈ rs then
        Unread.cast h.1 (some ⟨.nan f, fun _ ext => .neg ha nan (ext _ _ h.2)⟩)
      else
        let functions : List Elementary := [.log,.tan,.asin,.acos]
        match found : functions.find? (fun op : Elementary => key == op.key) with
        | some op =>
          if ok : op.total = false ∧ f = ⟨53,11⟩ then
            Unread.cast (found_key found)
              ((nanOrNone rs functionNaN "nan-propagates" "nan-no-value" ⟨53,11⟩).map
                fun k => ⟨k.val, fun c ext =>
                  .function op ok.1 (ok.2 ▸ ha) nan (k.property c ext)⟩)
          else none
        | none => none
    else none

def oneZero (rs : Readings) (key : String) (x : FPNumber) : Unread rs key [.fp x] :=
  if sign : (zeroSign.key,"written-sign") ∈ rs then
    let functions : List Elementary := [.sin,.atan,.tan,.asin,.log,.acos]
    match found : functions.find? (fun op : Elementary => key == op.key) with
    | some op =>
      if point : (op.point.key,"nearest-even") ∈ rs then
        Unread.cast (found_key found) <|
        match h : x.value with
        | .finite _ m _ =>
          if total : (op = .sin ∨ op = .atan) ∧ m = 0 then
            some ⟨.zero (formatOf x), fun _ ext =>
              .totalZero op total.1 (total.2 ▸ h) (ext _ _ sign) (ext _ _ point)⟩
          else
            match hx : number? x.value with
            | some a =>
              if ok : ((op = .tan ∨ op = .asin) ∧ a = 0 ∨ (op = .log ∨ op = .acos) ∧ a = 1) ∧
                  formatOf x = ⟨53,11⟩ then
                some ⟨.zero (formatOf x), fun _ ext =>
                  .functionZero op ok.1 hx ok.2 (ext _ _ sign) (ext _ _ point)⟩
              else none
            | none => none
        | _ => none
      else none
    | none =>
      let ops : List Unary := [.floor,.ceil,.trunc]
      match found : ops.find? (fun op : Unary => key == op.key) with
      | some op =>
        Unread.cast (found_key found) <|
        match hx : number? x.value with
        | some a =>
          if ok : op.key ∈ integralKeys ∧ op.exact a = 0 then
            some ⟨.zero (formatOf x), fun _ ext => .integral op ok.1 hx ok.2 (ext _ _ sign)⟩
          else none
        | none => none
      | none => none
  else none

def angleZeroOf (rs : Readings) (first second y x : FPNumber)
    (order : ∀ c, ExtendsReadings c rs →
      (c angleOrder.key = "ordinate-first" ∧ y = first ∧ x = second) ∨
      (c angleOrder.key = "abscissa-first" ∧ x = first ∧ y = second))
    (sign : (zeroSign.key,"written-sign") ∈ rs) :
    Unread rs "FLOAT.atan2" [.fp first,.fp second] :=
  match hy : y.value, hx : x.value with
  | .finite _ m _, .finite false mx _ =>
    if ok : m = 0 ∧ mx ≠ 0 ∧ formatOf x = formatOf y then
      some ⟨.zero (formatOf y), fun c ext =>
        .angle (order c ext) (ok.1 ▸ hy) hx ok.2.1 ok.2.2 (ext _ _ sign)⟩
    else none
  | _, _ => none

def angleZero (rs : Readings) (first second : FPNumber) :
    Unread rs "FLOAT.atan2" [.fp first,.fp second] :=
  if sign : (zeroSign.key,"written-sign") ∈ rs then
    if ordinate : (angleOrder.key,"ordinate-first") ∈ rs then
      angleZeroOf rs first second first second
        (fun _ ext => .inl ⟨ext _ _ ordinate,rfl,rfl⟩) sign
    else if abscissa : (angleOrder.key,"abscissa-first") ∈ rs then
      angleZeroOf rs first second second first
        (fun _ ext => .inr ⟨ext _ _ abscissa,rfl,rfl⟩) sign
    else none
  else none

def remSpecial (rs : Readings) (x y : FPNumber) (same : formatOf x = formatOf y) :
    Unread rs "FLOAT.rem" [.fp x,.fp y] :=
  match hx : x.value, hy : y.value with
  | .finite _ _ _, .finite _ m _ =>
    if zero : m = 0 then
      (nanOrNone rs remDivisor "zero-divisor-nan" "zero-divisor-no-value" (formatOf x)).map
        fun k => ⟨k.val, fun c ext => .remZero hx (zero ▸ hy) same (k.property c ext)⟩
    else none
  | .finite _ _ _, .infinity _ =>
    if ok : (infinityOrder.key,"ends") ∈ rs ∧
        (remInfinity.key,"infinite-divisor-no-value") ∈ rs then
      some ⟨.none, fun _ ext => .remDivisor hx hy same (ext _ _ ok.1) (ext _ _ ok.2)⟩
    else none
  | .infinity _, v =>
    if ok : v ≠ .nan ∧ zeroValue v = false ∧ (infinityOrder.key,"ends") ∈ rs then
      (nanOrNone rs remDividend "infinite-dividend-nan" "infinite-dividend-no-value"
        (formatOf x)).map fun k => ⟨k.val, fun c ext =>
          .remInfinite hx (by rw [hy]; exact ok.1) (by rw [hy]; exact ok.2.1) same
            (ext _ _ ok.2.2) (k.property c ext)⟩
    else none
  | _, _ => none

def indeterminateOf (rs : Readings) (op : Binary) (x y : FPNumber)
    (same : formatOf x = formatOf y) : Unread rs op.key [.fp x,.fp y] :=
  if ok : infinite x.value = true ∧ infinite y.value = true ∧
      ((op = .add ∨ op = .sub) ∧ sumLimit? op x.value y.value = none ∨ op = .div) ∧
      (infinityOrder.key,"ends") ∈ rs ∧ (indeterminate.key,"indeterminate-nan") ∈ rs then
    some ⟨.nan (formatOf x), fun _ ext =>
      .indeterminate op ok.1 ok.2.1 same ok.2.2.1 (ext _ _ ok.2.2.2.1) (ext _ _ ok.2.2.2.2)⟩
  else none

def zeroTimes (rs : Readings) (x y : FPNumber) (same : formatOf x = formatOf y) :
    Unread rs "FLOAT.mul" [.fp x,.fp y] :=
  if ok : (zeroValue x.value = true ∧ infinite y.value = true ∨
        infinite x.value = true ∧ zeroValue y.value = true) ∧
      (infinityOrder.key,"ends") ∈ rs ∧ (zeroTimesInfinity.key,"indeterminate-nan") ∈ rs then
    some ⟨.nan (formatOf x), fun _ ext =>
      .zeroTimesInfinity ok.1 same (ext _ _ ok.2.1) (ext _ _ ok.2.2)⟩
  else none

def zeroDivide (rs : Readings) (x y : FPNumber) (same : formatOf x = formatOf y) :
    Unread rs "FLOAT.div" [.fp x,.fp y] :=
  match hx : x.value, hy : y.value with
  | .finite _ m _, .finite _ n _ =>
    if ok : n = 0 ∧ (((zeroDivisor.key,"per-case") ∈ rs ∧ m = 0) ∨
        (zeroDivisor.key,"nan-and-negative-zero") ∈ rs) then
      some ⟨.nan (formatOf x), fun _ ext => .zeroDivisor hx (ok.1 ▸ hy) same
        (ok.2.imp (fun h => ⟨ext _ _ h.1, h.2⟩) (ext _ _))⟩
    else none
  | _, _ => none

def twoSpecial (rs : Readings) (key : String) (x y : FPNumber) : Unread rs key [.fp x,.fp y] :=
  if same : formatOf x = formatOf y then
    if eq : key = "FLOAT.rem" then Unread.cast eq (remSpecial rs x y same)
    else if eq : key = "FLOAT.mul" then Unread.cast eq (zeroTimes rs x y same)
    else if eq : key = "FLOAT.div" then
      Unread.cast eq (firstUnread (zeroDivide rs x y same) (indeterminateOf rs .div x y same))
    else if eq : key = "FLOAT.add" then Unread.cast eq (indeterminateOf rs .add x y same)
    else if eq : key = "FLOAT.sub" then Unread.cast eq (indeterminateOf rs .sub x y same)
    else if eq : key = "FLOAT.atan2" then Unread.cast eq (angleZero rs x y)
    else none
  else none

def fields (rs : Readings) (p e : Int) :
    Option (PLift ((p ≤ 0 ∨ e ≤ 0) ∧ ∀ c, ExtendsReadings c rs → c formatField.key = "no-value")) :=
  if ok : (p ≤ 0 ∨ e ≤ 0) ∧ (formatField.key,"no-value") ∈ rs then
    some ⟨ok.1, fun _ ext => ext _ _ ok.2⟩
  else none

def unread (rs : Readings) (key : String) : (args : List Data) → Unread rs key args
  | [.fp x] => firstUnread (oneNaN rs key (.fp x)) (oneZero rs key x)
  | [a] => oneNaN rs key a
  | [.int p,.int e] =>
    let bounds : List Bound := [.largest,.smallest]
    match found : bounds.find? (fun op : Bound => key == op.key) with
    | some op =>
      Unread.cast (found_key found) <|
      match fields rs p e with
      | some ⟨ok⟩ => some ⟨.none, fun c ext => .bound op p e ok.1 (ok.2 c ext)⟩
      | none =>
        if thin : op.key = "FLOAT.minValue" ∧ p = 1 ∧ e = 1 ∧ (minOffDomain.key,"no-value") ∈ rs then
          some ⟨.none, fun _ ext => by
            rw [thin.1,thin.2.1,thin.2.2.1]
            exact .thinMin (ext _ _ thin.2.2.2)⟩
        else none
    | none => none
  | [.fp x,.fp y] =>
    firstUnread (pairNaN rs key (.fp x) (.fp y)) (twoSpecial rs key x y)
  | [a,.int n] =>
    if eq : key = "FLOAT.root" then
      match ha : a.format? with
      | some f =>
        if ok : a.isNaN = true ∧ 0 < n then
          Unread.cast eq ((nanOrNone rs rootNaN "nan-propagates" "nan-no-value" f).map
            fun k => ⟨k.val, fun c ext => .root n ha ok.1 ok.2 (k.property c ext)⟩)
        else none
      | none => none
    else none
  | [a,b] => pairNaN rs key a b
  | [.int n,.int p,.int e] =>
    if eq : key = "FLOAT.int2float" then
      match fields rs p e with
      | some ⟨ok⟩ => Unread.cast eq (some ⟨.none, fun c ext => .integer n p e ok.1 (ok.2 c ext)⟩)
      | none => none
    else none
  | [a,.int p,.int e] =>
    if eq : key = "FLOAT.round" then
      match ha : a.format? with
      | some f =>
        match fields rs p e with
        | some ⟨ok⟩ =>
          Unread.cast eq (some ⟨.none, fun c ext =>
            .roundField p e (by rw [ha]; exact Option.some_ne_none f) ok.1 (ok.2 c ext)⟩)
        | none =>
          if nan : a.isNaN = true ∧ 0 < p ∧ 0 < e then
            Unread.cast eq ((nanOrNone rs roundNaN "nan-propagates" "nan-no-value"
              ⟨p.toNat,e.toNat⟩).map fun k => ⟨k.val, fun c ext =>
                .round p e ha nan.1 nan.2.1 nan.2.2 (k.property c ext)⟩)
          else none
      | none => none
    else none
  | _ => none

def unnamed (rs : Readings) (key : String) (args : List Data) : Answer rs key args :=
  (unread rs key args).map fun k => ⟨.spread k.val, fun c ext => .unnamed (k.property c ext)⟩

def base (rs : Readings) (key : String) (args : List Data) : Answer rs key args :=
  firstAnswer (calculate rs key args) (unnamed rs key args)

def compareKey? (key : String) : Option { op : Compare // key = op.key } :=
  let tests : List Compare := [.eq,.lt,.le,.gt,.ge]
  match found : tests.find? (fun op : Compare => key == op.key) with
  | some op => some ⟨op, found_key found⟩
  | none => none

def nanObserve (rs : Readings) (key : String) : (args : List Data) → Answer rs key args
  | [.spread (.anyNaN f)] =>
    if eq : key = "FLOAT.isNaN" then atKey eq (some ⟨.bool true, fun _ _ => .nanTest f⟩)
    else none
  | [.spread (.anyNaN f), b] =>
    match compareKey? key with
    | some ⟨op, eq⟩ =>
      if hb : b.format? ≠ none then atKey eq (some ⟨.bool false, fun _ _ => .nanFirst op f hb⟩)
      else none
    | none => none
  | [.fp x, .spread (.anyNaN f)] =>
    match compareKey? key with
    | some ⟨op, eq⟩ => atKey eq (some ⟨.bool false, fun _ _ => .nanSecond op x f⟩)
    | none => none
  | _ => none

def move? (x : FPNumber) (f : Format) : Option { z : FPNumber // Moved x f z } :=
  match h : x.value with
  | .finite s m k =>
    if zero : m = 0 then
      some ⟨f.make (.finite s 0 0), ⟨rfl, by rw [h]; exact .inl ⟨zero, rfl⟩⟩⟩
    else
      match found : nearest? f (Magnitude.value ⟨m,k⟩) with
      | some a =>
        if same : a.value = Magnitude.value ⟨m,k⟩ then
          some ⟨f.make (.finite s a.m a.k),
            ⟨rfl, by rw [h]; exact .inr ⟨a, (nearest_sound found).1, same, rfl⟩⟩⟩
        else none
      | none => none
  | .infinity b => some ⟨f.make (.infinity b), ⟨rfl, by rw [h]; rfl⟩⟩
  | .nan => some ⟨f.make .nan, ⟨rfl, by rw [h]; rfl⟩⟩

def mixed (rs : Readings) (key : String) (x y : FPNumber) : Answer rs key [.fp x,.fp y] :=
  if ok : key ∈ mixedKeys ∧ formatOf x ≠ formatOf y then
    match move? y (formatOf x), move? x (formatOf y) with
    | some v, some u =>
      match base rs key [.fp x,.fp v.val], base rs key [.fp u.val,.fp y] with
      | some d, some e =>
        if value : d.val ≠ .spread .none ∧ e.val ≠ .spread .none then
          if h : (mixedFormats.key,"some-value") ∈ rs then
            some ⟨.spread .some, fun c ext => .mixed ok.1 ok.2 v.property u.property
              (d.property c ext) (e.property c ext) value.1 value.2 (.inl ⟨ext _ _ h, rfl⟩)⟩
          else if h : (mixedFormats.key,"no-value") ∈ rs then
            some ⟨.spread .none, fun c ext => .mixed ok.1 ok.2 v.property u.property
              (d.property c ext) (e.property c ext) value.1 value.2 (.inr ⟨ext _ _ h, rfl⟩)⟩
          else none
        else none
      | _, _ => none
    | _, _ => none
  else none

abbrev decadeOf (q : Rat) (e : Int) : Prop := (10 : Rat)^e ≤ q ∧ q < (10 : Rat)^(e + 1)

def scientific? (D : Nat) (q : Rat) : Option { p : Nat × Int // Scientific D q p.1 p.2 } :=
  if zero : q = 0 then some ⟨(0,0), .inl ⟨zero, rfl, rfl⟩⟩
  else
    let e0 : Int := (toString q.num.natAbs).length - (toString q.den).length
    let decade : Option { e : Int // decadeOf q e } :=
      if h : decadeOf q e0 then some ⟨e0, h⟩
      else if h : decadeOf q (e0 - 1) then some ⟨e0 - 1, h⟩
      else none
    match decade with
    | none => none
    | some ⟨e, bounds⟩ =>
      let M := nearestInteger (q / (10 : Rat)^(e - (D : Int)))
      if near : NearestInteger (q / (10 : Rat)^(e - (D : Int))) M then
        if lt : M < (10 : Int)^(D + 1) ∧ 0 ≤ M then
          some ⟨(M.toNat, e), .inr ⟨e, M, bounds.1, bounds.2, near,
            .inl ⟨lt.1, Int.toNat_of_nonneg lt.2, rfl⟩⟩⟩
        else if eq : M = (10 : Int)^(D + 1) then
          some ⟨(10 ^ D, e + 1), .inr ⟨e, M, bounds.1, bounds.2, near, .inr ⟨eq, rfl, rfl⟩⟩⟩
        else none
      else none

def formatted? (rs : Readings) (x : FPNumber) (fmt : String) :
    Option { t : String // ∀ c, ExtendsReadings c rs → Formatted c x fmt t } :=
  match hl : letter? fmt with
  | none => none
  | some upper =>
    match hx : x.value with
    | .nan =>
      if h : (nanSign.key,"one-positive-nan") ∈ rs then
        some ⟨_, fun _ ext => .nan hx (ext _ _ h) hl⟩
      else none
    | .infinity _ =>
      if h : (infinityOrder.key,"ends") ∈ rs then
        some ⟨_, fun _ ext => .infinity hx (ext _ _ h) hl⟩
      else none
    | .finite s m k =>
      if hex : m = 0 ∧ (fmt = "%Ra" ∨ fmt = "%RA") ∧
          (zeroSign.key,"written-sign") ∈ rs ∧ (s = false ∨ (printedZeroSign.key,"negative-sign") ∈ rs) then
        some ⟨_, fun _ ext => .hexZero (hex.1 ▸ hx) hex.2.1 (ext _ _ hex.2.2.1)
          (hex.2.2.2.imp_right (ext _ _))⟩
      else if form : (fmt = "%Re" ∧ upper = false ∨ fmt = "%RE" ∧ upper = true) ∧
          (inputPrecision.key,"own-precision") ∈ rs ∧ (exponentDigits.key,"two-digit") ∈ rs ∧
          (m ≠ 0 ∨ (zeroSign.key,"written-sign") ∈ rs ∧
            (s = false ∨ (printedZeroSign.key,"negative-sign") ∈ rs)) then
        match scientific? (decimalDigits x.precision) (Magnitude.value ⟨m,k⟩) with
        | some ⟨(N,E), sc⟩ =>
          some ⟨scientificText s upper (decimalDigits x.precision) N E, fun _ ext =>
            .scientific hx form.1 (ext _ _ form.2.1) (ext _ _ form.2.2.1)
              (form.2.2.2.imp_right fun h => ⟨ext _ _ h.1, h.2.imp_right (ext _ _)⟩) sc⟩
        | none => none
      else none

def fromString (rs : Readings) (t : String) : Answer rs "STRING.string2float" [.text t] :=
  if off : offSyntax t = true then some ⟨.spread .none, fun _ _ => .offSyntax off⟩
  else
    match hl : lexical t with
    | some (f,.nan) =>
      if id : (nanSign.key,"one-positive-nan") ∈ rs then
        some ⟨.fp (f.make .nan), fun _ ext =>
          .namedNaN hl (ext _ _ id)⟩
      else some ⟨.spread (.nan f), fun _ _ => .string2nan hl⟩
    | _ =>
      match hp : parseWithScale? true rs t with
      | some x =>
        if nn : x.value ≠ .nan ∧ (zeroValue x.value = false ∨ (zeroSign.key,"written-sign") ∈ rs) then
          some ⟨.fp x, fun _ ext => .string2float (parseWithScale_sound ext hp) nn.1
            (nn.2.imp_right (ext _ _))⟩
        else none
      | none => none

def extra (rs : Readings) (key : String) : (args : List Data) → Answer rs key args
  | [.fp x,.fp y] => mixed rs key x y
  | [.text t] =>
    if eq : key = "STRING.string2float" then atKey eq (fromString rs t) else none
  | [.fp x,.text fmt] =>
    if eq : key = "STRING.floatFormat" then
      atKey eq ((formatted? rs x fmt).map fun t =>
        ⟨.text t.val, fun c ext => .floatFormat (t.property c ext)⟩)
    else none
  | args => nanObserve rs key args

/-- Every answer: an exact datum, a spread, or an observation of a NaN class. -/
def answer (rs : Readings) (key : String) (args : List Data) : Answer rs key args :=
  firstAnswer (base rs key args) (extra rs key args)

end KoreLean.Builtin.BinaryFloat
