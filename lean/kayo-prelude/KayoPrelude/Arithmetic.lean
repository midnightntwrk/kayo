module

public import KayoPrelude.Canon

@[expose] public section
namespace KayoSpec

def KAYO_U256_MAX : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935
def KAYO_U256_MOD : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639936

structure KayoU256 where
  val : Nat
  deriving Repr, DecidableEq, Inhabited

instance (n : Nat) : OfNat KayoU256 n where
  ofNat := ⟨n % KAYO_U256_MOD⟩

instance : LT KayoU256 where
  lt a b := a.val < b.val

instance : LE KayoU256 where
  le a b := a.val ≤ b.val

instance (a b : KayoU256) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.val < b.val))

instance (a b : KayoU256) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.val ≤ b.val))

instance : KayoCanon KayoU256 where
  kCanon u := s!"int({u.val})"

instance : KayoMeasure KayoU256 where kMeasure u := Int.ofNat u.val

def kayoHexDigit (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

def KayoU256.toStr (u : KayoU256) : String := toString u.val

def KayoU256.toHex (u : KayoU256) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | n + 1, cur, acc => go n (cur / 16) (kayoHexDigit (cur % 16) :: acc)
  String.ofList (go 64 u.val [])

def KayoU256.fromHex (s : String) : Option KayoU256 :=
  let body :=
    if s.startsWith "0x" || s.startsWith "0X" then s.toList.drop 2 else s.toList
  let clean := body.filter (fun c => c != '_')
  if clean.isEmpty then none
  else
    let res := clean.foldlM (fun (acc : Nat) (c : Char) =>
      let d? :=
        if c >= '0' && c <= '9' then some (c.toNat - '0'.toNat)
        else if c >= 'a' && c <= 'f' then some (10 + c.toNat - 'a'.toNat)
        else if c >= 'A' && c <= 'F' then some (10 + c.toNat - 'A'.toNat)
        else none
      match d? with
      | some d =>
        let next := acc * 16 + d
        if next > KAYO_U256_MAX then none else some next
      | none => none) 0
    res.map (fun v => ⟨v⟩)

class KayoInt (α : Type) where
  kAdd : α → α → KayoRes α
  kSub : α → α → KayoRes α
  kMul : α → α → KayoRes α
  kDiv : α → α → KayoRes α
  kRem : α → α → KayoRes α
  kTruncDiv : α → α → KayoRes α
  kTruncRem : α → α → KayoRes α
  kNeg : α → KayoRes α
  kBitAnd : α → α → α
  kBitOr : α → α → α
  kBitXor : α → α → α
  kShl : α → Nat → α
  kShr : α → Nat → α
  kToNat : α → Nat
  kOfNat : Nat → α

def kayoHostShift (sh : Nat) : Nat :=
  if sh ≤ 4294967295 then sh % 128 else 0

instance : KayoInt UInt8 where
  kAdd a b := let s := a.toNat + b.toNat; if s > 255 then .refused "int-overflow" else .ok (UInt8.ofNat s)
  kSub a b := if a.toNat < b.toNat then .refused "int-underflow" else .ok (UInt8.ofNat (a.toNat - b.toNat))
  kMul a b := let p := a.toNat * b.toNat; if p > 255 then .refused "int-overflow" else .ok (UInt8.ofNat p)
  kDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kNeg a := if a == 0 then .ok 0 else .refused "int-underflow"
  kBitAnd a b := a &&& b
  kBitOr a b := a ||| b
  kBitXor a b := a ^^^ b
  kShl a sh := UInt8.ofNat (a.toNat <<< kayoHostShift sh)
  kShr a sh := UInt8.ofNat (a.toNat >>> kayoHostShift sh)
  kToNat a := a.toNat
  kOfNat n := UInt8.ofNat n

instance : KayoInt UInt16 where
  kAdd a b := let s := a.toNat + b.toNat; if s > 65535 then .refused "int-overflow" else .ok (UInt16.ofNat s)
  kSub a b := if a.toNat < b.toNat then .refused "int-underflow" else .ok (UInt16.ofNat (a.toNat - b.toNat))
  kMul a b := let p := a.toNat * b.toNat; if p > 65535 then .refused "int-overflow" else .ok (UInt16.ofNat p)
  kDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kNeg a := if a == 0 then .ok 0 else .refused "int-underflow"
  kBitAnd a b := a &&& b
  kBitOr a b := a ||| b
  kBitXor a b := a ^^^ b
  kShl a sh := UInt16.ofNat (a.toNat <<< kayoHostShift sh)
  kShr a sh := UInt16.ofNat (a.toNat >>> kayoHostShift sh)
  kToNat a := a.toNat
  kOfNat n := UInt16.ofNat n

instance : KayoInt UInt32 where
  kAdd a b := let s := a.toNat + b.toNat; if s > 4294967295 then .refused "int-overflow" else .ok (UInt32.ofNat s)
  kSub a b := if a.toNat < b.toNat then .refused "int-underflow" else .ok (UInt32.ofNat (a.toNat - b.toNat))
  kMul a b := let p := a.toNat * b.toNat; if p > 4294967295 then .refused "int-overflow" else .ok (UInt32.ofNat p)
  kDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kNeg a := if a == 0 then .ok 0 else .refused "int-underflow"
  kBitAnd a b := a &&& b
  kBitOr a b := a ||| b
  kBitXor a b := a ^^^ b
  kShl a sh := UInt32.ofNat (a.toNat <<< kayoHostShift sh)
  kShr a sh := UInt32.ofNat (a.toNat >>> kayoHostShift sh)
  kToNat a := a.toNat
  kOfNat n := UInt32.ofNat n

instance : KayoInt UInt64 where
  kAdd a b := let s := a.toNat + b.toNat; if s > 18446744073709551615 then .refused "int-overflow" else .ok (UInt64.ofNat s)
  kSub a b := if a.toNat < b.toNat then .refused "int-underflow" else .ok (UInt64.ofNat (a.toNat - b.toNat))
  kMul a b := let p := a.toNat * b.toNat; if p > 18446744073709551615 then .refused "int-overflow" else .ok (UInt64.ofNat p)
  kDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kNeg a := if a == 0 then .ok 0 else .refused "int-underflow"
  kBitAnd a b := a &&& b
  kBitOr a b := a ||| b
  kBitXor a b := a ^^^ b
  kShl a sh := UInt64.ofNat (a.toNat <<< kayoHostShift sh)
  kShr a sh := UInt64.ofNat (a.toNat >>> kayoHostShift sh)
  kToNat a := a.toNat
  kOfNat n := UInt64.ofNat n

instance : KayoInt KayoU256 where
  kAdd a b := let s := a.val + b.val; if s > KAYO_U256_MAX then .refused "int-overflow" else .ok ⟨s⟩
  kSub a b := if a.val < b.val then .refused "int-underflow" else .ok ⟨a.val - b.val⟩
  kMul a b := let p := a.val * b.val; if p > KAYO_U256_MAX then .refused "int-overflow" else .ok ⟨p⟩
  kDiv a b := if b.val == 0 then .refused "div-by-zero" else .ok ⟨a.val / b.val⟩
  kRem a b := if b.val == 0 then .refused "div-by-zero" else .ok ⟨a.val % b.val⟩
  kTruncDiv a b := if b.val == 0 then .refused "div-by-zero" else .ok ⟨a.val / b.val⟩
  kTruncRem a b := if b.val == 0 then .refused "div-by-zero" else .ok ⟨a.val % b.val⟩
  kNeg a := if a.val == 0 then .ok ⟨0⟩ else .refused "int-underflow"
  kBitAnd a b := ⟨Nat.land a.val b.val⟩
  kBitOr a b := ⟨Nat.lor a.val b.val⟩
  kBitXor a b := ⟨Nat.xor a.val b.val⟩
  kShl a sh := if sh >= 256 then ⟨0⟩ else ⟨(Nat.shiftLeft a.val sh) % KAYO_U256_MOD⟩
  kShr a sh := if sh >= 256 then ⟨0⟩ else ⟨Nat.shiftRight a.val sh⟩
  kToNat a := a.val
  kOfNat n := ⟨n % KAYO_U256_MOD⟩

instance : KayoInt Nat where
  kAdd a b := .ok (a + b)
  kSub a b := if a < b then .refused "int-underflow" else .ok (a - b)
  kMul a b := .ok (a * b)
  kDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kNeg a := if a == 0 then .ok 0 else .refused "int-underflow"
  kBitAnd a b := Nat.land a b
  kBitOr a b := Nat.lor a b
  kBitXor a b := Nat.xor a b
  kShl a sh := Nat.shiftLeft a sh
  kShr a sh := Nat.shiftRight a sh
  kToNat a := a
  kOfNat n := n

def kayoCheckUnsigned (x upper : Int) : KayoRes Int :=
  if x < 0 then .refused "int-underflow"
  else if x > upper then .refused "int-overflow"
  else .ok x

def kayoCheckInt (x : Int) : KayoRes Int :=
  if x < -170141183460469231731687303715884105728 then .refused "int-underflow"
  else if x > 170141183460469231731687303715884105727 then .refused "int-overflow"
  else .ok x

instance : KayoInt Int where
  kAdd a b := kayoCheckInt (a + b)
  kSub a b := kayoCheckInt (a - b)
  kMul a b := kayoCheckInt (a * b)
  kDiv a b := if b == 0 then .refused "div-by-zero" else kayoCheckInt (a / b)
  kRem a b := if b == 0 then .refused "div-by-zero" else kayoCheckInt (a % b)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else kayoCheckInt (a.tdiv b)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else kayoCheckInt (a.tmod b)
  kNeg a := kayoCheckInt (-a)
  kBitAnd a b := (BitVec.ofInt 128 a &&& BitVec.ofInt 128 b).toInt
  kBitOr a b := (BitVec.ofInt 128 a ||| BitVec.ofInt 128 b).toInt
  kBitXor a b := (BitVec.ofInt 128 a ^^^ BitVec.ofInt 128 b).toInt
  kShl a sh := (BitVec.ofInt 128 a <<< kayoHostShift sh).toInt
  kShr a sh := a >>> kayoHostShift sh
  kToNat a := a.toNat
  kOfNat n := Int.ofNat n

def kayoCheckI64 (x : Int) : KayoRes Int :=
  if x > 9223372036854775807 then .refused "int-overflow"
  else if x < -9223372036854775808 then .refused "int-underflow"
  else .ok x

def kayoI64Add (a b : Int) : KayoRes Int := kayoCheckI64 (a + b)
def kayoI64Sub (a b : Int) : KayoRes Int := kayoCheckI64 (a - b)
def kayoI64Mul (a b : Int) : KayoRes Int := kayoCheckI64 (a * b)
def kayoI64Div (a b : Int) : KayoRes Int := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a / b)
def kayoI64Rem (a b : Int) : KayoRes Int := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a % b)
def kayoI64TruncDiv (a b : Int) : KayoRes Int := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a.tdiv b)
def kayoI64TruncRem (a b : Int) : KayoRes Int := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a.tmod b)
def kayoI64Neg (a : Int) : KayoRes Int := kayoCheckI64 (-a)

def kayoI64Checked (x : Int) : Option Int :=
  match kayoCheckI64 x with
  | .ok v => some v
  | .refused _ => none

def kayoI64Saturating (x : Int) : Int :=
  max (-9223372036854775808) (min x 9223372036854775807)

theorem kayoI64Checked_ok_iff (x v : Int) :
    kayoI64Checked x = some v ↔ -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 ∧ x = v := by
  by_cases hi : x > 9223372036854775807
  · simp [kayoI64Checked, kayoCheckI64, hi]; omega
  by_cases lo : x < -9223372036854775808 <;> simp [kayoI64Checked, kayoCheckI64, hi, lo] <;> omega

theorem kayoI64Saturating_bounds (x : Int) :
    -9223372036854775808 ≤ kayoI64Saturating x ∧ kayoI64Saturating x ≤ 9223372036854775807 := by
  unfold kayoI64Saturating
  omega

def kayoI64CheckedAdd (a b : Int) : Option Int := kayoI64Checked (a + b)
def kayoI64SaturatingAdd (a b : Int) : Int := kayoI64Saturating (a + b)

theorem kayoI64CheckedAdd_ok_iff (a b v : Int) :
    kayoI64CheckedAdd a b = some v ↔
      -9223372036854775808 ≤ a + b ∧ a + b ≤ 9223372036854775807 ∧ a + b = v :=
  kayoI64Checked_ok_iff _ _

theorem kayoI64SaturatingAdd_bounds (a b : Int) :
    -9223372036854775808 ≤ kayoI64SaturatingAdd a b ∧ kayoI64SaturatingAdd a b ≤ 9223372036854775807 :=
  kayoI64Saturating_bounds _

def kayoI64CheckedSub (a b : Int) : Option Int := kayoI64Checked (a - b)
def kayoI64SaturatingSub (a b : Int) : Int := kayoI64Saturating (a - b)

theorem kayoI64CheckedSub_ok_iff (a b v : Int) :
    kayoI64CheckedSub a b = some v ↔
      -9223372036854775808 ≤ a - b ∧ a - b ≤ 9223372036854775807 ∧ a - b = v :=
  kayoI64Checked_ok_iff _ _

theorem kayoI64SaturatingSub_bounds (a b : Int) :
    -9223372036854775808 ≤ kayoI64SaturatingSub a b ∧ kayoI64SaturatingSub a b ≤ 9223372036854775807 :=
  kayoI64Saturating_bounds _

def kayoI64CheckedMul (a b : Int) : Option Int := kayoI64Checked (a * b)
def kayoI64SaturatingMul (a b : Int) : Int := kayoI64Saturating (a * b)

theorem kayoI64CheckedMul_ok_iff (a b v : Int) :
    kayoI64CheckedMul a b = some v ↔
      -9223372036854775808 ≤ a * b ∧ a * b ≤ 9223372036854775807 ∧ a * b = v :=
  kayoI64Checked_ok_iff _ _

theorem kayoI64SaturatingMul_bounds (a b : Int) :
    -9223372036854775808 ≤ kayoI64SaturatingMul a b ∧ kayoI64SaturatingMul a b ≤ 9223372036854775807 :=
  kayoI64Saturating_bounds _

def kayoI64CheckedDiv (a b : Int) : Option Int :=
  match kayoI64Div a b with | .ok v => some v | _ => none

def kayoI64CheckedRem (a b : Int) : Option Int :=
  match kayoI64Rem a b with | .ok v => some v | _ => none

def kayoCheckedAdd {α : Type} [KayoInt α] (a b : α) : Option α :=
  match KayoInt.kAdd a b with | .ok v => some v | _ => none

def kayoCheckedSub {α : Type} [KayoInt α] (a b : α) : Option α :=
  match KayoInt.kSub a b with | .ok v => some v | _ => none

def kayoCheckedMul {α : Type} [KayoInt α] (a b : α) : Option α :=
  match KayoInt.kMul a b with | .ok v => some v | _ => none

def kayoCheckedDiv {α : Type} [KayoInt α] (a b : α) : Option α :=
  match KayoInt.kDiv a b with | .ok v => some v | _ => none

def kayoCheckedRem {α : Type} [KayoInt α] (a b : α) : Option α :=
  match KayoInt.kRem a b with | .ok v => some v | _ => none

def kayoSatSub {α : Type} [KayoInt α] (a b : α) : α :=
  match KayoInt.kSub a b with | .ok v => v | _ => KayoInt.kOfNat 0

def kayoSatAddU8 (a b : UInt8) : UInt8 := if a.toNat + b.toNat > 255 then 255 else a + b
def kayoSatAddU16 (a b : UInt16) : UInt16 := if a.toNat + b.toNat > 65535 then 65535 else a + b
def kayoSatAddU32 (a b : UInt32) : UInt32 := if a.toNat + b.toNat > 4294967295 then 4294967295 else a + b
def kayoSatAddU64 (a b : UInt64) : UInt64 := if a.toNat + b.toNat > 18446744073709551615 then 18446744073709551615 else a + b
def kayoSatAddU256 (a b : KayoU256) : KayoU256 := if a.val + b.val > KAYO_U256_MAX then ⟨KAYO_U256_MAX⟩ else ⟨a.val + b.val⟩
def kayoSatMulU8 (a b : UInt8) : UInt8 := if a.toNat * b.toNat > 255 then 255 else a * b
def kayoSatMulU16 (a b : UInt16) : UInt16 := if a.toNat * b.toNat > 65535 then 65535 else a * b
def kayoSatMulU32 (a b : UInt32) : UInt32 := if a.toNat * b.toNat > 4294967295 then 4294967295 else a * b
def kayoSatMulU64 (a b : UInt64) : UInt64 := if a.toNat * b.toNat > 18446744073709551615 then 18446744073709551615 else a * b
def kayoSatMulU256 (a b : KayoU256) : KayoU256 := if a.val * b.val > KAYO_U256_MAX then ⟨KAYO_U256_MAX⟩ else ⟨a.val * b.val⟩

def kayoWrapAddU8 (a b : UInt8) : UInt8 := a + b
def kayoWrapSubU8 (a b : UInt8) : UInt8 := a - b
def kayoWrapMulU8 (a b : UInt8) : UInt8 := a * b
def kayoWrapAddU16 (a b : UInt16) : UInt16 := a + b
def kayoWrapSubU16 (a b : UInt16) : UInt16 := a - b
def kayoWrapMulU16 (a b : UInt16) : UInt16 := a * b
def kayoWrapAddU32 (a b : UInt32) : UInt32 := a + b
def kayoWrapSubU32 (a b : UInt32) : UInt32 := a - b
def kayoWrapMulU32 (a b : UInt32) : UInt32 := a * b
def kayoWrapAddU64 (a b : UInt64) : UInt64 := a + b
def kayoWrapSubU64 (a b : UInt64) : UInt64 := a - b
def kayoWrapMulU64 (a b : UInt64) : UInt64 := a * b
def kayoWrapAddU256 (a b : KayoU256) : KayoU256 := ⟨(a.val + b.val) % KAYO_U256_MOD⟩
def kayoWrapSubU256 (a b : KayoU256) : KayoU256 := ⟨(a.val + KAYO_U256_MOD - (b.val % KAYO_U256_MOD)) % KAYO_U256_MOD⟩
def kayoWrapMulU256 (a b : KayoU256) : KayoU256 := ⟨(a.val * b.val) % KAYO_U256_MOD⟩
def kayoWrapAddI64 (a b : Int) : Int := ((a + b + 9223372036854775808) % 18446744073709551616) - 9223372036854775808
def kayoWrapSubI64 (a b : Int) : Int := ((a - b + 9223372036854775808) % 18446744073709551616) - 9223372036854775808
def kayoWrapMulI64 (a b : Int) : Int := ((a * b + 9223372036854775808) % 18446744073709551616) - 9223372036854775808
def kayoU64ToI64 (u : UInt64) : Int :=
  if u.toNat >= 9223372036854775808 then Int.ofNat u.toNat - 18446744073709551616 else Int.ofNat u.toNat
def kayoI64ToU64 (i : Int) : UInt64 :=
  UInt64.ofNat ((i % 18446744073709551616 + 18446744073709551616) % 18446744073709551616).toNat
def kayoIntToU256 (i : Int) : KayoU256 :=
  let m : Int := Int.ofNat KAYO_U256_MOD
  ⟨((i % m + m) % m).toNat⟩

theorem u8_kAdd_ok_iff (a b : UInt8) :
    KayoInt.kAdd a b = .ok (UInt8.ofNat (a.toNat + b.toNat)) ↔ a.toNat + b.toNat ≤ 255 := by
  simp [KayoInt.kAdd, Nat.not_lt]

theorem u8_kSub_ok_iff (a b : UInt8) :
    KayoInt.kSub a b = .ok (UInt8.ofNat (a.toNat - b.toNat)) ↔ b.toNat ≤ a.toNat := by
  simp [KayoInt.kSub, Nat.not_lt]

theorem u8_kMul_ok_iff (a b : UInt8) :
    KayoInt.kMul a b = .ok (UInt8.ofNat (a.toNat * b.toNat)) ↔ a.toNat * b.toNat ≤ 255 := by
  simp [KayoInt.kMul, Nat.not_lt]

theorem u64_kAdd_ok_iff (a b : UInt64) :
    KayoInt.kAdd a b = .ok (UInt64.ofNat (a.toNat + b.toNat)) ↔ a.toNat + b.toNat ≤ 18446744073709551615 := by
  simp [KayoInt.kAdd, Nat.not_lt]

theorem u64_kSub_ok_iff (a b : UInt64) :
    KayoInt.kSub a b = .ok (UInt64.ofNat (a.toNat - b.toNat)) ↔ b.toNat ≤ a.toNat := by
  simp [KayoInt.kSub, Nat.not_lt]

theorem u256_kAdd_ok_iff (a b : KayoU256) :
    KayoInt.kAdd a b = .ok ⟨a.val + b.val⟩ ↔ a.val + b.val ≤ KAYO_U256_MAX := by
  simp [KayoInt.kAdd, Nat.not_lt]

theorem u256_kSub_ok_iff (a b : KayoU256) :
    KayoInt.kSub a b = .ok ⟨a.val - b.val⟩ ↔ b.val ≤ a.val := by
  simp [KayoInt.kSub, Nat.not_lt]

theorem u256_kMul_ok_iff (a b : KayoU256) :
    KayoInt.kMul a b = .ok ⟨a.val * b.val⟩ ↔ a.val * b.val ≤ KAYO_U256_MAX := by
  simp [KayoInt.kMul, Nat.not_lt]

theorem kayoCheckI64_ok_iff (x : Int) :
    kayoCheckI64 x = .ok x ↔ -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 := by
  unfold kayoCheckI64
  split <;> simp <;> omega

@[simp] theorem u8_kDiv_zero (a : UInt8) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u8_kRem_zero (a : UInt8) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u16_kDiv_zero (a : UInt16) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u16_kRem_zero (a : UInt16) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u32_kDiv_zero (a : UInt32) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u32_kRem_zero (a : UInt32) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u64_kDiv_zero (a : UInt64) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u64_kRem_zero (a : UInt64) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u256_kDiv_zero (a : KayoU256) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem u256_kRem_zero (a : KayoU256) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem nat_kDiv_zero (a : Nat) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem nat_kRem_zero (a : Nat) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem int_kDiv_zero (a : Int) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem int_kRem_zero (a : Int) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_div_zero (a : Int) : kayoI64Div a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_rem_zero (a : Int) : kayoI64Rem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_checked_div_zero (a : Int) : kayoI64CheckedDiv a 0 = none := rfl
@[simp] theorem i64_checked_rem_zero (a : Int) : kayoI64CheckedRem a 0 = none := rfl

end KayoSpec
