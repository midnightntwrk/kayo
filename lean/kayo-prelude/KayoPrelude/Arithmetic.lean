module

public import KayoPrelude.Canon

@[expose] public section
namespace KayoSpec

def KAYO_U256_MAX : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639935
def KAYO_U256_MOD : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639936

structure KayoU256 where
  bits : BitVec 256
  deriving Repr, DecidableEq, Inhabited

def KayoU256.val (u : KayoU256) : Nat := u.bits.toNat

def KayoU256.ofNat (n : Nat) : KayoU256 := ⟨BitVec.ofNat 256 n⟩

theorem KayoU256.val_lt (u : KayoU256) : u.val < KAYO_U256_MOD := u.bits.isLt

theorem KayoU256.val_le (u : KayoU256) : u.val ≤ KAYO_U256_MAX :=
  Nat.le_of_lt_succ u.bits.isLt

@[ext] theorem KayoU256.ext {a b : KayoU256} (h : a.bits = b.bits) : a = b := by
  cases a; cases b; cases h; rfl

theorem KayoU256.eq_of_val_eq {a b : KayoU256} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg KayoU256.mk (BitVec.eq_of_toNat_eq h)

instance (n : Nat) : OfNat KayoU256 n where
  ofNat := KayoU256.ofNat n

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
    res.map KayoU256.ofNat

class KayoBitPattern (α : Type) where
  bitsNat : α → Nat

instance : KayoBitPattern Int64 where bitsNat x := x.toBitVec.toNat
instance : KayoBitPattern UInt8 where bitsNat x := x.toNat
instance : KayoBitPattern UInt16 where bitsNat x := x.toNat
instance : KayoBitPattern UInt32 where bitsNat x := x.toNat
instance : KayoBitPattern UInt64 where bitsNat x := x.toNat
instance : KayoBitPattern KayoU256 where bitsNat x := x.val

theorem i64_bits_correct (x : Int64) : KayoBitPattern.bitsNat x = x.toBitVec.toNat := rfl

theorem i64_bit_slice (x : Int64) (shift width : Nat) :
    Nat.land (Nat.shiftRight (KayoBitPattern.bitsNat x) shift) (2 ^ width - 1) =
    Nat.land (Nat.shiftRight x.toBitVec.toNat shift) (2 ^ width - 1) := rfl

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
  min sh 64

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
  kAdd a b := let s := a.val + b.val; if s > KAYO_U256_MAX then .refused "int-overflow" else .ok (KayoU256.ofNat s)
  kSub a b := if a.val < b.val then .refused "int-underflow" else .ok (KayoU256.ofNat (a.val - b.val))
  kMul a b := let p := a.val * b.val; if p > KAYO_U256_MAX then .refused "int-overflow" else .ok (KayoU256.ofNat p)
  kDiv a b := if b.val == 0 then .refused "div-by-zero" else .ok (KayoU256.ofNat (a.val / b.val))
  kRem a b := if b.val == 0 then .refused "div-by-zero" else .ok (KayoU256.ofNat (a.val % b.val))
  kTruncDiv a b := if b.val == 0 then .refused "div-by-zero" else .ok (KayoU256.ofNat (a.val / b.val))
  kTruncRem a b := if b.val == 0 then .refused "div-by-zero" else .ok (KayoU256.ofNat (a.val % b.val))
  kNeg a := if a.val == 0 then .ok (KayoU256.ofNat 0) else .refused "int-underflow"
  kBitAnd a b := ⟨a.bits &&& b.bits⟩
  kBitOr a b := ⟨a.bits ||| b.bits⟩
  kBitXor a b := ⟨a.bits ^^^ b.bits⟩
  kShl a sh := if sh >= 256 then KayoU256.ofNat 0 else ⟨a.bits <<< sh⟩
  kShr a sh := if sh >= 256 then KayoU256.ofNat 0 else ⟨a.bits >>> sh⟩
  kToNat a := a.val
  kOfNat n := KayoU256.ofNat n

def kayoCheckUnsigned (x upper : Int) : KayoRes Int :=
  if x < 0 then .refused "int-underflow"
  else if x > upper then .refused "int-overflow"
  else .ok x

-- Compatibility name for proofs unfolding the checked arithmetic instance.
def kayoCheckInt (x : Int) : KayoRes Int := .ok x

def kayoNatAndNot (m n : Nat) : Nat := m ^^^ (m &&& n)

def kayoIntAnd : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m &&& n)
  | .ofNat m, .negSucc n => .ofNat (kayoNatAndNot m n)
  | .negSucc m, .ofNat n => .ofNat (kayoNatAndNot n m)
  | .negSucc m, .negSucc n => .negSucc (m ||| n)

def kayoIntOr : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ||| n)
  | .ofNat m, .negSucc n => .negSucc (kayoNatAndNot n m)
  | .negSucc m, .ofNat n => .negSucc (kayoNatAndNot m n)
  | .negSucc m, .negSucc n => .negSucc (m &&& n)

def kayoIntXor : Int → Int → Int
  | .ofNat m, .ofNat n => .ofNat (m ^^^ n)
  | .ofNat m, .negSucc n => .negSucc (m ^^^ n)
  | .negSucc m, .ofNat n => .negSucc (m ^^^ n)
  | .negSucc m, .negSucc n => .ofNat (m ^^^ n)

instance : KayoInt Int where
  kAdd a b := kayoCheckInt (a + b)
  kSub a b := kayoCheckInt (a - b)
  kMul a b := kayoCheckInt (a * b)
  kDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a / b)
  kRem a b := if b == 0 then .refused "div-by-zero" else .ok (a % b)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else .ok (a.tdiv b)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else .ok (a.tmod b)
  kNeg a := .ok (-a)
  kBitAnd := kayoIntAnd
  kBitOr := kayoIntOr
  kBitXor := kayoIntXor
  kShl a sh := a <<< sh
  kShr a sh := a >>> sh
  kToNat a := a.toNat
  kOfNat n := Int.ofNat n

@[simp] theorem int_kAdd (a b : Int) : KayoInt.kAdd a b = KayoRes.ok (a + b) := rfl
@[simp] theorem int_kSub (a b : Int) : KayoInt.kSub a b = KayoRes.ok (a - b) := rfl
@[simp] theorem int_kMul (a b : Int) : KayoInt.kMul a b = KayoRes.ok (a * b) := rfl
@[simp] theorem int_kNeg (a : Int) : KayoInt.kNeg a = KayoRes.ok (-a) := rfl

def kayoCheckI64 (x : Int) : KayoRes Int64 :=
  if x > 9223372036854775807 then .refused "int-overflow"
  else if x < -9223372036854775808 then .refused "int-underflow"
  else .ok (Int64.ofInt x)

instance : KayoInt Int64 where
  kAdd a b := kayoCheckI64 (a.toInt + b.toInt)
  kSub a b := kayoCheckI64 (a.toInt - b.toInt)
  kMul a b := kayoCheckI64 (a.toInt * b.toInt)
  kDiv a b := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a.toInt / b.toInt)
  kRem a b := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a.toInt % b.toInt)
  kTruncDiv a b := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a.toInt.tdiv b.toInt)
  kTruncRem a b := if b == 0 then .refused "div-by-zero" else kayoCheckI64 (a.toInt.tmod b.toInt)
  kNeg a := kayoCheckI64 (-a.toInt)
  kBitAnd a b := a &&& b
  kBitOr a b := a ||| b
  kBitXor a b := a ^^^ b
  kShl a sh := Int64.ofBitVec (a.toBitVec <<< kayoHostShift sh)
  kShr a sh := Int64.ofInt (a.toInt >>> kayoHostShift sh)
  kToNat a := a.toInt.toNat
  kOfNat n := Int64.ofNat n

def kayoI64Add (a b : Int64) : KayoRes Int64 := KayoInt.kAdd a b
def kayoI64Sub (a b : Int64) : KayoRes Int64 := KayoInt.kSub a b
def kayoI64Mul (a b : Int64) : KayoRes Int64 := KayoInt.kMul a b
def kayoI64Div (a b : Int64) : KayoRes Int64 := KayoInt.kDiv a b
def kayoI64Rem (a b : Int64) : KayoRes Int64 := KayoInt.kRem a b
def kayoI64TruncDiv (a b : Int64) : KayoRes Int64 := KayoInt.kTruncDiv a b
def kayoI64TruncRem (a b : Int64) : KayoRes Int64 := KayoInt.kTruncRem a b
def kayoI64Neg (a : Int64) : KayoRes Int64 := KayoInt.kNeg a

def kayoI64Checked (x : Int) : Option Int64 :=
  match kayoCheckI64 x with
  | .ok v => some v
  | .refused _ => none

def kayoI64Saturating (x : Int) : Int64 :=
  Int64.ofInt (max (-9223372036854775808) (min x 9223372036854775807))

def kayoI64CheckedAdd (a b : Int64) : Option Int64 := kayoI64Checked (a.toInt + b.toInt)
def kayoI64SaturatingAdd (a b : Int64) : Int64 := kayoI64Saturating (a.toInt + b.toInt)
def kayoI64CheckedSub (a b : Int64) : Option Int64 := kayoI64Checked (a.toInt - b.toInt)
def kayoI64SaturatingSub (a b : Int64) : Int64 := kayoI64Saturating (a.toInt - b.toInt)
def kayoI64CheckedMul (a b : Int64) : Option Int64 := kayoI64Checked (a.toInt * b.toInt)
def kayoI64SaturatingMul (a b : Int64) : Int64 := kayoI64Saturating (a.toInt * b.toInt)
def kayoI64CheckedDiv (a b : Int64) : Option Int64 :=
  match KayoInt.kDiv a b with | .ok v => some v | _ => none
def kayoI64CheckedRem (a b : Int64) : Option Int64 :=
  match KayoInt.kRem a b with | .ok v => some v | _ => none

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
def kayoSatAddU256 (a b : KayoU256) : KayoU256 := if a.val + b.val > KAYO_U256_MAX then KayoU256.ofNat KAYO_U256_MAX else KayoU256.ofNat (a.val + b.val)
def kayoSatMulU8 (a b : UInt8) : UInt8 := if a.toNat * b.toNat > 255 then 255 else a * b
def kayoSatMulU16 (a b : UInt16) : UInt16 := if a.toNat * b.toNat > 65535 then 65535 else a * b
def kayoSatMulU32 (a b : UInt32) : UInt32 := if a.toNat * b.toNat > 4294967295 then 4294967295 else a * b
def kayoSatMulU64 (a b : UInt64) : UInt64 := if a.toNat * b.toNat > 18446744073709551615 then 18446744073709551615 else a * b
def kayoSatMulU256 (a b : KayoU256) : KayoU256 := if a.val * b.val > KAYO_U256_MAX then KayoU256.ofNat KAYO_U256_MAX else KayoU256.ofNat (a.val * b.val)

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
def kayoWrapAddU256 (a b : KayoU256) : KayoU256 := ⟨a.bits + b.bits⟩
def kayoWrapSubU256 (a b : KayoU256) : KayoU256 := ⟨a.bits - b.bits⟩
def kayoWrapMulU256 (a b : KayoU256) : KayoU256 := ⟨a.bits * b.bits⟩
def kayoWrapAddI64 (a b : Int64) : Int64 := a + b
def kayoWrapSubI64 (a b : Int64) : Int64 := a - b
def kayoWrapMulI64 (a b : Int64) : Int64 := a * b
def kayoU64ToI64 (u : UInt64) : Int64 := Int64.ofBitVec u.toBitVec
def kayoI64ToU64 (i : Int64) : UInt64 := UInt64.ofBitVec i.toBitVec
def kayoI64ToInt (i : Int64) : Int := i.toInt
def kayoIntToI64 (i : Int) : Int64 := Int64.ofInt i
def kayoIntToU256 (i : Int) : KayoU256 := ⟨BitVec.ofInt 256 i⟩

@[simp] theorem kayoWrapSub_kayoWrapAdd_u256 (a b : KayoU256) :
    kayoWrapSubU256 (kayoWrapAddU256 a b) b = a := by
  cases a with | mk x =>
  cases b with | mk y =>
  apply congrArg KayoU256.mk
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have hy := y.isLt
  simp only [kayoWrapAddU256, BitVec.toNat_sub, BitVec.toNat_add]
  omega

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
    KayoInt.kAdd a b = .ok (KayoU256.ofNat (a.val + b.val)) ↔ a.val + b.val ≤ KAYO_U256_MAX := by
  simp [KayoInt.kAdd, Nat.not_lt]

theorem u256_kSub_ok_iff (a b : KayoU256) :
    KayoInt.kSub a b = .ok (KayoU256.ofNat (a.val - b.val)) ↔ b.val ≤ a.val := by
  simp [KayoInt.kSub, Nat.not_lt]

theorem u256_kMul_ok_iff (a b : KayoU256) :
    KayoInt.kMul a b = .ok (KayoU256.ofNat (a.val * b.val)) ↔ a.val * b.val ≤ KAYO_U256_MAX := by
  simp [KayoInt.kMul, Nat.not_lt]

theorem kayoCheckI64_ok_iff (x : Int) :
    kayoCheckI64 x = .ok (Int64.ofInt x) ↔ -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 := by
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
@[simp] theorem int_kDiv_zero (a : Int) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem int_kRem_zero (a : Int) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_kDiv_zero (a : Int64) : KayoInt.kDiv a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_kRem_zero (a : Int64) : KayoInt.kRem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_div_zero (a : Int64) : kayoI64Div a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_rem_zero (a : Int64) : kayoI64Rem a 0 = .refused "div-by-zero" := rfl
@[simp] theorem i64_checked_div_zero (a : Int64) : kayoI64CheckedDiv a 0 = none := rfl
@[simp] theorem i64_checked_rem_zero (a : Int64) : kayoI64CheckedRem a 0 = none := rfl

section
variable {n : Nat}

def kayoClz (a : BitVec n) : BitVec n :=
  BitVec.ofNat n (if a = 0 then n else n - 1 - Nat.log2 a.toNat)

def kayoCtz (a : BitVec n) : BitVec n :=
  BitVec.ofNat n (((List.range n).find? a.getLsbD).getD n)

def kayoPopcnt (a : BitVec n) : BitVec n :=
  BitVec.ofNat n ((List.range n).countP a.getLsbD)

@[csimp] theorem kayoCtz_eq_ctz : @kayoCtz = @BitVec.ctz := by
  funext n a
  by_cases h : a = 0
  · subst a
    have hnone : (List.range n).find? (0#n).getLsbD = none := by simp [List.find?_eq_none]
    simp [kayoCtz, hnone]
  · have hbit := BitVec.getLsbD_true_ctz_of_ne_zero h
    have hlt := BitVec.lt_of_getLsbD hbit
    have hfind : (List.range n).find? a.getLsbD = some a.ctz.toNat := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨hbit, a.ctz.toNat, by simpa using hlt, by simp, ?_⟩
      intro i hi
      simpa using BitVec.getLsbD_false_of_lt_ctz (x := a) hi
    simp [kayoCtz, hfind]

@[csimp] theorem kayoPopcnt_eq_cpop : @kayoPopcnt = @BitVec.cpop := by
  funext n a
  have h (m : Nat) : (List.range m).countP a.getLsbD = a.cpopNatRec m 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.countP_append, ih, BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add]
      cases hbit : a.getLsbD m <;> simp [hbit]
  simp [kayoPopcnt, BitVec.cpop, h]

def kayoRotl (a k : BitVec n) := a.rotateLeft (k.toNat % n)
def kayoRotr (a k : BitVec n) := a.rotateRight (k.toNat % n)

def kayoLtS (a b : BitVec n) := a.slt b
def kayoLeS (a b : BitVec n) := a.sle b
def kayoGtS (a b : BitVec n) := b.slt a
def kayoGeS (a b : BitVec n) := b.sle a

def kayoDivS (a b : BitVec n) : KayoRes (BitVec n) :=
  if b = 0 then .refused "div-by-zero"
  else if a = BitVec.intMin n ∧ b = -1 then .refused "signed-div-overflow"
  else .ok (a.sdiv b)

def kayoRemS (a b : BitVec n) : KayoRes (BitVec n) :=
  if b = 0 then .refused "div-by-zero" else .ok (a.srem b)

def kayoCheckedDivS (a b : BitVec n) : Option (BitVec n) :=
  match kayoDivS a b with | .ok v => some v | _ => none

def kayoCheckedRemS (a b : BitVec n) : Option (BitVec n) :=
  match kayoRemS a b with | .ok v => some v | _ => none

def kayoShrSMasked (a k : BitVec n) := a.sshiftRight (k.toNat % n)
def kayoShrSSat (a k : BitVec n) := a.sshiftRight (min k.toNat (n - 1))

def kayoSext (a : BitVec n) (m : UInt32) : KayoRes (BitVec n) :=
  if m.toNat = 0 then .refused "sext-zero-width"
  else if n ≤ m.toNat then .ok a
  else .ok ((a.truncate m.toNat).signExtend n)

theorem kayoDivS_ok_mul_add {a b q r : BitVec n}
    (hq : kayoDivS a b = .ok q) (hr : kayoRemS a b = .ok r) :
    q * b + r = a := by
  unfold kayoDivS at hq
  split at hq
  · contradiction
  next hb =>
    split at hq
    · contradiction
    next safe =>
      have h := BitVec.toInt_sdiv_of_ne_or_ne a b (by
        by_cases ha : a = BitVec.intMin n
        · exact .inr fun h => safe ⟨ha, h⟩
        · exact .inl ha)
      rw [kayoRemS, ite_eq_right hb] at hr
      cases hq
      cases hr
      have eq := Int.tdiv_mul_add_tmod a.toInt b.toInt
      rw [← h, ← BitVec.toInt_srem] at eq
      simpa only [BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_toInt] using
        congrArg (BitVec.ofInt n) eq

theorem kayoShrSSat_eq_masked_of_lt (a k : BitVec n) (h : k.toNat < n) :
    kayoShrSSat a k = kayoShrSMasked a k := by
  rw [kayoShrSSat, kayoShrSMasked, Nat.mod_eq_of_lt h, Nat.min_eq_left (by omega)]

theorem kayoRotl_rotr_inv (a k : BitVec n) : kayoRotr (kayoRotl a k) k = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk := Nat.mod_lt k.toNat (show 0 < n by omega)
  rw [kayoRotr, kayoRotl, BitVec.getLsbD_rotateRight_of_lt hk]
  split
  · rw [BitVec.getLsbD_rotateLeft_of_le hk, ite_eq_right (by omega),
        decide_eq_true (by omega), Bool.true_and, Nat.add_sub_cancel_left]
  · rw [decide_eq_true hi, Bool.true_and, BitVec.getLsbD_rotateLeft_of_le hk,
        ite_eq_left (by omega), Nat.add_sub_of_le (by omega)]

theorem kayoRemS_intMin_negOne (hn : 0 < n) :
    kayoRemS (BitVec.intMin n) (-1) = .ok 0 := by
  have h : (-1 : BitVec n) ≠ 0 := mt BitVec.neg_one_eq_zero_iff.mp (Nat.ne_of_gt hn)
  rw [kayoRemS, ite_eq_right h]
  congr 1
  apply BitVec.srem_zero_of_dvd
  have he : (-1 : BitVec n) = BitVec.allOnes n := BitVec.neg_one_eq_allOnes
  rw [he, BitVec.toInt_allOnes, ite_eq_left hn]
  simp

end

class KayoFixedWidth (α : Type) where
  kClz : α → α
  kCtz : α → α
  kPopcnt : α → α
  kRotl : α → α → α
  kRotr : α → α → α
  kLtS : α → α → Bool
  kLeS : α → α → Bool
  kGtS : α → α → Bool
  kGeS : α → α → Bool
  kDivS : α → α → KayoRes α
  kRemS : α → α → KayoRes α
  kCheckedDivS : α → α → Option α
  kCheckedRemS : α → α → Option α
  kShrSMasked : α → α → α
  kShrSSat : α → α → α
  kSext : α → UInt32 → KayoRes α

@[instance_reducible] def KayoFixedWidth.ofBits {α : Type} {n : Nat}
    (bits : α → BitVec n) (wrap : BitVec n → α) : KayoFixedWidth α where
  kClz a := wrap (kayoClz (bits a))
  kCtz a := wrap (kayoCtz (bits a))
  kPopcnt a := wrap (kayoPopcnt (bits a))
  kRotl a k := wrap (kayoRotl (bits a) (bits k))
  kRotr a k := wrap (kayoRotr (bits a) (bits k))
  kLtS a b := kayoLtS (bits a) (bits b)
  kLeS a b := kayoLeS (bits a) (bits b)
  kGtS a b := kayoGtS (bits a) (bits b)
  kGeS a b := kayoGeS (bits a) (bits b)
  kDivS a b := wrap <$> kayoDivS (bits a) (bits b)
  kRemS a b := wrap <$> kayoRemS (bits a) (bits b)
  kCheckedDivS a b := wrap <$> kayoCheckedDivS (bits a) (bits b)
  kCheckedRemS a b := wrap <$> kayoCheckedRemS (bits a) (bits b)
  kShrSMasked a k := wrap (kayoShrSMasked (bits a) (bits k))
  kShrSSat a k := wrap (kayoShrSSat (bits a) (bits k))
  kSext a m := wrap <$> kayoSext (bits a) m

instance : KayoFixedWidth UInt8 := .ofBits UInt8.toBitVec UInt8.ofBitVec
instance : KayoFixedWidth UInt16 := .ofBits UInt16.toBitVec UInt16.ofBitVec
instance : KayoFixedWidth UInt32 := .ofBits UInt32.toBitVec UInt32.ofBitVec
instance : KayoFixedWidth UInt64 := .ofBits UInt64.toBitVec UInt64.ofBitVec
instance : KayoFixedWidth KayoU256 := .ofBits KayoU256.bits KayoU256.mk

example : KayoFixedWidth.kDivS (249 : UInt8) 3 = .ok 254 := rfl
example : KayoFixedWidth.kRemS (249 : UInt8) 3 = .ok 255 := rfl
example : KayoFixedWidth.kCheckedDivS (128 : UInt8) 255 = none := rfl
example : KayoFixedWidth.kCheckedRemS (128 : UInt8) 255 = some 0 := rfl
example : KayoFixedWidth.kSext (0x80 : UInt16) 8 = .ok 0xff80 := rfl
example : KayoFixedWidth.kShrSMasked (0x80000000 : UInt32) 32 = 0x80000000 := rfl
example : KayoFixedWidth.kShrSSat (0x80000000 : UInt32) 32 = 0xffffffff := rfl
example : KayoFixedWidth.kClz (0 : UInt64) = 64 := rfl
example : KayoFixedWidth.kCtz (0 : KayoU256) = 256 := rfl
example : KayoFixedWidth.kPopcnt (0x81 : UInt8) = 2 := rfl

end KayoSpec
