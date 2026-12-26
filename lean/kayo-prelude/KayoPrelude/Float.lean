module

public import KayoPrelude.Canon
public import KayoPrelude.Collections

@[expose] public section

namespace KayoSpec

def rawNaN32 (b : BitVec 32) : Bool :=
  (b &&& 0x7F800000#32) == 0x7F800000#32 && (b &&& 0x007FFFFF#32) != 0#32

def canon32 (b : BitVec 32) : BitVec 32 :=
  if rawNaN32 b then 0x7FC00000#32 else b

theorem canon32_idem (b : BitVec 32) : canon32 (canon32 b) = canon32 b := by
  unfold canon32
  split
  · decide
  · simp

structure KayoF32 where
  bits : BitVec 32
  canonical : canon32 bits = bits
  deriving DecidableEq

namespace KayoF32

def ofRaw (b : BitVec 32) : KayoF32 := ⟨canon32 b, canon32_idem b⟩

@[ext] theorem ext {x y : KayoF32} (h : x.bits = y.bits) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance : Inhabited KayoF32 := ⟨ofRaw 0⟩
instance : Repr KayoF32 where reprPrec x p := reprPrec x.bits p
instance : BEq KayoF32 := ⟨fun x y => x.bits == y.bits⟩

end KayoF32

def rawNaN64 (b : BitVec 64) : Bool :=
  (b &&& 0x7FF0000000000000#64) == 0x7FF0000000000000#64 && (b &&& 0x000FFFFFFFFFFFFF#64) != 0#64

def canon64 (b : BitVec 64) : BitVec 64 :=
  if rawNaN64 b then 0x7FF8000000000000#64 else b

theorem canon64_idem (b : BitVec 64) : canon64 (canon64 b) = canon64 b := by
  unfold canon64
  split
  · decide
  · simp

structure KayoF64 where
  bits : BitVec 64
  canonical : canon64 bits = bits
  deriving DecidableEq

namespace KayoF64

def ofRaw (b : BitVec 64) : KayoF64 := ⟨canon64 b, canon64_idem b⟩

@[ext] theorem ext {x y : KayoF64} (h : x.bits = y.bits) : x = y := by
  cases x
  cases y
  cases h
  rfl

instance : Inhabited KayoF64 := ⟨ofRaw 0⟩
instance : Repr KayoF64 where reprPrec x p := reprPrec x.bits p
instance : BEq KayoF64 := ⟨fun x y => x.bits == y.bits⟩

end KayoF64

def ieeeHexDigitLower (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def ieeeToFixedHex (n : Nat) (width : Nat) : String :=
  let rec go (w : Nat) (v : Nat) (acc : List Char) : List Char :=
    match w with
    | 0 => acc
    | k + 1 => go k (v / 16) (ieeeHexDigitLower (v % 16) :: acc)
  String.ofList (go width n [])

inductive IeeeUnpacked where
  | nan
  | inf (neg : Bool)
  | zero (neg : Bool)
  | finite (neg : Bool) (sig : Nat) (exp : Int)

def ieeeExpBits (prec : Nat) : Nat :=
  if prec == 24 then 8 else 11

def ieeePackNan (prec : Nat) : Nat :=
  if prec == 24 then 0x7FC00000 else 0x7FF8000000000000

def ieeePackZero (neg : Bool) (prec : Nat) : Nat :=
  let shift := (prec - 1) + ieeeExpBits prec
  if neg then 1 <<< shift else 0

def ieeePackInf (neg : Bool) (prec : Nat) : Nat :=
  let fracBits := prec - 1
  let ebits := ieeeExpBits prec
  let maxExp := (1 <<< ebits) - 1
  let signBit := if neg then 1 <<< (fracBits + ebits) else 0
  signBit ||| (maxExp <<< fracBits)

def ieeeUnpack (bits : Nat) (prec : Nat) (emax : Int) : IeeeUnpacked :=
  let fracBits := prec - 1
  let ebits := ieeeExpBits prec
  let maxExp := (1 <<< ebits) - 1
  let fracMask := (1 <<< fracBits) - 1
  let neg := ((bits >>> (fracBits + ebits)) &&& 1) != 0
  let rawExp := (bits >>> fracBits) &&& maxExp
  let frac := bits &&& fracMask
  if rawExp == maxExp then
    if frac != 0 then .nan else .inf neg
  else if rawExp == 0 then
    if frac == 0 then .zero neg
    else
      let emin := 1 - emax
      .finite neg frac (emin - Int.ofNat fracBits)
  else
    .finite neg (frac ||| (1 <<< fracBits)) (Int.ofNat rawExp - emax - Int.ofNat fracBits)

def ieeeBitLen (n : Nat) : Nat :=
  if n == 0 then 0 else Nat.log2 n + 1

def ieeePack (neg : Bool) (sig : Nat) (exp : Int) (prec : Nat) (emax : Int) : Nat :=
  if sig == 0 then ieeePackZero neg prec
  else
    let emin := 1 - emax
    let fracBits := prec - 1
    let minSub := emin - Int.ofNat fracBits
    let floorLog2 := exp + Int.ofNat (ieeeBitLen sig) - 1
    if floorLog2 > emax then ieeePackInf neg prec
    else if floorLog2 < minSub - 1 then ieeePackZero neg prec
    else
      let targetExp := max (floorLog2 - Int.ofNat prec + 1) minSub
      let shift := targetExp - exp
      let q0 : Nat :=
        if shift > 0 then
          let k := shift.toNat
          let quot := sig >>> k
          let roundBit := ((sig >>> (k - 1)) &&& 1) != 0
          let lowerMask := (1 <<< (k - 1)) - 1
          let sticky := (sig &&& lowerMask) != 0
          if roundBit && (sticky || (quot &&& 1) != 0) then quot + 1 else quot
        else if shift < 0 then
          sig <<< (-shift).toNat
        else
          sig
      if q0 == 0 then ieeePackZero neg prec
      else
        let (q, u) :=
          if ieeeBitLen q0 > prec then (q0 >>> 1, targetExp + 1)
          else (q0, targetExp)
        let finalBits := ieeeBitLen q
        let finalTop := u + Int.ofNat finalBits - 1
        if finalTop > emax then ieeePackInf neg prec
        else
          let ebits := ieeeExpBits prec
          let signBit := if neg then 1 <<< (fracBits + ebits) else 0
          let fracMask := (1 <<< fracBits) - 1
          if finalTop < emin then
            let subShift := (u - minSub).toNat
            signBit ||| ((q <<< subShift) &&& fracMask)
          else
            let rawExp := (finalTop + emax).toNat
            let normShift := fracBits - (finalBits - 1)
            signBit ||| (rawExp <<< fracBits) ||| ((q <<< normShift) &&& fracMask)

def ieeeAdd (a b : IeeeUnpacked) (prec : Nat) (emax : Int) : Nat :=
  match a, b with
  | .nan, _ | _, .nan => ieeePackNan prec
  | .inf sa, .inf sb => if sa == sb then ieeePackInf sa prec else ieeePackNan prec
  | .inf s, _ | _, .inf s => ieeePackInf s prec
  | .zero sa, .zero sb => ieeePackZero (sa && sb) prec
  | .zero _, .finite neg sig exp | .finite neg sig exp, .zero _ => ieeePack neg sig exp prec emax
  | .finite sa ma ea, .finite sb mb eb =>
    let (s1, m1, e1, s2, m2, e2) :=
      if ea >= eb then (sa, ma, ea, sb, mb, eb) else (sb, mb, eb, sa, ma, ea)
    let diff := (e1 - e2).toNat
    let maxShift := prec + 4
    if diff <= maxShift then
      let aScaled := m1 <<< diff
      if s1 == s2 then ieeePack s1 (aScaled + m2) e2 prec emax
      else if aScaled == m2 then ieeePackZero false prec
      else if aScaled > m2 then ieeePack s1 (aScaled - m2) e2 prec emax
      else ieeePack s2 (m2 - aScaled) e2 prec emax
    else
      let baseExp := e1 - Int.ofNat maxShift
      let aScaled := m1 <<< maxShift
      if s1 == s2 then
        ieeePack s1 ((aScaled <<< 1) ||| 1) (baseExp - 1) prec emax
      else
        ieeePack s1 ((aScaled <<< 1) - 1) (baseExp - 1) prec emax

def ieeeMul (a b : IeeeUnpacked) (prec : Nat) (emax : Int) : Nat :=
  match a, b with
  | .nan, _ | _, .nan | .inf _, .zero _ | .zero _, .inf _ => ieeePackNan prec
  | .inf sa, .inf sb | .inf sa, .finite sb _ _ | .finite sa _ _, .inf sb =>
    ieeePackInf (xor sa sb) prec
  | .zero sa, .zero sb | .zero sa, .finite sb _ _ | .finite sa _ _, .zero sb =>
    ieeePackZero (xor sa sb) prec
  | .finite sa ma ea, .finite sb mb eb =>
    ieeePack (xor sa sb) (ma * mb) (ea + eb) prec emax

def ieeeDiv (a b : IeeeUnpacked) (prec : Nat) (emax : Int) : Nat :=
  match a, b with
  | .nan, _ | _, .nan | .inf _, .inf _ | .zero _, .zero _ => ieeePackNan prec
  | .inf sa, .zero sb | .inf sa, .finite sb _ _ | .finite sa _ _, .zero sb =>
    ieeePackInf (xor sa sb) prec
  | .zero sa, .inf sb | .zero sa, .finite sb _ _ | .finite sa _ _, .inf sb =>
    ieeePackZero (xor sa sb) prec
  | .finite sa ma ea, .finite sb mb eb =>
    let shiftA := prec - ieeeBitLen ma
    let shiftB := prec - ieeeBitLen mb
    let na := ma <<< shiftA
    let nb := mb <<< shiftB
    let naExp := ea - Int.ofNat shiftA
    let nbExp := eb - Int.ofNat shiftB
    let extra := prec + 2
    let num := na <<< extra
    let q := num / nb
    let rem := num % nb
    let qSticky := (q <<< 1) ||| (if rem != 0 then 1 else 0)
    let resExp := naExp - nbExp - Int.ofNat extra - 1
    ieeePack (xor sa sb) qSticky resExp prec emax

def ieeePow2ModLoop (e : Nat) (base : Nat) (acc : Nat) (modulus : Nat) : Nat :=
  if _h : e = 0 then acc
  else
    let acc' := if e % 2 == 1 then (acc * base) % modulus else acc
    ieeePow2ModLoop (e / 2) ((base * base) % modulus) acc' modulus
termination_by e
decreasing_by omega

def ieeePow2Mod (exp : Nat) (modulus : Nat) : Nat :=
  ieeePow2ModLoop exp (2 % modulus) (1 % modulus) modulus

def ieeeRem (a b : IeeeUnpacked) (prec : Nat) (emax : Int) : Nat :=
  match a, b with
  | .nan, _ | _, .nan | .inf _, _ | _, .zero _ => ieeePackNan prec
  | .zero sa, _ => ieeePackZero sa prec
  | .finite neg sig exp, .inf _ => ieeePack neg sig exp prec emax
  | .finite sa ma ea, .finite _ mb eb =>
    if ea >= eb then
      let diff := (ea - eb).toNat
      let mod2 := mb <<< 1
      let p2 := ieeePow2Mod diff mod2
      let rem2 := ((ma % mod2) * p2) % mod2
      let qOdd := rem2 >= mb
      let r := if qOdd then rem2 - mb else rem2
      let twiceR := r <<< 1
      if twiceR > mb || (twiceR == mb && qOdd) then
        ieeePack (!sa) (mb - r) eb prec emax
      else if r == 0 then
        ieeePackZero sa prec
      else
        ieeePack sa r eb prec emax
    else
      let gap := (eb - ea).toNat
      if gap > 64 then ieeePack sa ma ea prec emax
      else
        let scaledB := mb <<< gap
        let twiceA := ma <<< 1
        if twiceA > scaledB then ieeePack (!sa) (scaledB - ma) ea prec emax
        else ieeePack sa ma ea prec emax

def ieeeSqrt (a : IeeeUnpacked) (prec : Nat) (emax : Int) : Nat :=
  match a with
  | .zero neg => ieeePackZero neg prec
  | .inf false => ieeePackInf false prec
  | .nan | .inf true | .finite true _ _ => ieeePackNan prec
  | .finite false ma ea =>
    let norm := prec - ieeeBitLen ma
    let m0 := ma <<< norm
    let e0 := ea - Int.ofNat norm
    let (m, e) := if e0 % 2 != 0 then (m0 <<< 1, e0 - 1) else (m0, e0)
    let extra := prec / 2 + 4
    let scaled := m <<< (2 * extra)
    let root := Nat.sqrt scaled
    let sticky := root * root < scaled
    let rootSticky := (root <<< 1) ||| (if sticky then 1 else 0)
    let resExp := e / 2 - Int.ofNat extra - 1
    ieeePack false rootSticky resExp prec emax

namespace KayoF32

def canonicalNanBits : BitVec 32 := BitVec.ofNat 32 0x7FC00000
def nan : KayoF32 := ofRaw canonicalNanBits

def fromBits (u : UInt32) : KayoF32 := ofRaw u.toBitVec
def toBits (x : KayoF32) : UInt32 := UInt32.ofBitVec x.bits
def isNaN (x : KayoF32) : Bool := rawNaN32 x.bits

theorem fromBits_toBits (x : KayoF32) : fromBits x.toBits = x := ext x.canonical
theorem nan_iff (x : KayoF32) : x.isNaN = true ↔ rawNaN32 x.bits = true := Iff.rfl

def isInfinite (x : KayoF32) : Bool :=
  (x.bits &&& BitVec.ofNat 32 0x7FFFFFFF) == BitVec.ofNat 32 0x7F800000

def totalOrderKey (x : KayoF32) : UInt32 :=
  let n := x.bits.toNat
  if (n >>> 31) != 0 then UInt32.ofNat (0xFFFFFFFF ^^^ n)
  else UInt32.ofNat (n ^^^ 0x80000000)

def neg (x : KayoF32) : KayoF32 :=
  if x.isNaN then nan else ofRaw (x.bits ^^^ BitVec.ofNat 32 0x80000000)

def abs (x : KayoF32) : KayoF32 :=
  if x.isNaN then nan else ofRaw (x.bits &&& BitVec.ofNat 32 0x7FFFFFFF)

def ieeeEq (a b : KayoF32) : Bool :=
  if a.isNaN || b.isNaN then false
  else if ((a.bits ||| b.bits) &&& BitVec.ofNat 32 0x7FFFFFFF) == 0#32 then true
  else a.bits == b.bits

def ieeeLt (a b : KayoF32) : Bool :=
  if a.isNaN || b.isNaN then false
  else if ((a.bits ||| b.bits) &&& BitVec.ofNat 32 0x7FFFFFFF) == 0#32 then false
  else a.totalOrderKey < b.totalOrderKey

def ieeeLe (a b : KayoF32) : Bool := a.ieeeLt b || a.ieeeEq b

def ieeeLeFast (a b : KayoF32) : Bool :=
  if a.isNaN || b.isNaN then false
  else if ((a.bits ||| b.bits) &&& BitVec.ofNat 32 0x7FFFFFFF) == 0#32 then true
  else a.totalOrderKey < b.totalOrderKey || a.bits == b.bits

@[csimp] theorem ieeeLe_eq_fast : ieeeLe = ieeeLeFast := by
  funext a b
  unfold ieeeLe ieeeLt ieeeEq ieeeLeFast
  split
  · rfl
  · split <;> rfl

def ieeeGt (a b : KayoF32) : Bool := b.ieeeLt a
def ieeeGe (a b : KayoF32) : Bool := b.ieeeLe a

def add (a b : KayoF32) : KayoF32 :=
  KayoF32.ofRaw (BitVec.ofNat 32 (ieeeAdd (ieeeUnpack a.bits.toNat 24 127) (ieeeUnpack b.bits.toNat 24 127) 24 127))

def sub (a b : KayoF32) : KayoF32 := a.add b.neg

def mul (a b : KayoF32) : KayoF32 :=
  KayoF32.ofRaw (BitVec.ofNat 32 (ieeeMul (ieeeUnpack a.bits.toNat 24 127) (ieeeUnpack b.bits.toNat 24 127) 24 127))

def div (a b : KayoF32) : KayoF32 :=
  KayoF32.ofRaw (BitVec.ofNat 32 (ieeeDiv (ieeeUnpack a.bits.toNat 24 127) (ieeeUnpack b.bits.toNat 24 127) 24 127))

def rem (a b : KayoF32) : KayoF32 :=
  KayoF32.ofRaw (BitVec.ofNat 32 (ieeeRem (ieeeUnpack a.bits.toNat 24 127) (ieeeUnpack b.bits.toNat 24 127) 24 127))

def sqrt (a : KayoF32) : KayoF32 :=
  KayoF32.ofRaw (BitVec.ofNat 32 (ieeeSqrt (ieeeUnpack a.bits.toNat 24 127) 24 127))

def toF64 (a : KayoF32) : KayoF64 :=
  match ieeeUnpack a.bits.toNat 24 127 with
  | .nan => KayoF64.ofRaw (BitVec.ofNat 64 0x7FF8000000000000)
  | .inf neg => KayoF64.ofRaw (BitVec.ofNat 64 (ieeePackInf neg 53))
  | .zero neg => KayoF64.ofRaw (BitVec.ofNat 64 (ieeePackZero neg 53))
  | .finite neg sig exp => KayoF64.ofRaw (BitVec.ofNat 64 (ieeePack neg sig exp 53 1023))

end KayoF32

namespace KayoF64

def canonicalNanBits : BitVec 64 := BitVec.ofNat 64 0x7FF8000000000000
def nan : KayoF64 := ofRaw canonicalNanBits

def fromBits (u : UInt64) : KayoF64 := ofRaw u.toBitVec
def toBits (x : KayoF64) : UInt64 := UInt64.ofBitVec x.bits
def isNaN (x : KayoF64) : Bool := rawNaN64 x.bits

theorem fromBits_toBits (x : KayoF64) : fromBits x.toBits = x := ext x.canonical
theorem nan_iff (x : KayoF64) : x.isNaN = true ↔ rawNaN64 x.bits = true := Iff.rfl

def isInfinite (x : KayoF64) : Bool :=
  (x.bits &&& BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF) == BitVec.ofNat 64 0x7FF0000000000000

def totalOrderKey (x : KayoF64) : UInt64 :=
  let n := x.bits.toNat
  if (n >>> 63) != 0 then UInt64.ofNat (0xFFFFFFFFFFFFFFFF ^^^ n)
  else UInt64.ofNat (n ^^^ 0x8000000000000000)

def neg (x : KayoF64) : KayoF64 :=
  if x.isNaN then nan else ofRaw (x.bits ^^^ BitVec.ofNat 64 0x8000000000000000)

def abs (x : KayoF64) : KayoF64 :=
  if x.isNaN then nan else ofRaw (x.bits &&& BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF)

def ieeeEq (a b : KayoF64) : Bool :=
  if a.isNaN || b.isNaN then false
  else if ((a.bits ||| b.bits) &&& BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF) == 0#64 then true
  else a.bits == b.bits

def ieeeLt (a b : KayoF64) : Bool :=
  if a.isNaN || b.isNaN then false
  else if ((a.bits ||| b.bits) &&& BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF) == 0#64 then false
  else a.totalOrderKey < b.totalOrderKey

def ieeeLe (a b : KayoF64) : Bool := a.ieeeLt b || a.ieeeEq b

def ieeeLeFast (a b : KayoF64) : Bool :=
  if a.isNaN || b.isNaN then false
  else if ((a.bits ||| b.bits) &&& BitVec.ofNat 64 0x7FFFFFFFFFFFFFFF) == 0#64 then true
  else a.totalOrderKey < b.totalOrderKey || a.bits == b.bits

@[csimp] theorem ieeeLe_eq_fast : ieeeLe = ieeeLeFast := by
  funext a b
  unfold ieeeLe ieeeLt ieeeEq ieeeLeFast
  split
  · rfl
  · split <;> rfl

def ieeeGt (a b : KayoF64) : Bool := b.ieeeLt a
def ieeeGe (a b : KayoF64) : Bool := b.ieeeLe a

def add (a b : KayoF64) : KayoF64 :=
  KayoF64.ofRaw (BitVec.ofNat 64 (ieeeAdd (ieeeUnpack a.bits.toNat 53 1023) (ieeeUnpack b.bits.toNat 53 1023) 53 1023))

def sub (a b : KayoF64) : KayoF64 := a.add b.neg

def mul (a b : KayoF64) : KayoF64 :=
  KayoF64.ofRaw (BitVec.ofNat 64 (ieeeMul (ieeeUnpack a.bits.toNat 53 1023) (ieeeUnpack b.bits.toNat 53 1023) 53 1023))

def div (a b : KayoF64) : KayoF64 :=
  KayoF64.ofRaw (BitVec.ofNat 64 (ieeeDiv (ieeeUnpack a.bits.toNat 53 1023) (ieeeUnpack b.bits.toNat 53 1023) 53 1023))

def rem (a b : KayoF64) : KayoF64 :=
  KayoF64.ofRaw (BitVec.ofNat 64 (ieeeRem (ieeeUnpack a.bits.toNat 53 1023) (ieeeUnpack b.bits.toNat 53 1023) 53 1023))

def sqrt (a : KayoF64) : KayoF64 :=
  KayoF64.ofRaw (BitVec.ofNat 64 (ieeeSqrt (ieeeUnpack a.bits.toNat 53 1023) 53 1023))

def toF32 (a : KayoF64) : KayoF32 :=
  match ieeeUnpack a.bits.toNat 53 1023 with
  | .nan => KayoF32.nan
  | .inf neg => KayoF32.ofRaw (BitVec.ofNat 32 (ieeePackInf neg 24))
  | .zero neg => KayoF32.ofRaw (BitVec.ofNat 32 (ieeePackZero neg 24))
  | .finite neg sig exp => KayoF32.ofRaw (BitVec.ofNat 32 (ieeePack neg sig exp 24 127))

end KayoF64

instance : KayoCanon KayoF32 where
  kCanon x := s!"f32(0x{ieeeToFixedHex x.bits.toNat 8})"

instance : KayoCanon KayoF64 where
  kCanon x := s!"f64(0x{ieeeToFixedHex x.bits.toNat 16})"

instance : KayoCmp KayoF32 where
  kCmp a b := compare a.totalOrderKey b.totalOrderKey

instance : KayoCmp KayoF64 where
  kCmp a b := compare a.totalOrderKey b.totalOrderKey

instance : KayoKeyOrd KayoF32 where
  kLt a b := a.totalOrderKey < b.totalOrderKey

instance : KayoKeyOrd KayoF64 where
  kLt a b := a.totalOrderKey < b.totalOrderKey

instance : KayoMeasure KayoF32 where
  kMeasure x := Int.ofNat x.totalOrderKey.toNat

instance : KayoMeasure KayoF64 where
  kMeasure x := Int.ofNat x.totalOrderKey.toNat

instance : LT KayoF32 where
  lt a b := a.totalOrderKey < b.totalOrderKey

instance : LE KayoF32 where
  le a b := a.totalOrderKey ≤ b.totalOrderKey

instance : DecidableRel (α := KayoF32) (· < ·) := fun a b =>
  inferInstanceAs (Decidable (a.totalOrderKey < b.totalOrderKey))

instance : DecidableRel (α := KayoF32) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (a.totalOrderKey ≤ b.totalOrderKey))

instance : LT KayoF64 where
  lt a b := a.totalOrderKey < b.totalOrderKey

instance : LE KayoF64 where
  le a b := a.totalOrderKey ≤ b.totalOrderKey

instance : DecidableRel (α := KayoF64) (· < ·) := fun a b =>
  inferInstanceAs (Decidable (a.totalOrderKey < b.totalOrderKey))

instance : DecidableRel (α := KayoF64) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (a.totalOrderKey ≤ b.totalOrderKey))

end KayoSpec
