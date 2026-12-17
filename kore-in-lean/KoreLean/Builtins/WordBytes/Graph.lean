import KoreLean.Builtins.Octets
import KoreLean.Builtins.MInt

namespace KoreLean.Builtin.WordBytes

open Collections (Named)
open MInt (Width words)

def signedness : Point :=
  ⟨"bytes-mint-argument-signedness","kk:t538-bytes-mint-signedness"⟩

/-- The two readings coincide at a clear sign bit. A value outside
    that range requires an explicit choice for the entire operation. -/
def Reading (c : Choice) {w : Nat} (x : BitVec w) (n : Int) : Prop :=
  (n = x.toInt ∧ n = Int.ofNat x.toNat) ∨
  (c signedness.key = "signed" ∧ n = x.toInt) ∨
  (c signedness.key = "unsigned" ∧ n = Int.ofNat x.toNat)

def number (rs : Readings) {w : Nat} (x : BitVec w) :
    Option { n : Int // ∀ c, ExtendsReadings c rs → Reading c x n } :=
  if same : x.toInt = Int.ofNat x.toNat then
    some ⟨x.toInt,fun _ _ => .inl ⟨rfl,same⟩⟩
  else if signed : (signedness.key,"signed") ∈ rs then
    some ⟨x.toInt,fun _ ext => .inr (.inl ⟨ext _ _ signed,rfl⟩)⟩
  else if unsigned : (signedness.key,"unsigned") ∈ rs then
    some ⟨Int.ofNat x.toNat,fun _ ext => .inr (.inr ⟨ext _ _ unsigned,rfl⟩)⟩
  else none

inductive Edit where
  | update | substr | pad (side : Octets.Side)

def Edit.key : Edit → String
  | .update => "BYTES.updateMInt"
  | .substr => "BYTES.substrMInt"
  | .pad .left => "BYTES.padLeftMInt"
  | .pad .right => "BYTES.padRightMInt"

def Edit.graph (op : Edit) (c : Choice) (b : ByteArray) (i j : Int)
    (result : Option ByteArray) : Prop :=
  match op with
  | .update => ∀ a, result = some a ↔ Bytes.updateGraph b i j a
  | .substr => ∀ a, result = some a ↔ Bytes.substrGraph b i j a
  | .pad side => Octets.Padded side c b i j result

def Edit.calculate (rs : Readings) (b : ByteArray) (i j : Int) :
    (op : Edit) → Option { result : Option ByteArray //
      ∀ c, ExtendsReadings c rs → op.graph c b i j result }
  | .update => some ⟨Bytes.update b i j,fun _ _ => Bytes.update_iff b i j⟩
  | .substr => some ⟨Bytes.substr b i j,fun _ _ => Bytes.substr_iff b i j⟩
  | .pad side => Octets.padAnswer Octets.byteLimit side rs (b,i,j,())

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  basic : MInt.Laws sig c M
  bytes : Interprets Bytes.domain sig M
  convert : ∀ s w, Width sig c s w → w = 256 →
    ∀ h t, Named sig h [s] t "MINT.MInt2bytes" → domainName? sig t = some Bytes.domain.hook →
    ∀ (r : Representation (words w c) M s) (rb : Representation Bytes.domain M t)
      (x : BitVec w) bs, Octets.Writes .big 32 (Int.ofNat x.toNat) bs →
    ∀ z, M.rel h [r.encode x] z ↔ rb.encode bs = z
  length : ∀ s w, Width sig c s w →
    ∀ h t, Named sig h [t] s "BYTES.lengthMInt" → domainName? sig t = some Bytes.domain.hook →
    ∀ (r : Representation (words w c) M s) (rb : Representation Bytes.domain M t)
      (b : ByteArray) (x : BitVec w), Reading c x (Int.ofNat (Bytes.contents b).length) →
    ∀ z, M.rel h [rb.encode b] z ↔ r.encode x = z
  get : ∀ s w, Width sig c s w →
    ∀ h t, Named sig h [t,s] s "BYTES.getMInt" → domainName? sig t = some Bytes.domain.hook →
    ∀ (r : Representation (words w c) M s) (rb : Representation Bytes.domain M t)
      b (x : BitVec w) i, Reading c x i →
    ∀ (v : BitVec w), Bytes.getGraph b i (Int.ofNat v.toNat) →
    ∀ z, M.rel h [rb.encode b,r.encode x] z ↔ r.encode v = z
  missing : ∀ s w, Width sig c s w →
    ∀ h t, Named sig h [t,s] s "BYTES.getMInt" → domainName? sig t = some Bytes.domain.hook →
    ∀ (r : Representation (words w c) M s) (rb : Representation Bytes.domain M t)
      b (x : BitVec w) i, Reading c x i →
    (∀ v, ¬ Bytes.getGraph b i v) → ∀ z, ¬ M.rel h [rb.encode b,r.encode x] z
  edit : ∀ (op : Edit) s w, Width sig c s w →
    ∀ h t, Named sig h [t,s,s] t op.key → domainName? sig t = some Bytes.domain.hook →
    ∀ (r : Representation (words w c) M s) (rb : Representation Bytes.domain M t)
      b (x y : BitVec w) i j, Reading c x i → Reading c y j →
    ∀ out, op.graph c b i j out → ∀ z, M.rel h [rb.encode b,r.encode x,r.encode y] z ↔
      ∃ bs, out = some bs ∧ rb.encode bs = z
  replace : ∀ s w, Width sig c s w →
    ∀ h t, Named sig h [t,s,t] t "BYTES.replaceAtMInt" → domainName? sig t = some Bytes.domain.hook →
    ∀ (r : Representation (words w c) M s) (rb : Representation Bytes.domain M t)
      b d (x : BitVec w) i, Reading c x i →
    ∀ out, Octets.Replace c b d i out → ∀ z, M.rel h [rb.encode b,r.encode x,rb.encode d] z ↔
      ∃ bs, out = some bs ∧ rb.encode bs = z

end KoreLean.Builtin.WordBytes
