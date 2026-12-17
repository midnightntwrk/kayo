import KoreLean.Builtins.Octets.Characters

namespace KoreLean.Builtin.Octets

open Bytes (contents)

inductive Side where
  | left | right

def Side.key : Side → String
  | .left => "BYTES.padLeft"
  | .right => "BYTES.padRight"

def Side.add (side : Side) (xs ys : List UInt8) : List UInt8 :=
  match side with
  | .left => ys ++ xs
  | .right => xs ++ ys

def padLength : Point := ⟨"bytes-pad-added-length","kk:t181-pad-at-least"⟩

/-- Only the minimum-length reading gives a unique count. The
    invalid cases are settled independently of that reading. -/
def Padded (side : Side) (c : Choice) (b : ByteArray) (n v : Int) : Option ByteArray → Prop
  | none => ¬ (0 ≤ n ∧ 0 ≤ v ∧ v < 256)
  | some out =>
    (0 ≤ n ∧ 0 ≤ v ∧ v < 256) ∧ c padLength.key = "fewest" ∧
    ∃ (m : Nat) (u : UInt8), Int.ofNat u.toNat = v ∧
      (∀ k, m ≤ k ↔ n.toNat ≤ (contents b).length + k) ∧
      contents out = side.add (contents b) (List.replicate m u)

def pad (side : Side) : Text.Rule Bytes.ranged Bytes.domain :=
  ⟨side.key,fun c a => Padded side c a.1 a.2.1 a.2.2.1⟩

theorem pad_spec (side : Side) (c : Choice) (b : ByteArray) (n v : Int)
    (good : 0 ≤ n ∧ 0 ≤ v ∧ v < 256) (policy : c padLength.key = "fewest") :
    Padded side c b n v (some (side.add (contents b)
      (List.replicate (n.toNat - b.size) (UInt8.ofNat v.toNat))).toByteArray) := by
  refine ⟨good,policy,n.toNat - b.size,UInt8.ofNat v.toNat,?_,?_,?_⟩
  · have fit : v.toNat < 256 := (Int.toNat_lt (n := 256) good.2.1).mpr good.2.2
    rw [UInt8.toNat_ofNat_of_lt' fit]
    exact Int.toNat_of_nonneg good.2.1
  · have eq : (contents b).length = b.size := rfl
    intro k
    rw [eq,Nat.sub_le_iff_le_add,Nat.add_comm k b.size]
  · exact List.toList_data_toByteArray

def padAnswer (limit : Nat) (side : Side) (rs : Readings) (a : Bytes.ranged.Args) :
    (pad side).Answer rs a :=
  let b : ByteArray := a.1
  let n : Int := a.2.1
  let v : Int := a.2.2.1
  if good : 0 ≤ n ∧ 0 ≤ v ∧ v < 256 then
    if policy : (padLength.key,"fewest") ∈ rs then
      if n.toNat - b.size ≤ limit then
        some ⟨some (side.add (contents b)
          (List.replicate (n.toNat - b.size) (UInt8.ofNat v.toNat))).toByteArray,
          fun c ext => pad_spec side c b n v good (ext _ _ policy)⟩
      else none
    else none
  else some ⟨none,fun _ _ => good⟩

def atEnd : Point := ⟨"replaceat-end-bound","kk:t178-replaceat-end-bound"⟩
def belowZero : Point := ⟨"bytes-negative-start","kk:t447-replaceat-memset-negative-start"⟩
def outside : Point := ⟨"replaceat-empty-off-range","kk:t448-replaceat-empty-off-range"⟩

abbrev replacement : Literal.Profile :=
  .cons Bytes.domain (.cons integers (.cons Bytes.domain .nil))

def overwrite (dest src : ByteArray) (i : Nat) : List UInt8 :=
  (contents dest).take i ++ contents src ++ (contents dest).drop (i + src.size)

/-- A nonempty run cannot fit past the end. At an empty run outside
    [0,length] the "description" reading preserves the original. -/
inductive Replace (c : Choice) (d s : ByteArray) (i : Int) : Option ByteArray → Prop where
  | written (start : 0 ≤ i)
      (fits : i.toNat + s.size < d.size ∨
        i.toNat + s.size = d.size ∧ c atEnd.key = "description")
      (b : ByteArray) (eq : contents b = overwrite d s i.toNat) : Replace c d s i (some b)
  | bound (start : 0 ≤ i) (edge : i.toNat + s.size = d.size)
      (sel : c atEnd.key = "letter") : Replace c d s i none
  | overflow (start : 0 ≤ i) (full : s.size ≠ 0)
      (past : d.size < i.toNat + s.size) : Replace c d s i none
  | negative (neg : i < 0) (full : s.size ≠ 0)
      (outsideOrDenied : i + Int.ofNat s.size < 0 ∨ Int.ofNat d.size ≤ i + Int.ofNat s.size ∨
        c belowZero.key = "no-value") : Replace c d s i none
  | unchanged (empty : s.size = 0) (off : i < 0 ∨ d.size < i.toNat)
      (sel : c outside.key = "description") : Replace c d s i (some d)
  | missing (empty : s.size = 0) (off : i < 0 ∨ d.size < i.toNat)
      (sel : c outside.key = "letter") : Replace c d s i none

def replace : Text.Rule replacement Bytes.domain :=
  ⟨"BYTES.replaceAt",fun c a => Replace c a.1 a.2.2.1 a.2.1⟩

def replaceAnswer (rs : Readings) (a : replacement.Args) : replace.Answer rs a :=
  let d : ByteArray := a.1
  let s : ByteArray := a.2.2.1
  let i : Int := a.2.1
  if nil : s.size = 0 ∧ (i < 0 ∨ d.size < i.toNat) then
    if keep : (outside.key,"description") ∈ rs then
      some ⟨some d, fun _ ext => Replace.unchanged nil.1 nil.2 (ext _ _ keep)⟩
    else if reject : (outside.key,"letter") ∈ rs then
      some ⟨none, fun _ ext => Replace.missing nil.1 nil.2 (ext _ _ reject)⟩
    else none
  else if start : 0 ≤ i then
    if room : i.toNat + s.size < d.size then
      some ⟨some (overwrite d s i.toNat).toByteArray, fun _ _ =>
        Replace.written start (.inl room) _ List.toList_data_toByteArray⟩
    else if edge : i.toNat + s.size = d.size then
      if keep : (atEnd.key,"description") ∈ rs then
        some ⟨some (overwrite d s i.toNat).toByteArray, fun _ ext =>
          Replace.written start (.inr ⟨edge,ext _ _ keep⟩) _ List.toList_data_toByteArray⟩
      else if reject : (atEnd.key,"letter") ∈ rs then
        some ⟨none, fun _ ext => Replace.bound start edge (ext _ _ reject)⟩
      else none
    else if past : s.size ≠ 0 ∧ d.size < i.toNat + s.size then
      some ⟨none, fun _ _ => Replace.overflow start past.1 past.2⟩
    else none
  else if neg : i < 0 ∧ s.size ≠ 0 then
    if out : i + Int.ofNat s.size < 0 ∨ Int.ofNat d.size ≤ i + Int.ofNat s.size then
      some ⟨none, fun _ _ => Replace.negative neg.1 neg.2
        (out.elim Or.inl (fun after => .inr (.inl after)))⟩
    else if deny : (belowZero.key,"no-value") ∈ rs then
      some ⟨none, fun _ ext => Replace.negative neg.1 neg.2 (.inr (.inr (ext _ _ deny)))⟩
    else none
  else none

def runBounds : Point := ⟨"memset-bounds","kk:t179-memset-bounds"⟩
def valueRange : Point := ⟨"memset-value-range","kk:t450-memset-value-range"⟩
def emptyValue : Point := ⟨"memset-empty-value-range","kk:t478-memset-empty-in-range"⟩
def emptyOff : Point := ⟨"memset-empty-off-range","kk:t459-memset-empty-off-range"⟩
def negativeCount : Point := ⟨"memset-negative-count","kk:t460-memset-negative-count"⟩

abbrev filling : Literal.Profile :=
  .cons Bytes.domain (.cons integers (.cons integers (.cons integers .nil)))

/-- The range in which the library states the written byte (t450). -/
def Signed (v : Int) : Prop := -128 ≤ v ∧ v ≤ 127

/-- A run inside the destination, its end at the length included (t449), is
    written with the byte congruent to the value. The empty run writes nothing.
    Each absence is a decided reading, and off the destination at a value
    out of range no entry rules. -/
inductive Memset (c : Choice) (d : ByteArray) (i n v : Int) : Option ByteArray → Prop where
  | run (count : 0 < n) (start : 0 ≤ i) (fits : i + n ≤ Int.ofNat d.size)
      (value : Signed v ∨ c valueRange.key = "description")
      (u : UInt8) (byte : Int.ofNat u.toNat = v % 256) (b : ByteArray)
      (eq : contents b = (contents d).take i.toNat ++ List.replicate n.toNat u ++
        (contents d).drop (i.toNat + n.toNat)) : Memset c d i n v (some b)
  | value (count : 0 < n) (start : 0 ≤ i) (fits : i + n ≤ Int.ofNat d.size)
      (off : ¬ Signed v) (sel : c valueRange.key = "letter") : Memset c d i n v none
  | negative (count : 0 < n) (neg : i < 0) (inside : 0 ≤ i + n ∧ i + n < Int.ofNat d.size)
      (sel : c belowZero.key = "no-value") : Memset c d i n v none
  | bounds (count : 0 < n)
      (out : Int.ofNat d.size < i + n ∨ (i < 0 ∧ (i + n < 0 ∨ Int.ofNat d.size ≤ i + n)))
      (sel : c runBounds.key = "no-value") : Memset c d i n v none
  | same (count : n = 0) (inside : 0 ≤ i ∧ i < Int.ofNat d.size) (value : Signed v) :
      Memset c d i n v (some d)
  | emptyValue (count : n = 0) (inside : 0 ≤ i ∧ i < Int.ofNat d.size) (off : ¬ Signed v)
      (sel : c emptyValue.key = "letter") : Memset c d i n v none
  | emptyOff (count : n = 0) (outside : i < 0 ∨ Int.ofNat d.size ≤ i) (value : Signed v)
      (sel : c emptyOff.key = "description") : Memset c d i n v (some d)
  | count (neg : n < 0) (sel : c negativeCount.key = "no-value") : Memset c d i n v none

def memset : Text.Rule filling Bytes.domain :=
  ⟨"BYTES.memset",fun c a => Memset c a.1 a.2.1 a.2.2.1 a.2.2.2.1⟩

instance (v : Int) : Decidable (Signed v) := inferInstanceAs (Decidable (_ ∧ _))

def memsetAt (rs : Readings) (d : ByteArray) (i n v : Int) :
    Option { result : Option ByteArray // ∀ c, ExtendsReadings c rs → Memset c d i n v result } :=
  if neg : n < 0 then
    if sel : (negativeCount.key,"no-value") ∈ rs then
      some ⟨none, fun _ ext => .count neg (ext _ _ sel)⟩
    else none
  else if zero : n = 0 then
    if value : Signed v then
      if inside : 0 ≤ i ∧ i < Int.ofNat d.size then
        some ⟨some d, fun _ _ => .same zero inside value⟩
      else if sel : (emptyOff.key,"description") ∈ rs then
        some ⟨some d, fun _ ext => .emptyOff zero (by omega) value (ext _ _ sel)⟩
      else none
    else if sel : (0 ≤ i ∧ i < Int.ofNat d.size) ∧ (emptyValue.key,"letter") ∈ rs then
      some ⟨none, fun _ ext => .emptyValue zero sel.1 value (ext _ _ sel.2)⟩
    else none
  else if run : 0 ≤ i ∧ i + n ≤ Int.ofNat d.size then
    if value : Signed v ∨ (valueRange.key,"description") ∈ rs then
      some ⟨some ((contents d).take i.toNat ++
          List.replicate n.toNat (UInt8.ofNat (v % 256).toNat) ++
          (contents d).drop (i.toNat + n.toNat)).toByteArray, fun _ ext =>
        .run (by omega) run.1 run.2 (value.imp_right (ext _ _)) _ (by
          have fit : (v % 256).toNat < 256 := by omega
          rw [UInt8.toNat_ofNat_of_lt' fit]
          exact Int.toNat_of_nonneg (Int.emod_nonneg v (by decide))) _
          List.toList_data_toByteArray⟩
    else if sel : (valueRange.key,"letter") ∈ rs then
      some ⟨none, fun _ ext =>
        .value (by omega) run.1 run.2 (fun ok => value (.inl ok)) (ext _ _ sel)⟩
    else none
  else if inside : i < 0 ∧ 0 ≤ i + n ∧ i + n < Int.ofNat d.size then
    if sel : (belowZero.key,"no-value") ∈ rs then
      some ⟨none, fun _ ext => .negative (by omega) inside.1 inside.2 (ext _ _ sel)⟩
    else none
  else if sel : (runBounds.key,"no-value") ∈ rs then
    some ⟨none, fun _ ext => .bounds (by omega) (by omega) (ext _ _ sel)⟩
  else none

def memsetAnswer (rs : Readings) (a : filling.Args) : memset.Answer rs a :=
  memsetAt rs a.1 a.2.1 a.2.2.1 a.2.2.2.1

end KoreLean.Builtin.Octets
