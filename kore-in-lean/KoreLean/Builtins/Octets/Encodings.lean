import KoreLean.Builtins.Octets.Characters
import KoreLean.Builtins.Octets.Words

/-! The five named encodings of t539 and t540. Each is given by its
    serialization of a string of scalar values, and decoding is its converse. -/

namespace KoreLean.Builtin.Octets

open Bytes (contents)

inductive Scheme where
  | utf8
  | utf16 (order : Order)
  | utf32 (order : Order)

def Scheme.named (name : String) : Option Scheme :=
  if name = "UTF-8" then some .utf8
  else if name = "UTF-16LE" then some (.utf16 .little)
  else if name = "UTF-16BE" then some (.utf16 .big)
  else if name = "UTF-32LE" then some (.utf32 .little)
  else if name = "UTF-32BE" then some (.utf32 .big)
  else none

def Scheme.unit : Scheme → Nat
  | .utf8 => 1
  | .utf16 _ => 2
  | .utf32 _ => 4

/-- One code unit below U+10000, and a surrogate pair from there on. -/
def units (v : Nat) : List Int :=
  if v < 65536 then [Int.ofNat v]
  else [Int.ofNat (55296 + (v - 65536) / 1024), Int.ofNat (56320 + (v - 65536) % 1024)]

def Scheme.encode : Scheme → List Char → List UInt8
  | .utf8, cs => contents (String.ofList cs).toByteArray
  | .utf16 o, cs => cs.flatMap fun c => (units c.toNat).flatMap fun u => o.arrange (low 2 u)
  | .utf32 o, cs => cs.flatMap fun c => o.arrange (low 4 (Int.ofNat c.toNat))

theorem Order.arrange_length (o : Order) (xs : List UInt8) :
    (o.arrange xs).length = xs.length := by
  cases o <;> simp [Order.arrange]

theorem units_length (o : Order) (v : Nat) :
    ((units v).flatMap fun u => o.arrange (low 2 u)).length % 2 = 0 := by
  unfold units
  split <;> simp [Order.arrange_length, low_length]

theorem Scheme.whole (scheme : Scheme) (cs : List Char) :
    (scheme.encode cs).length % scheme.unit = 0 := by
  cases scheme with
  | utf8 => exact Nat.mod_one _
  | utf16 o =>
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have head := units_length o c.toNat
      have tail : (Scheme.encode (.utf16 o) cs).length % 2 = 0 := ih
      have parts : Scheme.encode (.utf16 o) (c :: cs) =
          ((units c.toNat).flatMap fun u => o.arrange (low 2 u)) ++
            Scheme.encode (.utf16 o) cs := List.flatMap_cons
      change (Scheme.encode (.utf16 o) (c :: cs)).length % 2 = 0
      rw [parts, List.length_append]
      omega
  | utf32 o =>
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have tail : (Scheme.encode (.utf32 o) cs).length % 4 = 0 := ih
      have parts : Scheme.encode (.utf32 o) (c :: cs) =
          o.arrange (low 4 (Int.ofNat c.toNat)) ++ Scheme.encode (.utf32 o) cs :=
        List.flatMap_cons
      change (Scheme.encode (.utf32 o) (c :: cs)).length % 4 = 0
      rw [parts, List.length_append, Order.arrange_length, low_length]
      omega

def illFormed : Point := ⟨"decodebytes-ill-formed-input","kk:t541-decodebytes-ill-formed"⟩

/-- Bytes that serialize no string have no value: by the text off whole
    code units (t542), by the decided reading at whole ones (t541).
    An unlisted name has no value at any argument (t540). -/
def Decoded (c : Choice) (name : String) (b : ByteArray) : Option String → Prop
  | some s => ∃ scheme, Scheme.named name = some scheme ∧ scheme.encode s.toList = contents b
  | none => ∀ scheme, Scheme.named name = some scheme →
    (∀ s : String, scheme.encode s.toList ≠ contents b) ∧
    (b.size % scheme.unit = 0 → c illFormed.key = "no-value")

def Encoded (name s : String) : Option ByteArray → Prop
  | some b => ∃ scheme, Scheme.named name = some scheme ∧ contents b = scheme.encode s.toList
  | none => Scheme.named name = none

abbrev decoding : Literal.Profile := .cons strings Bytes.unary

def decode : Text.Rule decoding strings :=
  ⟨"BYTES.decodeBytes",fun c a => Decoded c a.1 a.2.1⟩

def encode : Text.Rule Text.pair Bytes.domain :=
  ⟨"BYTES.encodeBytes",fun _ a => Encoded a.1 a.2.1⟩

theorem contents_inj {a b : ByteArray} (eq : contents a = contents b) : a = b := by
  cases a
  cases b
  exact congrArg ByteArray.mk (Array.toList_inj.mp eq)

def chunks (n : Nat) : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | fuel + 1, bs => if bs.isEmpty then [] else bs.take n :: chunks n fuel (bs.drop n)

def joinUnits : Nat → List Nat → Option (List Char)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, u :: rest =>
    if 55296 ≤ u ∧ u < 56320 then
      match rest with
      | l :: more =>
        (Char.ofNat (65536 + (u - 55296) * 1024 + (l - 56320)) :: ·) <$> joinUnits fuel more
      | [] => none
    else (Char.ofNat u :: ·) <$> joinUnits fuel rest

/-- A candidate string. Only its encoding, checked against the bytes,
    makes it an answer. -/
def Scheme.candidate (scheme : Scheme) (bs : List UInt8) : Option (List Char) :=
  match scheme with
  | .utf8 => none
  | .utf16 o =>
    joinUnits bs.length ((chunks 2 bs.length bs).map fun g => (unsigned (o.arrange g)).toNat)
  | .utf32 o => some ((chunks 4 bs.length bs).map fun g => Char.ofNat (unsigned (o.arrange g)).toNat)


theorem chunks_flatMap {α : Type} (n : Nat) (g : α → List UInt8) (glen : ∀ a, (g a).length = n)
    (pos : 0 < n) : ∀ (l : List α) (fuel : Nat), l.length ≤ fuel →
      chunks n fuel (l.flatMap g) = l.map g
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | a :: l, fuel + 1, h => by
    have full : ¬ (g a ++ l.flatMap g).isEmpty = true := by
      have := glen a
      cases hg : g a with
      | nil => rw [hg] at this; simp at this; omega
      | cons _ _ => simp
    rw [List.flatMap_cons, chunks, ite_eq_right full, List.take_left' (glen a),
      List.drop_left' (glen a), chunks_flatMap n g glen pos l fuel (by simp at h; omega),
      List.map_cons]

theorem unit_value (o : Order) {u : Int} (lo : 0 ≤ u) (hi : u < 65536) :
    (unsigned (o.arrange (o.arrange (low 2 u)))).toNat = u.toNat := by
  rw [Order.involutive, unsigned_low, Int.emod_eq_of_lt lo (by simpa using hi)]

theorem units_range {v : Nat} (valid : v < 1114112) :
    ∀ u ∈ units v, 0 ≤ u ∧ u < 65536 := by
  intro u mem
  unfold units at mem
  split at mem
  · simp at mem; omega
  · simp at mem; omega

theorem toNat_ofNat (n : Nat) : (Int.ofNat n).toNat = n := rfl

theorem join_units (cs : List Char) : ∀ fuel, (cs.flatMap fun c => units c.toNat).length ≤ fuel →
    joinUnits fuel ((cs.flatMap fun c => units c.toNat).map Int.toNat) = some cs := by
  induction cs with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons c cs ih =>
    intro fuel bound
    have valid : c.toNat < 55296 ∨ (57343 < c.toNat ∧ c.toNat < 1114112) := c.valid
    rw [List.flatMap_cons] at bound ⊢
    by_cases small : c.toNat < 65536
    · have hu : units c.toNat = [Int.ofNat c.toNat] := by simp [units, small]
      rw [hu] at bound ⊢
      cases fuel with
      | zero => simp at bound
      | succ fuel =>
        simp only [List.singleton_append, List.map_cons, List.length_cons] at bound ⊢
        unfold joinUnits
        have off : ¬ (55296 ≤ (Int.ofNat c.toNat).toNat ∧ (Int.ofNat c.toNat).toNat < 56320) := by
          simp only [toNat_ofNat]; omega
        rw [ite_eq_right off, ih fuel (by omega)]
        simp
    · have hu : units c.toNat = [Int.ofNat (55296 + (c.toNat - 65536) / 1024),
          Int.ofNat (56320 + (c.toNat - 65536) % 1024)] := by simp [units, small]
      rw [hu] at bound ⊢
      cases fuel with
      | zero => simp at bound
      | succ fuel =>
        simp only [List.cons_append, List.nil_append, List.map_cons, List.length_cons] at bound ⊢
        unfold joinUnits
        have on : 55296 ≤ (Int.ofNat (55296 + (c.toNat - 65536) / 1024)).toNat ∧
            (Int.ofNat (55296 + (c.toNat - 65536) / 1024)).toNat < 56320 := by
          simp only [toNat_ofNat]; omega
        rw [ite_eq_left on]
        simp only [toNat_ofNat]
        rw [ih fuel (by omega)]
        have key : 65536 + (55296 + (c.toNat - 65536) / 1024 - 55296) * 1024 +
            (56320 + (c.toNat - 65536) % 1024 - 56320) = c.toNat := by omega
        rw [key, Char.ofNat_toNat]
        rfl


theorem length_le_flatMap {α : Type} (g : α → List UInt8) (n : Nat) (glen : ∀ a, (g a).length = n)
    (pos : 0 < n) : ∀ l : List α, l.length ≤ (l.flatMap g).length
  | [] => Nat.le_refl _
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, glen, List.length_cons]
    have := length_le_flatMap g n glen pos l
    omega

theorem Scheme.candidate_complete (scheme : Scheme) (wide : scheme.unit ≠ 1) (cs : List Char) :
    scheme.candidate (scheme.encode cs) = some cs := by
  cases scheme with
  | utf8 => exact absurd rfl wide
  | utf16 o =>
    let g : Int → List UInt8 := fun u => o.arrange (low 2 u)
    have glen : ∀ u, (g u).length = 2 := fun u => by
      simp only [g, Order.arrange_length, low_length]
    let U := cs.flatMap fun c => units c.toNat
    have bytes : Scheme.encode (.utf16 o) cs = U.flatMap g := by
      simp only [Scheme.encode, U, g, List.flatMap_assoc]
    have bound := length_le_flatMap g 2 glen (by decide) U
    simp only [Scheme.candidate]
    rw [bytes, chunks_flatMap 2 g glen (by decide) U _ bound, List.map_map]
    have values : U.map ((fun g => (unsigned (o.arrange g)).toNat) ∘ g) = U.map Int.toNat := by
      apply List.map_congr_left
      intro u mem
      obtain ⟨c, _, inner⟩ := List.mem_flatMap.mp mem
      have valid : c.toNat < 55296 ∨ (57343 < c.toNat ∧ c.toNat < 1114112) := c.valid
      have range := units_range (by omega) u inner
      exact unit_value o range.1 range.2
    rw [values]
    exact join_units cs _ (by omega)
  | utf32 o =>
    let g : Char → List UInt8 := fun c => o.arrange (low 4 (Int.ofNat c.toNat))
    have glen : ∀ c, (g c).length = 4 := fun c => by
      simp only [g, Order.arrange_length, low_length]
    have bound := length_le_flatMap g 4 glen (by decide) cs
    simp only [Scheme.candidate]
    change some ((chunks 4 (cs.flatMap g).length (cs.flatMap g)).map _) = some cs
    rw [chunks_flatMap 4 g glen (by decide) cs _ bound, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_id cs]
    apply List.map_congr_left
    intro c _
    have valid : c.toNat < 55296 ∨ (57343 < c.toNat ∧ c.toNat < 1114112) := c.valid
    simp only [Function.comp, g, Order.involutive, unsigned_low]
    have fit : Int.ofNat c.toNat % 256 ^ 4 = Int.ofNat c.toNat :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by
        show (c.toNat : Int) < 256 ^ 4
        omega)
    rw [fit, toNat_ofNat]
    exact Char.ofNat_toNat c

def decodeAt (rs : Readings) (name : String) (b : ByteArray) :
    Option { result : Option String // ∀ c, ExtendsReadings c rs → Decoded c name b result } :=
  match found : Scheme.named name with
  | none => some ⟨none, fun _ _ scheme listed => by rw [found] at listed; contradiction⟩
  | some .utf8 =>
    if valid : b.IsValidUTF8 then
      some ⟨some (String.fromUTF8 b valid), fun _ _ =>
        ⟨.utf8, found, congrArg (fun s : String => contents s.toByteArray) String.ofList_toList⟩⟩
    else if sel : (illFormed.key,"no-value") ∈ rs then
      some ⟨none, fun _ ext scheme listed => by
        cases Option.some.inj (found.symm.trans listed)
        exact ⟨fun s eq => valid ⟨s.toList, (contents_inj eq).symm.trans String.toByteArray_ofList⟩,
          fun _ => ext _ _ sel⟩⟩
    else none
  | some scheme =>
    if broken : b.size % scheme.unit ≠ 0 then
      some ⟨none, fun _ _ other listed => by
        cases Option.some.inj (found.symm.trans listed)
        refine ⟨fun s eq => broken ?_, fun whole => absurd whole broken⟩
        have size : (contents b).length = b.size := rfl
        rw [← size, ← eq]
        exact scheme.whole _⟩
    else if wide : scheme.unit ≠ 1 then
      let refuse (none_ : ∀ s : String, scheme.encode s.toList ≠ contents b) :
          Option { result : Option String // ∀ c, ExtendsReadings c rs →
            Decoded c name b result } :=
        if sel : (illFormed.key,"no-value") ∈ rs then
          some ⟨none, fun _ ext other listed => by
            cases Option.some.inj (found.symm.trans listed)
            exact ⟨none_, fun _ => ext _ _ sel⟩⟩
        else none
      match hc : scheme.candidate (contents b) with
      | some cs =>
        if same : scheme.encode cs = contents b then
          some ⟨some (String.ofList cs), fun _ _ =>
            ⟨scheme, found, by rw [String.toList_ofList]; exact same⟩⟩
        else refuse fun s eq => by
          have full := scheme.candidate_complete wide s.toList
          rw [eq, hc] at full
          rw [Option.some.inj full] at same
          exact same eq
      | none => refuse fun s eq => by
          have full := scheme.candidate_complete wide s.toList
          rw [eq, hc] at full
          contradiction
    else none

def decodeAnswer (rs : Readings) (a : decoding.Args) : decode.Answer rs a :=
  decodeAt rs a.1 a.2.1

def encodeAnswer (rs : Readings) (a : Text.pair.Args) : encode.Answer rs a :=
  match found : Scheme.named a.1 with
  | none => some ⟨none, fun _ _ => found⟩
  | some scheme =>
    some ⟨some (scheme.encode a.2.1.toList).toByteArray, fun _ _ =>
      ⟨scheme, found, List.toList_data_toByteArray⟩⟩

end KoreLean.Builtin.Octets
