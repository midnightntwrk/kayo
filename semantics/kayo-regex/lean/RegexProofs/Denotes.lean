import RegexSpec.Ast

open KayoSpec KayoSpec.RegexSpec
namespace RegexProofs

def isWordByte (b : UInt8) : Bool :=
  (48 ≤ b && b ≤ 57) || (65 ≤ b && b ≤ 90) || b == 95 || (97 ≤ b && b ≤ 122)

def isNonAscii (b : UInt8) : Bool := 128 ≤ b

def prevNonAscii (pre : List UInt8) : Bool := pre.getLast?.any isNonAscii
def prevWord (pre : List UInt8) : Bool := pre.getLast?.any isWordByte
def nextNonAscii (post : List UInt8) : Bool := post.head?.any isNonAscii
def nextWord (post : List UInt8) : Bool := post.head?.any isWordByte

def wordBoundary (positive : Bool) (pre post : List UInt8) : Bool :=
  !(prevNonAscii pre || nextNonAscii post) && ((prevWord pre != nextWord post) == positive)

def byteInRanges (b : UInt8) (rs : List (UInt8 × UInt8)) : Bool :=
  rs.any fun r => r.1 ≤ b && b ≤ r.2

def classMatch (neg : Bool) (rs : List (UInt8 × UInt8)) (b : UInt8) : Bool :=
  byteInRanges b rs != neg

def isUtf8Tail (b : UInt8) : Bool := 0x80 ≤ b && b ≤ 0xBF

def utf8TailMatch (lo hi : UInt8) (more : Nat) : List UInt8 → Bool
  | [] => false
  | b :: rest => lo ≤ b && b ≤ hi && rest.length == more && rest.all isUtf8Tail

def utf8Lead (b0 : UInt8) : Option (UInt8 × UInt8 × Nat) :=
  if 0xC2 ≤ b0 ∧ b0 ≤ 0xDF then some (0x80, 0xBF, 0)
  else if b0 = 0xE0 then some (0xA0, 0xBF, 1)
  else if (0xE1 ≤ b0 ∧ b0 ≤ 0xEC) ∨ (0xEE ≤ b0 ∧ b0 ≤ 0xEF) then some (0x80, 0xBF, 1)
  else if b0 = 0xED then some (0x80, 0x9F, 1)
  else if b0 = 0xF0 then some (0x90, 0xBF, 2)
  else if 0xF1 ≤ b0 ∧ b0 ≤ 0xF3 then some (0x80, 0xBF, 2)
  else if b0 = 0xF4 then some (0x80, 0x8F, 2)
  else none

def isUtf8Mb : List UInt8 → Bool
  | [] => false
  | b0 :: rest =>
    match utf8Lead b0 with
    | some (lo, hi, more) => utf8TailMatch lo hi more rest
    | none => false

def utf8WhiteSpace : List (List UInt8) :=
  [[0xC2, 0x85], [0xC2, 0xA0], [0xE1, 0x9A, 0x80],
   [0xE2, 0x80, 0x80], [0xE2, 0x80, 0x81], [0xE2, 0x80, 0x82], [0xE2, 0x80, 0x83],
   [0xE2, 0x80, 0x84], [0xE2, 0x80, 0x85], [0xE2, 0x80, 0x86], [0xE2, 0x80, 0x87],
   [0xE2, 0x80, 0x88], [0xE2, 0x80, 0x89], [0xE2, 0x80, 0x8A],
   [0xE2, 0x80, 0xA8], [0xE2, 0x80, 0xA9], [0xE2, 0x80, 0xAF], [0xE2, 0x81, 0x9F],
   [0xE3, 0x80, 0x80]]

inductive Iter (P : List UInt8 → List UInt8 → List UInt8 → Prop) :
    Nat → List UInt8 → List UInt8 → List UInt8 → Prop where
  | zero (pre post : List UInt8) : Iter P 0 pre [] post
  | succ {n : Nat} {pre w1 w2 post : List UInt8} :
      P pre w1 (w2 ++ post) → Iter P n (pre ++ w1) w2 post → Iter P (n + 1) pre (w1 ++ w2) post

def Denotes : Re → List UInt8 → List UInt8 → List UInt8 → Prop
  | .Empty, _, _, _ => False
  | .Eps, _, w, _ => w = []
  | .Byte c, _, w, _ => w = [c]
  | .Class neg rs, _, w, _ => ∃ b, w = [b] ∧ classMatch neg rs b = true
  | .Utf8Mb, _, w, _ => isUtf8Mb w = true
  | .Utf8MbExcept excl, _, w, _ => isUtf8Mb w = true ∧ w ∉ excl
  | .Utf8Ws true, _, w, _ => w ∈ utf8WhiteSpace
  | .Utf8Ws false, _, w, _ => isUtf8Mb w = true ∧ w ∉ utf8WhiteSpace
  | .Utf8Tail lo hi more, _, w, _ => utf8TailMatch lo hi more.toNat w = true
  | .Utf8TailExcept lo hi more excl, _, w, _ => utf8TailMatch lo hi more.toNat w = true ∧ w ∉ excl
  | .StartAnchor, pre, w, _ => w = [] ∧ pre = []
  | .EndAnchor, _, w, post => w = [] ∧ post = []
  | .WordBoundary positive, pre, w, post => w = [] ∧ wordBoundary positive pre post = true
  | .Seq a b, pre, w, post =>
    ∃ w1 w2, w = w1 ++ w2 ∧ Denotes a pre w1 (w2 ++ post) ∧ Denotes b (pre ++ w1) w2 post
  | .Alt a b, pre, w, post => Denotes a pre w post ∨ Denotes b pre w post
  | .Star a, pre, w, post => ∃ n, Iter (Denotes a) n pre w post
  | .Plus a, pre, w, post => ∃ n, Iter (Denotes a) (n + 1) pre w post
  | .Rep a lo hi, pre, w, post =>
    ∃ n, lo.toNat ≤ n ∧ (∀ m, hi = some m → n ≤ m.toNat) ∧ Iter (Denotes a) n pre w post

def hasWordBoundary : Re → Bool
  | .WordBoundary _ => true
  | .Seq a b | .Alt a b => hasWordBoundary a || hasWordBoundary b
  | .Star a | .Plus a | .Rep a _ _ => hasWordBoundary a
  | _ => false

def Matches (quit : Bool) (r : Re) (s : List UInt8) : Prop :=
  (quit = true → ∀ b ∈ s, isNonAscii b = false) ∧ Denotes r [] s []

def WellFormed : Re → Prop
  | .Utf8MbExcept excl => excl.length < UInt64.size ∧ ∀ e ∈ excl, isUtf8Mb e = true
  | .Utf8TailExcept _ _ more excl =>
    excl.length < UInt64.size ∧ ∀ e ∈ excl, e.length ≤ more.toNat + 1
  | .Seq a b | .Alt a b => WellFormed a ∧ WellFormed b
  | .Star a | .Plus a => WellFormed a
  | .Rep a lo hi => WellFormed a ∧ ∀ m, hi = some m → lo ≤ m
  | _ => True

theorem iter_byte (c : UInt8) (n : Nat) (pre w post : List UInt8) :
    Iter (Denotes (.Byte c)) n pre w post ↔ w = List.replicate n c := by
  constructor
  · intro h
    induction h with
    | zero => rfl
    | succ h1 _ ih =>
      simp only [Denotes] at h1
      rw [h1, ih]
      rfl
  · intro h
    subst h
    induction n generalizing pre with
    | zero => exact .zero pre post
    | succ n ih => exact .succ (w1 := [c]) rfl (ih (pre ++ [c]))

section Sanity

private def bytes (s : String) : List UInt8 := s.toUTF8.data.toList

private def encodeScalars (cs : List Nat) : List (List UInt8) :=
  cs.map fun c => bytes (String.singleton (Char.ofNat c))

#guard utf8WhiteSpace = encodeScalars
  [0x85, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008,
   0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000]
#guard utf8WhiteSpace.all isUtf8Mb

#guard (encodeScalars [0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF]).all isUtf8Mb
#guard isUtf8Mb (bytes "é")
#guard isUtf8Mb (bytes "€")
#guard isUtf8Mb (bytes "😀")
#guard !isUtf8Mb (bytes "a")
#guard !isUtf8Mb (bytes "éa")
#guard !isUtf8Mb []
#guard !isUtf8Mb [0xC0, 0x80]
#guard !isUtf8Mb [0xC1, 0xBF]
#guard !isUtf8Mb [0xE0, 0x80, 0x80]
#guard !isUtf8Mb [0xED, 0xA0, 0x80]
#guard !isUtf8Mb [0xF0, 0x80, 0x80, 0x80]
#guard !isUtf8Mb [0xF4, 0x90, 0x80, 0x80]
#guard !isUtf8Mb [0xF5, 0x80, 0x80, 0x80]
#guard !isUtf8Mb [0xC3]
#guard !isUtf8Mb [0xC3, 0x41]
#guard !isUtf8Mb [0xE2, 0x82]
#guard !isUtf8Mb [0x80]

#guard utf8TailMatch 0x80 0xBF 1 [0x82, 0xAC]
#guard !utf8TailMatch 0x80 0xBF 1 [0x82]
#guard !utf8TailMatch 0x80 0xBF 0 [0x82, 0xAC]
#guard !utf8TailMatch 0xA0 0xBF 1 [0x82, 0xAC]

#guard classMatch false [(97, 122), (48, 57)] 113
#guard !classMatch false [(97, 122), (48, 57)] 65
#guard classMatch true [(97, 122)] 65
#guard classMatch true [(97, 122)] 0xC3
#guard !classMatch true [(97, 122)] 113
#guard !classMatch false [] 0

#guard (bytes "azAZ09_").all isWordByte
#guard !(bytes " -@[`{/:").any isWordByte
#guard !isWordByte 0xC3

#guard wordBoundary true [] (bytes "a")
#guard wordBoundary true (bytes "a") []
#guard wordBoundary true (bytes "a") (bytes " ")
#guard !wordBoundary true (bytes "a") (bytes "b")
#guard !wordBoundary true [] []
#guard wordBoundary false (bytes "a") (bytes "b")
#guard wordBoundary false [] []
#guard !wordBoundary false [] (bytes "a")
#guard !wordBoundary true (bytes "é") (bytes "a")
#guard !wordBoundary false (bytes "é") (bytes "a")
#guard !wordBoundary true (bytes "a") (bytes "é")
#guard !wordBoundary false (bytes " ") (bytes "é")

private abbrev a : Re := .Byte 97
private abbrev b : Re := .Byte 98

example : ¬ Denotes .Empty [] [] [] := by simp [Denotes]
example : Denotes .Eps [] [] [] := by simp [Denotes]
example : ¬ Denotes .Eps [] [97] [] := by simp [Denotes]

example : Denotes (.Seq a b) [] [97, 98] [] := ⟨[97], [98], rfl, rfl, rfl⟩
example : ¬ Denotes (.Seq a b) [] [97, 99] [] := by
  rintro ⟨w1, w2, h, h1, h2⟩
  simp only [Denotes] at h1 h2
  subst h1 h2
  simp at h
example : ¬ Denotes (.Seq a b) [] [97] [] := by
  rintro ⟨w1, w2, h, h1, h2⟩
  simp only [Denotes] at h1 h2
  subst h1 h2
  simp at h

example : Denotes (.Alt a b) [] [98] [] := .inr rfl
example : ¬ Denotes (.Alt a b) [] [99] [] := by simp [Denotes]

example : Denotes (.Class false [(97, 122)]) [] [113] [] := ⟨113, rfl, by decide⟩
example : ¬ Denotes (.Class false [(97, 122)]) [] [65] [] := by
  rintro ⟨x, h, hx⟩
  cases h
  revert hx
  decide
example : ¬ Denotes (.Class false [(97, 122)]) [] [113, 113] [] := by simp [Denotes]
example : Denotes (.Class true [(97, 122)]) [] [0xC3] [] := ⟨0xC3, rfl, by decide⟩

example : Denotes (.Star a) [] [] [] := ⟨0, .zero _ _⟩
example : Denotes (.Star a) [] [97, 97, 97] [] := ⟨3, (iter_byte ..).2 rfl⟩
example : ¬ Denotes (.Star a) [] [97, 98] [] := by
  rintro ⟨n, h⟩
  have h := congrArg (fun l => decide (98 ∈ l)) ((iter_byte ..).1 h)
  simp at h

example : Denotes (.Plus a) [] [97] [] := ⟨0, (iter_byte ..).2 rfl⟩
example : ¬ Denotes (.Plus a) [] [] [] := by
  rintro ⟨n, h⟩
  simpa using (iter_byte ..).1 h

example : Denotes (.Rep a 2 (some 3)) [] [97, 97] [] :=
  ⟨2, by decide, by rintro m ⟨⟩; decide, (iter_byte ..).2 rfl⟩
example : Denotes (.Rep a 2 (some 3)) [] [97, 97, 97] [] :=
  ⟨3, by decide, by rintro m ⟨⟩; decide, (iter_byte ..).2 rfl⟩
example : Denotes (.Rep a 2 none) [] [97, 97, 97, 97] [] :=
  ⟨4, by decide, by simp, (iter_byte ..).2 rfl⟩
example : ¬ Denotes (.Rep a 2 (some 3)) [] [97] [] := by
  rintro ⟨n, hlo, _, h⟩
  have h := congrArg List.length ((iter_byte ..).1 h)
  simp at h
  subst h
  revert hlo
  decide
example : ¬ Denotes (.Rep a 2 (some 3)) [] [97, 97, 97, 97] [] := by
  rintro ⟨n, _, hhi, h⟩
  have h := congrArg List.length ((iter_byte ..).1 h)
  simp at h
  subst h
  exact absurd (hhi 3 rfl) (by decide)
example : ¬ Denotes (.Rep a 0 (some 0)) [] [97] [] := by
  rintro ⟨n, _, hhi, h⟩
  have h := congrArg List.length ((iter_byte ..).1 h)
  simp at h
  subst h
  exact absurd (hhi 0 rfl) (by decide)

example : Denotes .Utf8Mb [] [0xC3, 0xA9] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes .Utf8Mb [] [97] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes .Utf8Mb [] [0xED, 0xA0, 0x80] [] := by
  simp only [Denotes]
  decide
example : Denotes (.Utf8MbExcept [[0xC3, 0xA9]]) [] [0xC3, 0xA8] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes (.Utf8MbExcept [[0xC3, 0xA9]]) [] [0xC3, 0xA9] [] := by
  simp only [Denotes]
  decide
example : Denotes (.Utf8Ws true) [] [0xE2, 0x80, 0xA8] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes (.Utf8Ws true) [] [0xC3, 0xA9] [] := by
  simp only [Denotes]
  decide
example : Denotes (.Utf8Ws false) [] [0xC3, 0xA9] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes (.Utf8Ws false) [] [0xE2, 0x80, 0xA8] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes (.Utf8Ws false) [] [0x20] [] := by
  simp only [Denotes]
  decide
example : Denotes (.Utf8Tail 0x80 0xBF 1) [] [0x82, 0xAC] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes (.Utf8Tail 0x80 0xBF 1) [] [0x82] [] := by
  simp only [Denotes]
  decide
example : Denotes (.Utf8TailExcept 0x80 0xBF 0 [[0xA9]]) [] [0xA8] [] := by
  simp only [Denotes]
  decide
example : ¬ Denotes (.Utf8TailExcept 0x80 0xBF 0 [[0xA9]]) [] [0xA9] [] := by
  simp only [Denotes]
  decide

example : Denotes .StartAnchor [] [] [97] := ⟨rfl, rfl⟩
example : ¬ Denotes .StartAnchor [97] [] [] := by simp [Denotes]
example : Denotes .EndAnchor [97] [] [] := ⟨rfl, rfl⟩
example : ¬ Denotes .EndAnchor [] [] [97] := by simp [Denotes]
example : Denotes (.Seq .StartAnchor (.Seq a .EndAnchor)) [] [97] [] :=
  ⟨[], [97], rfl, ⟨rfl, rfl⟩, [97], [], rfl, rfl, rfl, rfl⟩
example : ¬ Denotes (.Seq a (.Seq .StartAnchor b)) [] [97, 98] [] := by
  rintro ⟨w1, w2, _, h1, w3, w4, _, ⟨_, h3⟩, _⟩
  simp only [Denotes] at h1
  subst h1
  simp at h3

example : Denotes (.Seq (.WordBoundary true) a) [] [97] [] :=
  ⟨[], [97], rfl, ⟨rfl, by decide⟩, rfl⟩
example : Denotes (.Seq a (.Seq (.WordBoundary false) b)) [] [97, 98] [] :=
  ⟨[97], [98], rfl, rfl, [], [98], rfl, ⟨rfl, by decide⟩, rfl⟩
example : ¬ Denotes (.Seq a (.Seq (.WordBoundary true) b)) [] [97, 98] [] := by
  rintro ⟨w1, w2, h, h1, w3, w4, h', ⟨h3, h4⟩, h5⟩
  simp only [Denotes] at h1 h5
  subst h1 h3 h5 h'
  revert h4
  decide
example (positive : Bool) : ¬ Denotes (.WordBoundary positive) [0xC3, 0xA9] [] [97] := by
  cases positive <;> simp [Denotes] <;> decide
example (positive : Bool) : ¬ Denotes (.WordBoundary positive) [97] [] [0xC3, 0xA9] := by
  cases positive <;> simp [Denotes] <;> decide

example : Matches false (.Seq a b) [97, 98] := ⟨by simp, [97], [98], rfl, rfl, rfl⟩
example : Matches (hasWordBoundary (.Seq (.WordBoundary true) a)) (.Seq (.WordBoundary true) a) [97] :=
  ⟨by decide, [], [97], rfl, ⟨rfl, by decide⟩, rfl⟩
example : Denotes (.Alt (.WordBoundary true) .Utf8Mb) [] [0xC3, 0xA9] [] :=
  .inr (by simp only [Denotes]; decide)
example : ¬ Matches (hasWordBoundary (.Alt (.WordBoundary true) .Utf8Mb))
    (.Alt (.WordBoundary true) .Utf8Mb) [0xC3, 0xA9] := by
  rintro ⟨h, _⟩
  exact absurd (h rfl 0xC3 (by simp)) (by decide)

example : WellFormed (.Rep a 2 (some 3)) := ⟨trivial, by rintro m ⟨⟩; decide⟩
example : ¬ WellFormed (.Rep a 3 (some 2)) := by
  rintro ⟨_, h⟩
  exact absurd (h 2 rfl) (by decide)
example : ¬ WellFormed (.Utf8MbExcept [[0xC3, 0xA9, 0x80]]) := by
  rintro ⟨_, h⟩
  exact absurd (h [0xC3, 0xA9, 0x80] (by simp)) (by decide)
example : WellFormed (.Utf8MbExcept [[0xC3, 0xA9]]) := ⟨by decide, by decide⟩

end Sanity

end RegexProofs
