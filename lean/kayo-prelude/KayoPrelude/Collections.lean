module

public import KayoPrelude.Arithmetic
public import Std.Data.HashSet.Lemmas

@[expose] public section
namespace KayoSpec

structure KayoBytes where
  data : List UInt8
  deriving Repr, BEq, Inhabited

instance : KayoCanon KayoBytes where
  kCanon b := s!"bytes([{String.intercalate ", " (b.data.map (fun x => toString x.toNat))}])"

class KayoCmp (α : Type) where
  kCmp : α → α → Ordering

def kayoCmpList {α : Type} [KayoCmp α] : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys =>
    match KayoCmp.kCmp a b with
    | .eq => kayoCmpList xs ys
    | o => o

instance : KayoCmp Unit where kCmp _ _ := .eq
instance : KayoCmp UInt8 where kCmp a b := compare a b
instance : KayoCmp UInt16 where kCmp a b := compare a b
instance : KayoCmp UInt32 where kCmp a b := compare a b
instance : KayoCmp UInt64 where kCmp a b := compare a b
instance : KayoCmp Int64 where kCmp a b := compare a b
instance : KayoCmp Nat where kCmp a b := compare a b
instance : KayoCmp Int where kCmp a b := compare a b
instance : KayoCmp KayoU256 where kCmp a b := compare a.val b.val
instance : KayoCmp String where kCmp a b := compare a b
instance : KayoCmp Bool where kCmp a b := compare a b
instance : KayoCmp KayoBytes where kCmp a b := kayoCmpList a.data b.data
instance {α β : Type} [KayoCmp α] [KayoCmp β] : KayoCmp (α × β) where
  kCmp a b :=
    match KayoCmp.kCmp a.1 b.1 with
    | .eq => KayoCmp.kCmp a.2 b.2
    | o => o
instance {α : Type} [KayoCmp α] : KayoCmp (List α) where
  kCmp := kayoCmpList
instance {α : Type} [KayoCmp α] : KayoCmp (Option α) where
  kCmp
    | some x, some y => KayoCmp.kCmp x y
    | some _, none => .lt
    | none, some _ => .gt
    | none, none => .eq
instance {ε α : Type} [KayoCmp ε] [KayoCmp α] : KayoCmp (Except ε α) where
  kCmp
    | .ok x, .ok y => KayoCmp.kCmp x y
    | .error x, .error y => KayoCmp.kCmp x y
    | .ok _, .error _ => .lt
    | .error _, .ok _ => .gt

class KayoKeyOrd (α : Type) where
  kLt : α → α → Bool

instance : KayoKeyOrd Unit where kLt _ _ := false
instance : KayoKeyOrd UInt8 where kLt a b := a < b
instance : KayoKeyOrd UInt16 where kLt a b := a < b
instance : KayoKeyOrd UInt32 where kLt a b := a < b
instance : KayoKeyOrd UInt64 where kLt a b := a < b
instance : KayoKeyOrd Int64 where kLt a b := a < b
instance : KayoKeyOrd Nat where kLt a b := a < b
instance : KayoKeyOrd Int where kLt a b := a < b
instance : KayoKeyOrd KayoU256 where kLt a b := a.val < b.val
instance : KayoKeyOrd String where kLt a b := a < b
instance : KayoKeyOrd Bool where kLt a b := (!a) && b
instance : KayoKeyOrd KayoBytes where kLt a b := a.data < b.data
instance {α β : Type} [BEq α] [KayoKeyOrd α] [KayoKeyOrd β] : KayoKeyOrd (α × β) where
  kLt a b := if a.1 == b.1 then KayoKeyOrd.kLt a.2 b.2 else KayoKeyOrd.kLt a.1 b.1
instance {α : Type} [BEq α] [KayoKeyOrd α] : KayoKeyOrd (List α) where
  kLt a b := List.lex a b KayoKeyOrd.kLt
instance {α : Type} [KayoKeyOrd α] : KayoKeyOrd (Option α) where
  kLt
    | some x, some y => KayoKeyOrd.kLt x y
    | some _, none => true
    | none, _ => false
deriving instance BEq for Except
instance {ε α : Type} [KayoKeyOrd ε] [KayoKeyOrd α] : KayoKeyOrd (Except ε α) where
  kLt
    | .ok x, .ok y => KayoKeyOrd.kLt x y
    | .error x, .error y => KayoKeyOrd.kLt x y
    | .ok _, .error _ => true
    | .error _, .ok _ => false

structure KayoMap (κ ν : Type) where
  entries : List (κ × ν)
  deriving Repr, BEq

def KayoMap.empty {κ ν : Type} : KayoMap κ ν := ⟨[]⟩

def KayoMap.insert {κ ν : Type} [BEq κ] [KayoKeyOrd κ] (m : KayoMap κ ν) (k : κ) (v : ν) : KayoMap κ ν :=
  let rec go : List (κ × ν) → List (κ × ν)
    | [] => [(k, v)]
    | (k', v') :: rest =>
      if k == k' then (k, v) :: rest
      else if KayoKeyOrd.kLt k k' then (k, v) :: (k', v') :: rest
      else (k', v') :: go rest
  ⟨go m.entries⟩

def KayoMap.get {κ ν : Type} [BEq κ] (m : KayoMap κ ν) (k : κ) : Option ν :=
  match m.entries.find? (fun p => p.1 == k) with
  | some p => some p.2
  | none => none

def KayoMap.getOr {κ ν : Type} [BEq κ] (m : KayoMap κ ν) (k : κ) (defVal : ν) : ν :=
  match KayoMap.get m k with
  | some v => v
  | none => defVal

def KayoMap.remove {κ ν : Type} [BEq κ] (m : KayoMap κ ν) (k : κ) : KayoMap κ ν :=
  ⟨m.entries.filter (fun p => !(p.1 == k))⟩

def KayoMap.contains {κ ν : Type} [BEq κ] (m : KayoMap κ ν) (k : κ) : Bool :=
  m.entries.any (fun p => p.1 == k)

def KayoMap.len {κ ν : Type} (m : KayoMap κ ν) : UInt64 := UInt64.ofNat m.entries.length

instance {κ ν : Type} [KayoCanon κ] [KayoCanon ν] : KayoCanon (KayoMap κ ν) where
  kCanon m :=
    let parts := m.entries.map (fun p => s!"{KayoCanon.kCanon p.1} => {KayoCanon.kCanon p.2}")
    s!"map(\{{String.intercalate ", " parts}})"

instance {κ ν : Type} [KayoCmp κ] [KayoCmp ν] : KayoCmp (KayoMap κ ν) where
  kCmp a b := KayoCmp.kCmp a.entries b.entries

instance {κ ν : Type} [BEq κ] [BEq ν] [KayoKeyOrd κ] [KayoKeyOrd ν] : KayoKeyOrd (KayoMap κ ν) where
  kLt a b := KayoKeyOrd.kLt a.entries b.entries

/-- Unbundled strict-sortedness invariant for `KayoMap` (keeps `KayoMap` usable in nested inductives). -/
def KayoMap.WF {κ ν : Type} [KayoKeyOrd κ] (m : KayoMap κ ν) : Prop :=
  List.Pairwise (fun a b => KayoKeyOrd.kLt a.1 b.1 = true) m.entries

structure KayoSet (α : Type) where
  elems : List α
  deriving Repr, BEq

def KayoSet.empty {α : Type} : KayoSet α := ⟨[]⟩

def KayoSet.insert {α : Type} [BEq α] [KayoKeyOrd α] (s : KayoSet α) (x : α) : KayoSet α :=
  let rec go : List α → List α
    | [] => [x]
    | y :: rest =>
      if x == y then y :: rest
      else if KayoKeyOrd.kLt x y then x :: y :: rest
      else y :: go rest
  ⟨go s.elems⟩

def KayoSet.contains {α : Type} [BEq α] (s : KayoSet α) (x : α) : Bool :=
  s.elems.any (fun y => y == x)

namespace KayoSet

def addSeen (state : KayoSet String × Bool) (x : String) : KayoSet String × Bool :=
  if state.1.contains x then (state.1, false) else (state.1.insert x, state.2)

def allUniqueStrings (xs : List String) : Bool :=
  (xs.foldl addSeen (empty, true)).2

theorem contains_insert (s : KayoSet String) (x y : String) :
    (s.insert x).contains y = (x == y || s.contains y) := by
  unfold contains insert
  induction s.elems with
  | nil => rfl
  | cons z zs ih =>
    simp only [insert.go, List.any_cons] at *
    split
    · rename_i h
      rw [beq_iff_eq] at h
      subst z
      simp
    split
    · rfl
    · rw [List.any_cons, ih, Bool.or_left_comm]

-- Standalone emission strips imports. Keep the fold there and specialize when Std is loaded.
section
local macro "withHashSet " cmds:command* "endHashSet" : command => do
  if ← Lean.Macro.hasDecl `Std.HashSet.contains_insert then
    return ⟨Lean.mkNullNode (cmds.map (·.raw))⟩
  return ⟨Lean.mkNullNode #[]⟩

withHashSet
def uniqueGo : Std.HashSet String → List String → Bool
  | _, [] => true
  | seen, x :: xs =>
    if seen.contains x then false else uniqueGo (seen.insert x) xs

theorem unique_aux (xs : List String) (s : KayoSet String) (t : Std.HashSet String)
    (ok : Bool) (h : ∀ x, s.contains x = t.contains x) :
    (xs.foldl addSeen (s, ok)).2 = (ok && uniqueGo t xs) := by
  induction xs generalizing s t ok with
  | nil => simp [uniqueGo]
  | cons x xs ih =>
    simp only [List.foldl_cons, addSeen, uniqueGo, h]
    split
    · simp [ih s t false h]
    · have hi : ∀ y, (s.insert x).contains y = (t.insert x).contains y := by
        intro y
        rw [contains_insert, Std.HashSet.contains_insert, h]
      exact ih _ _ ok hi

def allUniqueStringsFast (xs : List String) : Bool := uniqueGo ∅ xs

@[csimp] theorem allUniqueStrings_eq_fast : allUniqueStrings = allUniqueStringsFast := by
  funext xs
  have h : ∀ x, (empty : KayoSet String).contains x = (∅ : Std.HashSet String).contains x :=
    fun x => by rw [Std.HashSet.contains_empty]; rfl
  simp [allUniqueStrings, allUniqueStringsFast, unique_aux xs empty ∅ true h]
endHashSet
end

end KayoSet

def KayoSet.len {α : Type} (s : KayoSet α) : UInt64 := UInt64.ofNat s.elems.length

instance {α : Type} [KayoCanon α] : KayoCanon (KayoSet α) where
  kCanon s := s!"set(\{{String.intercalate ", " (s.elems.map KayoCanon.kCanon)}})"

instance {α : Type} [KayoCmp α] : KayoCmp (KayoSet α) where
  kCmp a b := KayoCmp.kCmp a.elems b.elems

instance {α : Type} [BEq α] [KayoKeyOrd α] : KayoKeyOrd (KayoSet α) where
  kLt a b := KayoKeyOrd.kLt a.elems b.elems

/-- Unbundled strict-sortedness invariant for `KayoSet` (keeps `KayoSet` usable in nested inductives). -/
def KayoSet.WF {α : Type} [KayoKeyOrd α] (s : KayoSet α) : Prop :=
  List.Pairwise (fun a b => KayoKeyOrd.kLt a b = true) s.elems

class KayoConcat (α : Type) where
  kConcat : α → α → α

instance : KayoConcat String where kConcat a b := a ++ b
instance {α : Type} : KayoConcat (List α) where kConcat a b := a ++ b
instance : KayoConcat KayoBytes where kConcat a b := ⟨a.data ++ b.data⟩

def kayoListGet {α : Type} (xs : List α) (idx : UInt64) : Option α :=
  xs[idx.toNat]?

def kayoListGetOr {α : Type} (xs : List α) (idx : UInt64) (defVal : α) : α :=
  (xs[idx.toNat]?).getD defVal

def kayoListSet {α : Type} (xs : List α) (idx : UInt64) (val : α) : List α :=
  xs.set idx.toNat val

def kayoListTake {α : Type} (xs : List α) (n : UInt64) : List α :=
  xs.take n.toNat

def kayoListDrop {α : Type} (xs : List α) (n : UInt64) : List α :=
  xs.drop n.toNat

def KayoBytes.empty : KayoBytes := ⟨[]⟩
def KayoBytes.fromU8 (b : UInt8) : KayoBytes := ⟨[b]⟩
def KayoBytes.fromList (xs : List UInt8) : KayoBytes := ⟨xs⟩
def KayoBytes.zeros (n : UInt64) : KayoBytes := ⟨List.replicate n.toNat (0 : UInt8)⟩
def KayoBytes.len (b : KayoBytes) : UInt64 := UInt64.ofNat b.data.length
def KayoBytes.get (b : KayoBytes) (idx : UInt64) : Option UInt8 := b.data[idx.toNat]?
def KayoBytes.getOr (b : KayoBytes) (idx : UInt64) (d : UInt8) : UInt8 := (b.data[idx.toNat]?).getD d
def KayoBytes.slice (b : KayoBytes) (off len : UInt64) : KayoBytes := ⟨(b.data.drop off.toNat).take len.toNat⟩
def KayoBytes.concat (a b : KayoBytes) : KayoBytes := ⟨a.data ++ b.data⟩
def KayoBytes.toU256Be (b : KayoBytes) : KayoU256 :=
  KayoU256.ofNat (b.data.foldl (fun acc x => acc * 256 + x.toNat) 0)

def KayoBytes.toU256BeFast (b : KayoBytes) : KayoU256 :=
  KayoU256.ofNat ((b.data.drop (b.data.length - 32)).foldl (fun acc x => acc * 256 + x.toNat) 0)

private theorem foldBytes_add (xs : List UInt8) (a d : Nat) :
    xs.foldl (fun acc x => acc * 256 + x.toNat) (a + d) =
      xs.foldl (fun acc x => acc * 256 + x.toNat) a + d * 256 ^ xs.length := by
  induction xs generalizing a d with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.pow_succ]
    rw [show a * 256 + d * 256 + x.toNat = (a * 256 + x.toNat) + d * 256 by omega, ih]
    ac_rfl

@[csimp] theorem KayoBytes.toU256Be_eq_fast : @toU256Be = @toU256BeFast := by
  funext b
  unfold toU256BeFast
  by_cases h : b.data.length ≤ 32
  · simp [toU256Be, Nat.sub_eq_zero_of_le h]
  · let n := b.data.length - 32
    let suffix := b.data.drop n
    have hs : suffix.length = 32 := by
      simp only [suffix, n, List.length_drop]
      omega
    apply KayoU256.eq_of_val_eq
    change (b.data.foldl (fun acc x => acc * 256 + x.toNat) 0) % 2^256 =
      (suffix.foldl (fun acc x => acc * 256 + x.toNat) 0) % 2^256
    conv => lhs; rw [← List.take_append_drop n b.data, List.foldl_append]
    rw [← show 0 + (b.data.take n).foldl (fun acc x => acc * 256 + x.toNat) 0 =
      (b.data.take n).foldl (fun acc x => acc * 256 + x.toNat) 0 by simp]
    change (suffix.foldl _ (0 + _)) % _ = _
    rw [foldBytes_add, hs, show (256 : Nat)^32 = 2^256 by decide, Nat.add_mul_mod_self_right]

def KayoBytes.fromU256Be (w : KayoU256) : KayoBytes :=
  let rec go : Nat → Nat → List UInt8 → List UInt8
    | 0, _, acc => acc
    | n + 1, cur, acc => go n (cur / 256) (UInt8.ofNat (cur % 256) :: acc)
  ⟨go 32 w.val []⟩

def kayoListLast {α : Type} : List α → KayoRes α
  | [] => .refused "empty-trace"
  | [x] => .ok x
  | _ :: xs => kayoListLast xs

def kayoListFirst {α : Type} : List α → KayoRes α
  | [] => .refused "empty-trace"
  | x :: _ => .ok x

def kayoFieldFirst {α : Type} : List α → KayoRes α
  | [] => .refused "missing-field"
  | x :: _ => .ok x

def kayoFieldLast {α : Type} (xs : List α) : KayoRes α :=
  match xs.getLast? with
  | none => .refused "missing-field"
  | some x => .ok x

def kayoListInit {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: xs => x :: kayoListInit xs

def kayoTemporalScan {α β : Type} (xs : List α) (chk : α → List α → α → KayoRes (Option β)) : KayoRes (Option β) :=
  let rec scanJ (s1 : α) (mid : List α) : List α → KayoRes (Option β)
    | [] => .ok none
    | s2 :: ys => do
      match (← chk s1 mid s2) with
      | some v => pure (some v)
      | none => scanJ s1 (mid ++ [s2]) ys
  let rec scanI : List α → KayoRes (Option β)
    | [] => .ok none
    | s1 :: rest => do
      match (← scanJ s1 [] rest) with
      | some v => pure (some v)
      | none => scanI rest
  scanI xs

def kayoTemporalScanEndpoints {α β : Type} (xs : List α) (chk : α → α → KayoRes (Option β)) :
    KayoRes (Option β) :=
  scanI xs
where
  scanJ (a : α) : List α → KayoRes (Option β)
    | [] => .ok none
    | b :: rest =>
      match chk a b with
      | .ok none => scanJ a rest
      | .ok (some v) => .ok (some v)
      | .refused code => .refused code
  scanI : List α → KayoRes (Option β)
    | [] => .ok none
    | a :: rest =>
      match scanJ a rest with
      | .ok none => scanI rest
      | .ok (some v) => .ok (some v)
      | .refused code => .refused code

theorem kayoTemporalScanEndpoints_eq {α β : Type} (xs : List α)
    (chk : α → α → KayoRes (Option β)) :
    kayoTemporalScanEndpoints xs chk = kayoTemporalScan xs (fun a _ b => chk a b) := by
  have h (a : α) (mid ys : List α) :
      kayoTemporalScanEndpoints.scanJ chk a ys =
        kayoTemporalScan.scanJ (fun a _ b => chk a b) a mid ys := by
    induction ys generalizing mid with
    | nil => rfl
    | cons b rest ih =>
      simp only [kayoTemporalScanEndpoints.scanJ, kayoTemporalScan.scanJ, Bind.bind]
      cases chk a b with
      | refused code => rfl
      | ok v =>
        cases v with
        | none => exact ih (mid ++ [b])
        | some v => rfl
  unfold kayoTemporalScanEndpoints kayoTemporalScan
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [kayoTemporalScanEndpoints.scanI, kayoTemporalScan.scanI, h a [], Bind.bind]
    cases kayoTemporalScan.scanJ (fun a _ b => chk a b) a [] rest with
    | refused code => rfl
    | ok v => cases v <;> simp [KayoRes.bind, Pure.pure, ih]

def kayoParseIntTok (s : String) : Option Int :=
  let rec goHex (acc : Nat) (seen : Bool) : List Char → Option Nat
    | [] => if seen then some acc else none
    | c :: rest =>
      if c == '_' then goHex acc seen rest
      else if c >= '0' && c <= '9' then goHex (acc * 16 + (c.toNat - '0'.toNat)) true rest
      else if c >= 'a' && c <= 'f' then goHex (acc * 16 + (10 + c.toNat - 'a'.toNat)) true rest
      else if c >= 'A' && c <= 'F' then goHex (acc * 16 + (10 + c.toNat - 'A'.toNat)) true rest
      else none
  let rec goDec (acc : Nat) (seen : Bool) : List Char → Option Nat
    | [] => if seen then some acc else none
    | c :: rest =>
      if c == '_' then goDec acc seen rest
      else if c.isDigit then goDec (acc * 10 + (c.toNat - '0'.toNat)) true rest
      else none
  let (neg, afterSign) := match s.toList with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  let mag := match afterSign with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => goHex 0 false rest
    | rest => goDec 0 false rest
  mag.map (fun n => if neg then Int.negOfNat n else Int.ofNat n)

def kayoStrStartsWith (a b : String) : Bool := a.startsWith b
def kayoStrEndsWith (a b : String) : Bool := a.endsWith b
def kayoStrStripPrefix (a b : String) : Option String :=
  if a.startsWith b then some (String.ofList (a.toList.drop b.toList.length)) else none
def kayoStrStripSuffix (a b : String) : Option String :=
  if a.endsWith b then some (String.ofList (a.toList.take (a.toList.length - b.toList.length))) else none
def kayoStrSlice (s : String) (startPos endPos : UInt64) : String :=
  let bs := s.toUTF8
  let a := min startPos.toNat bs.size
  let b := max a (min endPos.toNat bs.size)
  match String.fromUTF8? (bs.extract a b) with
  | some r => r
  | none => ""
def kayoStrByteAt (s : String) (idx : UInt64) : Option UInt8 :=
  let bs := s.toUTF8
  if h : idx.toNat < bs.size then some bs[idx.toNat] else none

def kayoStrByteAtFast (s : @& String) (idx : UInt64) : Option UInt8 :=
  let pos : String.Pos.Raw := ⟨idx.toNat⟩
  if h : pos < s.rawEndPos then some (s.getUTF8Byte pos h) else none

@[csimp] theorem kayoStrByteAt_eq_fast : kayoStrByteAt = kayoStrByteAtFast := rfl

def kayoStrUnescapeLit (s : String) : String :=
  let cs0 := s.toList
  let inner :=
    match cs0 with
    | '"' :: rest =>
      match rest.reverse with
      | '"' :: midRev => midRev.reverse
      | _ => cs0
    | _ => cs0
  let rec go : List Char → List Char
    | [] => []
    | '\\' :: 'n' :: rest => '\n' :: go rest
    | '\\' :: 'r' :: rest => '\r' :: go rest
    | '\\' :: 't' :: rest => '\t' :: go rest
    | '\\' :: '\\' :: rest => '\\' :: go rest
    | '\\' :: '"' :: rest => '"' :: go rest
    | ['\\'] => ['\\']
    | '\\' :: c :: rest => '\\' :: c :: go rest
    | c :: rest => c :: go rest
  String.ofList (go inner)

namespace KayoMap

variable {κ ν : Type} [BEq κ]

@[simp] theorem get_empty (k : κ) : (empty : KayoMap κ ν).get k = none := rfl

theorem contains_iff_isSome_get (m : KayoMap κ ν) (k : κ) :
    m.contains k ↔ (m.get k).isSome := by
  unfold contains get
  rw [List.any_eq_true, ← List.find?_isSome]
  cases m.entries.find? (fun p => p.1 == k) <;> rfl

@[simp] theorem get_remove_self (m : KayoMap κ ν) (k : κ) :
    (m.remove k).get k = none := by
  have h : (m.remove k).contains k = false := by
    simp [contains, remove]
  have hn := mt (contains_iff_isSome_get (m.remove k) k).mpr (by simp [h])
  simpa using hn

variable [LawfulBEq κ] [KayoKeyOrd κ]

@[simp] theorem get_insert_self (m : KayoMap κ ν) (k : κ) (v : ν) :
    (m.insert k v).get k = some v := by
  obtain ⟨xs⟩ := m
  simp only [insert, get]
  induction xs with
  | nil => simp [insert.go]
  | cons p xs ih =>
    obtain ⟨x, y⟩ := p
    by_cases e : k = x
    · subst x; simp [insert.go]
    · by_cases h : KayoKeyOrd.kLt k x <;> simp [insert.go, e, Ne.symm e, h, ih]

@[simp] theorem get_insert_ne (m : KayoMap κ ν) (k q : κ) (v : ν) (hne : k ≠ q) :
    (m.insert k v).get q = m.get q := by
  obtain ⟨xs⟩ := m
  simp only [insert, get]
  induction xs with
  | nil => simp [insert.go, hne]
  | cons p xs ih =>
    obtain ⟨x, y⟩ := p
    by_cases e : k = x
    · subst x; simp [insert.go, hne]
    · by_cases h : KayoKeyOrd.kLt k x
      · simp [insert.go, e, h, hne]
      · simp [insert.go, e, h]
        by_cases hx : x = q <;> simp [hx, ih]

omit [BEq κ] [LawfulBEq κ] [KayoKeyOrd κ] in
@[simp] theorem empty_wf [KayoKeyOrd κ] : (empty : KayoMap κ ν).WF := List.Pairwise.nil

omit [LawfulBEq κ] [KayoKeyOrd κ] in
theorem remove_wf [KayoKeyOrd κ] (m : KayoMap κ ν) (k : κ) (h : m.WF) : (m.remove k).WF :=
  h.filter _

end KayoMap

namespace KayoSet

variable {α : Type} [BEq α]

@[simp] theorem contains_empty (x : α) : empty.contains x = false := rfl

omit [BEq α] in
@[simp] theorem empty_wf [KayoKeyOrd α] : (empty : KayoSet α).WF := List.Pairwise.nil

@[simp] theorem contains_insert_self [LawfulBEq α] [KayoKeyOrd α] (s : KayoSet α) (x : α) :
    (s.insert x).contains x = true := by
  obtain ⟨xs⟩ := s
  simp only [contains, insert]
  induction xs with
  | nil => simp [insert.go]
  | cons y ys ih =>
    rw [insert.go]
    split
    · next h => simp [eq_of_beq h]
    · split <;> simp [ih]

end KayoSet

variable {α : Type}

theorem kayoListGet_eq (xs : List α) (i : UInt64) : kayoListGet xs i = xs[i.toNat]? := rfl

theorem kayoListDrop_eq (xs : List α) (n : UInt64) : kayoListDrop xs n = xs.drop n.toNat := rfl
theorem kayoListTake_eq (xs : List α) (n : UInt64) : kayoListTake xs n = xs.take n.toNat := rfl
@[simp] theorem list_kConcat (xs ys : List α) : KayoConcat.kConcat xs ys = xs ++ ys := rfl

@[simp] theorem kayoListFirst_cons (x : α) (xs : List α) : kayoListFirst (x :: xs) = .ok x := rfl

@[simp] theorem kayoListLast_singleton (x : α) : kayoListLast [x] = .ok x := rfl

theorem kayoListLast_cons_cons (x y : α) (xs : List α) :
    kayoListLast (x :: y :: xs) = kayoListLast (y :: xs) := rfl

theorem kayoListLast_append_singleton (xs : List α) (x : α) :
    kayoListLast (xs ++ [x]) = .ok x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      show kayoListLast (y :: z :: (zs ++ [x])) = .ok x
      rw [kayoListLast_cons_cons]
      exact ih

end KayoSpec
