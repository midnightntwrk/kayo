import KoreLean.Logic
import KayoPrelude

namespace KayoBridge
open KoreLean

class ToKore (α : Type) where
  toKore : α → Pat

export ToKore (toKore)

def sortVal : KSort := .app "SortVal" []
def sortCfg : KSort := .app "SortMCfg" []

def ctor (symbol : String) (args : List Pat) : Pat := .app ⟨symbol, []⟩ args

def intDV (i : Int) : Pat := .dv (.app "SortInt" []) (toString i)
def strDV (s : String) : Pat :=
  .dv (.app "SortString" []) (String.ofList (s.toUTF8.data.toList.map Char.ofUInt8))

def valInt (width : Nat) (i : Int) := ctor "LblVInt" [intDV width, intDV i]
def valU256 (n : Nat) := ctor "LblVU256" [intDV n]
def valF32 (bits : Nat) := ctor "LblVF32" [intDV bits]
def valF64 (bits : Nat) := ctor "LblVF64" [intDV bits]
def valBool (b : Bool) := ctor "LblVBool" [.dv (.app "SortBool" []) (toString b)]
def valStr (s : String) := ctor "LblVStr" [strDV s]
def valUnit := ctor "LblVUnit" []
def valTuple (a b : Pat) := ctor "LblVTuple" [a, b]
def optSome (a : Pat) := ctor "LblVSome" [a]
def optNone := ctor "LblVNone" []
def resOk (a : Pat) := ctor "LblVOk" [a]
def resErr (e : Pat) := ctor "LblVErr" [e]
def listNil := ctor "LblLNil" []
def listCons (a tail : Pat) := ctor "LblLCons" [a, tail]
def valList (xs : Pat) := ctor "LblVList" [xs]
def fieldNil := ctor "LblFNil" []
def fieldCons (k : String) (v tail : Pat) := ctor "LblFCons" [strDV k, v, tail]
def valStruct (name : String) (fields : Pat) := ctor "LblVStruct" [strDV name, fields]
def valCtor (owner variant : String) (args : Pat) :=
  ctor "LblVCtor" [strDV owner, strDV variant, args]
def valCtorS (owner variant : String) (fields : Pat) :=
  ctor "LblVCtorS" [strDV owner, strDV variant, fields]
def valStep (machine : String) (tapes state event : Pat) :=
  ctor "LblVStep" [strDV machine, tapes, state, event]
def hooksNil := ctor "LblHNil" []
def cfg (machine : String) (tapes state hooks : Pat) :=
  ctor "LblMCfg" [strDV machine, tapes, state, hooks]

instance : ToKore Int := ⟨valInt 6⟩
instance : ToKore Nat := ⟨fun n => valInt 6 n⟩
instance : ToKore UInt8 := ⟨fun n => valInt 0 n.toNat⟩
instance : ToKore UInt16 := ⟨fun n => valInt 1 n.toNat⟩
instance : ToKore UInt32 := ⟨fun n => valInt 2 n.toNat⟩
instance : ToKore UInt64 := ⟨fun n => valInt 3 n.toNat⟩
instance : ToKore Int64 := ⟨fun n => valInt 4 n.toInt⟩
instance : ToKore KayoSpec.KayoU256 := ⟨fun n => valU256 n.val⟩
instance : ToKore KayoSpec.KayoF32 := ⟨fun x => valF32 x.bits.toNat⟩
instance : ToKore KayoSpec.KayoF64 := ⟨fun x => valF64 x.bits.toNat⟩
instance : ToKore Bool := ⟨valBool⟩
instance : ToKore String := ⟨valStr⟩
instance : ToKore Unit := ⟨fun _ => valUnit⟩

variable {α β : Type}

def encodeOption (f : α → Pat) : Option α → Pat
  | none => optNone
  | some a => optSome (f a)

def encodeExcept (f : α → Pat) (g : β → Pat) : Except β α → Pat
  | .ok a => resOk (f a)
  | .error e => resErr (g e)

def encodeList (f : α → Pat) : List α → Pat
  | [] => listNil
  | a :: l => listCons (f a) (encodeList f l)

private def encodeListFast (f : α → Pat) (l : List α) : Pat :=
  l.reverse.foldl (fun acc a => listCons (f a) acc) listNil

@[csimp] theorem encodeList_eq_fast : @encodeList = @encodeListFast := by
  funext α f l
  unfold encodeListFast
  rw [← List.foldr_eq_foldl_reverse]
  induction l with
  | nil => rfl
  | cons a l ih => rw [encodeList, List.foldr_cons, ih]

def encodePair (f : α → Pat) (g : β → Pat) (p : α × β) := valTuple (f p.1) (g p.2)

variable [ToKore α] [ToKore β]

instance : ToKore (Option α) := ⟨encodeOption toKore⟩
instance : ToKore (Except β α) := ⟨encodeExcept toKore toKore⟩
instance : ToKore (List α) := ⟨fun l => valList (encodeList toKore l)⟩
instance : ToKore (α × β) := ⟨encodePair toKore toKore⟩

class Faithful (α : Type) [ToKore α] : Prop where
  injective : Function.Injective (toKore (α := α))

theorem toKore_inj [Faithful α] {a b : α} (h : toKore a = toKore b) : a = b :=
  Faithful.injective h

@[simp] theorem toKore_inj_iff [Faithful α] {a b : α} : toKore a = toKore b ↔ a = b :=
  ⟨toKore_inj, congrArg toKore⟩

theorem ctor_inj {f g : String} {xs ys : List Pat} :
    ctor f xs = ctor g ys ↔ f = g ∧ xs = ys := by simp [ctor]

theorem cfg_inj {m : String} {t s h t' s' h' : Pat} :
    cfg m t s h = cfg m t' s' h' ↔ t = t' ∧ s = s' ∧ h = h' := by
  simp [cfg, ctor_inj]

@[simp] theorem intDV_inj {a b : Int} : intDV a = intDV b ↔ a = b := by
  simp [intDV, Int.toString_eq_repr]

@[simp] theorem valInt_inj {w : Nat} {a b : Int} : valInt w a = valInt w b ↔ a = b := by
  simp [valInt, ctor_inj]

instance : Faithful Int where
  injective := fun {_ _} h => valInt_inj.mp h

instance : Faithful Nat where
  injective := fun {_ _} h => Int.ofNat.inj (valInt_inj.mp h)

instance : Faithful UInt8 where
  injective := fun {_ _} h => UInt8.toNat_inj.mp (Int.ofNat.inj (valInt_inj.mp h))
instance : Faithful UInt16 where
  injective := fun {_ _} h => UInt16.toNat_inj.mp (Int.ofNat.inj (valInt_inj.mp h))
instance : Faithful UInt32 where
  injective := fun {_ _} h => UInt32.toNat_inj.mp (Int.ofNat.inj (valInt_inj.mp h))
instance : Faithful UInt64 where
  injective := fun {_ _} h => UInt64.toNat_inj.mp (Int.ofNat.inj (valInt_inj.mp h))
instance : Faithful Int64 where
  injective := fun {a b} h => by
    have hi : a.toInt = b.toInt := valInt_inj.mp h
    exact Int64.toInt_inj.mp hi
instance : Faithful KayoSpec.KayoU256 where
  injective := by
    intro a b h
    change valU256 a.val = valU256 b.val at h
    simp [valU256, ctor_inj] at h
    exact KayoSpec.KayoU256.eq_of_val_eq (Int.ofNat.inj h)

instance : Faithful KayoSpec.KayoF32 where
  injective := by
    intro a b h
    change valF32 a.bits.toNat = valF32 b.bits.toNat at h
    simp [valF32, ctor_inj] at h
    exact KayoSpec.KayoF32.ext (BitVec.eq_of_toNat_eq (Int.ofNat.inj h))

instance : Faithful KayoSpec.KayoF64 where
  injective := by
    intro a b h
    change valF64 a.bits.toNat = valF64 b.bits.toNat at h
    simp [valF64, ctor_inj] at h
    exact KayoSpec.KayoF64.ext (BitVec.eq_of_toNat_eq (Int.ofNat.inj h))

instance : Faithful Bool where
  injective := by
    intro a b
    cases a <;> cases b <;> decide

instance : Faithful String where
  injective := by
    intro a b h
    change valStr a = valStr b at h
    simp only [valStr, ctor_inj, strDV, Pat.dv.injEq, List.cons.injEq,
      String.ofList_inj, and_true, true_and] at h
    have inv : Char.toUInt8 ∘ Char.ofUInt8 = id := by
      funext x
      simp [Char.ofUInt8, Char.toUInt8]
    apply String.toByteArray_inj.mp
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simpa only [List.map_map, inv, List.map_id, String.toUTF8] using congrArg (List.map Char.toUInt8) h

instance : Faithful Unit where
  injective := fun {_ _} _ => rfl

variable [Faithful α] [Faithful β]

instance : Faithful (Option α) where
  injective := by
    intro a b
    cases a <;> cases b <;> simp [toKore, encodeOption, optSome, optNone, ctor_inj]

instance : Faithful (Except β α) where
  injective := by
    intro a b
    cases a <;> cases b <;> simp [toKore, encodeExcept, resOk, resErr, ctor_inj]

instance : Faithful (List α) where
  injective := by
    intro a b
    change valList (encodeList toKore a) = valList (encodeList toKore b) → a = b
    simp only [valList, ctor_inj, List.cons.injEq, true_and, and_true]
    induction a generalizing b with
    | nil => cases b <;> simp [encodeList, listNil, listCons, ctor_inj]
    | cons a l ih =>
      cases b <;> simp [encodeList, listNil, listCons, ctor_inj]
      exact fun h e => ⟨h, ih e⟩

instance : Faithful (α × β) where
  injective := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp [toKore, encodePair, valTuple, ctor_inj]

theorem strDV_inj {s t : String} : strDV s = strDV t ↔ s = t :=
  ⟨fun h => toKore_inj (α := String) (congrArg (fun p => ctor "LblVStr" [p]) h), congrArg _⟩

theorem field_inj {name : String} {x y xs ys : Pat} :
    fieldCons name x xs = fieldCons name y ys ↔ x = y ∧ xs = ys := by
  simp [fieldCons, ctor_inj]

theorem valList_inj {xs ys : List α} :
    valList (encodeList toKore xs) = valList (encodeList toKore ys) ↔ xs = ys :=
  toKore_inj_iff (α := List α)

end KayoBridge
