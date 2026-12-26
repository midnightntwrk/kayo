module

@[expose] public section
namespace KayoPlausible

class ShrinkSearch {α : Type} (smaller : α → List α) where
  find? : {β : Type} → α → (α → Option β) → Option β
  correct : ∀ {β} x (f : α → Option β), find? x f = (smaller x).findSome? f

instance (priority := low) {α : Type} (smaller : α → List α) : ShrinkSearch smaller where
  find? x f := (smaller x).findSome? f
  correct _ _ := rfl

class Shrinkable (α : Type) where
  shrink : α → List α
  [search : ShrinkSearch shrink]

instance {α : Type} [s : Shrinkable α] : ShrinkSearch (@Shrinkable.shrink α s) := s.search
export Shrinkable (shrink)

variable {α β : Type}

instance : Shrinkable Bool := ⟨fun b => if b then [false] else []⟩

def shrinkNat (n : Nat) : List Nat :=
  if n == 0 then [] else
    (List.range (n.log2 + 1)).map fun i => n - (n >>> i)

instance : Shrinkable Nat := ⟨shrinkNat⟩

instance : Shrinkable Int where
  shrink n :=
    let smaller := (shrinkNat n.natAbs).map Int.ofNat
    if n < 0 then (-n) :: smaller.map (-·) else smaller

instance : Shrinkable UInt8 := ⟨fun x => (shrinkNat x.toNat).map UInt8.ofNat⟩
instance : Shrinkable UInt16 := ⟨fun x => (shrinkNat x.toNat).map UInt16.ofNat⟩
instance : Shrinkable UInt32 := ⟨fun x => (shrinkNat x.toNat).map UInt32.ofNat⟩
instance : Shrinkable UInt64 := ⟨fun x => (shrinkNat x.toNat).map UInt64.ofNat⟩
instance : Shrinkable Int64 where
  shrink x :=
    let candidates := shrink x.toInt
    (if x == Int64.minValue then candidates.drop 1 else candidates).map Int64.ofInt

example : Int64.minValue ∉ shrink Int64.minValue := by decide +kernel

instance : Shrinkable Char := ⟨fun x => (shrinkNat x.toNat).map Char.ofNat⟩

def shrinkFind? [s : Shrinkable α] (x : α) (f : α → Option β) : Option β :=
  s.search.find? x f

theorem shrinkFind?_eq [s : Shrinkable α] (x : α) (f : α → Option β) :
    shrinkFind? x f = (shrink x).findSome? f := s.search.correct x f

private theorem findSome_cons (f : α → Option β) (x : α) (xs : List α) :
    (x :: xs).findSome? f = (f x).or (xs.findSome? f) := by
  rw [List.findSome?_cons]
  cases f x <;> rfl

instance [Shrinkable α] : Shrinkable (Option α) where
  shrink
    | none => []
    | some x => none :: (shrink x).map some
  search := {
    find? := fun o f => match o with
      | none => none
      | some x => (f none).orElse fun _ => shrinkFind? x (f ∘ some)
    correct := by
      intro γ o f
      cases o <;> simp only [findSome_cons, List.findSome?_map, Option.orElse_eq_or,
        shrinkFind?_eq, List.findSome?_nil]
  }

instance [Shrinkable α] [Shrinkable β] : Shrinkable (Except α β) where
  shrink
    | .error e => (shrink e).map .error
    | .ok x => (shrink x).map .ok
  search := {
    find? := fun e f => match e with
      | .error x => shrinkFind? x (f ∘ Except.error)
      | .ok x => shrinkFind? x (f ∘ Except.ok)
    correct := by
      intro γ e f
      cases e <;> simp only [List.findSome?_map, shrinkFind?_eq]
  }

instance [Shrinkable α] [Shrinkable β] : Shrinkable (α × β) where
  shrink p := (shrink p.1).map (·, p.2) ++ (shrink p.2).map (p.1, ·)
  search := {
    find? := fun p f =>
      (shrinkFind? p.1 fun a => f (a, p.2)).orElse fun _ =>
      shrinkFind? p.2 fun b => f (p.1, b)
    correct := by
      intro γ p f
      simp only [List.findSome?_map, List.findSome?_append, Option.orElse_eq_or,
        shrinkFind?_eq, Function.comp_def]
  }

def shrinkElements [Shrinkable α] : List α → List (List α)
  | [] => []
  | x :: xs => xs :: ((shrink x).map (· :: xs) ++ (shrinkElements xs).map (x :: ·))

def scanElements [Shrinkable α] (f : List α → Option β) :
    List α → List α → Option β
  | [], _ => none
  | x :: xs, rev =>
    match f (rev.reverseAux xs) with
    | some b => some b
    | none =>
      match shrinkFind? x fun y => f (rev.reverseAux (y :: xs)) with
      | some b => some b
      | none => scanElements f xs (x :: rev)

private theorem scanElements_eq [Shrinkable α] (f : List α → Option β) (xs rev : List α) :
    scanElements f xs rev =
      (shrinkElements xs).findSome? (fun ys => f (rev.reverse ++ ys)) := by
  induction xs generalizing rev with
  | nil => rfl
  | cons x xs ih =>
    simp only [scanElements, shrinkElements, List.findSome?_cons, List.findSome?_append,
      List.findSome?_map, Function.comp_def, shrinkFind?_eq, ih,
      List.reverseAux_eq, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    cases (shrink x).findSome? (fun y => f (rev.reverse ++ y :: xs)) <;> rfl

instance [Shrinkable α] : Shrinkable (List α) where
  shrink xs := if xs.length < 2 then shrinkElements xs else
    let (left, right) := xs.splitAt (xs.length / 2)
    [] :: left :: right :: shrinkElements xs
  search := {
    find? := fun xs f =>
      if xs.length < 2 then scanElements f xs [] else
      (f []).orElse fun _ =>
      let (left, right) := xs.splitAt (xs.length / 2)
      (f left).orElse fun _ => (f right).orElse fun _ => scanElements f xs []
    correct := by
      intro β xs f
      simp only [scanElements_eq, List.reverse_nil, List.nil_append]
      split
      · rfl
      · simp only [findSome_cons, Option.orElse_eq_or]
  }

instance : Shrinkable String where
  shrink s := (shrink s.toList).map String.ofList
  search := {
    find? := fun s f => shrinkFind? s.toList (f ∘ String.ofList)
    correct := by
      intro β s f
      rw [shrinkFind?_eq, List.findSome?_map]
  }

end KayoPlausible
