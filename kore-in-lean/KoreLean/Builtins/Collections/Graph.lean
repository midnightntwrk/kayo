import KoreLean.Builtins.Collections.Roles
import KoreLean.Semantics.Applications
import KoreLean.Proofs.SortIdentity

/-! The same finite presentation works for all three collection sorts.
    List and set entries use the item as both projections. For maps they
    are the key and value. Repetition is tested on model elements. -/

namespace KoreLean.Builtin.Collections

abbrev Rows (α : Type) := List (α × α)

def Valid {α : Type} (k : Kind) (xs : Rows α) : Prop :=
  k = .list ∨ (xs.map Prod.fst).Nodup

def Ready {α : Type} (k : Kind) (ok : α → Prop) (xs : Rows α) : Prop :=
  ∀ x ∈ xs, ok x.1 ∧ ok x.2 ∧ (k ≠ .map → x.1 = x.2)

def liftRows {α β : Type} (f : α → β) (xs : Rows α) : Rows β :=
  xs.map (fun p => (f p.1, f p.2))

theorem Valid.parts {α : Type} {k : Kind} {xs ys : Rows α} (v : Valid k (xs ++ ys)) :
    Valid k xs ∧ Valid k ys := by
  rcases v with list | distinct
  · exact ⟨Or.inl list, Or.inl list⟩
  · rw [List.map_append] at distinct
    exact ⟨Or.inr (List.Nodup.sublist (List.sublist_append_left _ _) distinct),
      Or.inr (List.Nodup.sublist (List.sublist_append_right _ _) distinct)⟩

/-- t34, t35, t36. Ordered lists preserve order. The model can identify
    different enumerations of a set or map. No operation graph requires a
    value for an input consisting of repeated keys. -/
structure Algebra (M : Model) (k : Kind) (r : Roles) where
  pack : Rows M.Val → M.Val
  /-- The order of distinct bindings is unobservable for sets and maps. -/
  permute : k ≠ .list → ∀ xs ys, Ready k (M.carrier item) xs → Valid k xs →
    xs.Perm ys → pack xs = pack ys
  unit : ∀ z, M.rel r.unit [] z ↔ pack [] = z
  single : k ≠ .map → ∀ a, M.carrier item a →
    ∀ z, M.rel r.elem [a] z ↔ pack [(a,a)] = z
  binding : k = .map → ∀ a b, M.carrier item a → M.carrier item b →
    ∀ z, M.rel r.elem [a,b] z ↔ pack [(a,b)] = z
  join : ∀ xs ys, Ready k (M.carrier item) xs → Ready k (M.carrier item) ys →
    Valid k xs → Valid k ys →
    ∀ z, M.rel r.concat [pack xs, pack ys] z ↔ Valid k (xs ++ ys) ∧ pack (xs ++ ys) = z
  /-- t34 (2)(a). Every element of the sort is a finite collection. -/
  generated : ∀ z, M.carrier r.sort z →
    ∃ xs, Ready k (M.carrier item) xs ∧ Valid k xs ∧ pack xs = z
  /-- t34 (2)(c). Different collections are different elements. -/
  faithful : ∀ xs ys, Ready k (M.carrier item) xs → Valid k xs →
    Ready k (M.carrier item) ys → Valid k ys → pack xs = pack ys →
    xs.Perm ys ∧ (k = .list → xs = ys)

namespace Meet

/-- A collection sort with its element sorts. A list or set uses the key
    sort for its items. -/
structure Shape where
  kind : Kind
  roles : Roles
  key : KSort
  val : KSort

def Shape.elemArgs (f : Shape) : List KSort := if f.kind = .map then [f.key, f.val] else [f.key]

def Entry (M : Model) (f : Shape) (e : M.Val × M.Val) : Prop :=
  M.carrier f.key e.1 ∧ (if f.kind = .map then M.carrier f.val e.2 else e.1 = e.2)

def Good (M : Model) (f : Shape) (xs : Rows M.Val) : Prop :=
  (∀ e ∈ xs, Entry M f e) ∧ Valid f.kind xs

structure Spec (M : Model) (f : Shape) where
  pack : Rows M.Val → M.Val
  permute : f.kind ≠ .list → ∀ xs ys, Good M f xs → xs.Perm ys → pack xs = pack ys
  unit : ∀ z, M.rel f.roles.unit [] z ↔ pack [] = z
  single : f.kind ≠ .map → ∀ a, M.carrier f.key a →
    ∀ z, M.rel f.roles.elem [a] z ↔ pack [(a,a)] = z
  binding : f.kind = .map → ∀ a b, M.carrier f.key a → M.carrier f.val b →
    ∀ z, M.rel f.roles.elem [a,b] z ↔ pack [(a,b)] = z
  join : ∀ xs ys, Good M f xs → Good M f ys →
    ∀ z, M.rel f.roles.concat [pack xs, pack ys] z ↔
      Valid f.kind (xs ++ ys) ∧ pack (xs ++ ys) = z
  /-- t34 (2)(a). -/
  generated : ∀ z, M.carrier f.roles.sort z → ∃ xs, Good M f xs ∧ pack xs = z
  /-- t34 (2)(c). -/
  faithful : ∀ xs ys, Good M f xs → Good M f ys → pack xs = pack ys →
    xs.Perm ys ∧ (f.kind = .list → xs = ys)

end Meet

structure KeyIndex (cmp : Pat → Pat → Option Bool) where
  key : Pat → Option String
  apart : ∀ p q x y, key p = some x → key q = some y → x ≠ y → cmp p q = some false

abbrev Indexer (cmp : Pat → Pat → Option Bool) := Pat → Option (KeyIndex cmp)

/-- A reader can be extended with proofs for a user's own KItem terms.
    It need not decide whether two arbitrary terms represent the same item. -/
structure Reader where
  accept : Signature → Readings → Pat → Bool
  compare : Signature → Readings → Pat → Pat → Option Bool
  spec : Signature → Choice → Theory
  index : ∀ sig rs, Indexer (compare sig rs) := fun _ _ _ => none

structure Items (M : Model) (ρ : Valuation M) (accept : Pat → Bool)
    (compare : Pat → Pat → Option Bool) where
  value : Pat → M.Val
  typed : ∀ p, accept p = true → M.carrier item (value p)
  exactValue : ∀ p, accept p = true → ∀ z, M.denotes ρ p z ↔ value p = z
  reflects : ∀ p q, accept p = true → accept q = true →
    ∀ b, compare p q = some b → (b = true ↔ value p = value q)

def Reader.Sound (reader : Reader) : Prop :=
  ∀ sig rs choice, ExtendsReadings choice rs →
  ∀ M, M.Sorted sig → reader.spec sig choice M →
  ∀ ρ : Valuation M, ρ.Sorted sig KSort.var →
    Nonempty (Items M ρ (reader.accept sig rs) (reader.compare sig rs))

variable {M : Model} {ρ : Valuation M} {k : Kind} {r : Roles}
  {accept : Pat → Bool} {compare : Pat → Pat → Option Bool}

theorem Items.ready (a : Items M ρ accept compare) {xs : Rows Pat}
    (ok : Ready k (fun p => accept p = true) xs) :
    Ready k (M.carrier item) (liftRows a.value xs) := by
  intro x hx
  unfold liftRows at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  obtain ⟨left, right, same⟩ := ok p hp
  exact ⟨a.typed _ left, a.typed _ right, fun h => congrArg a.value (same h)⟩

def Represents (A : Algebra M k r) (ρ : Valuation M) (p : Pat) (xs : Rows M.Val) : Prop :=
  ∀ z, M.denotes ρ p z ↔ Valid k xs ∧ A.pack xs = z

theorem Represents.concat {A : Algebra M k r} {p q : Pat} {xs ys : Rows M.Val}
    (left : Represents A ρ p xs) (right : Represents A ρ q ys)
    (tx : Ready k (M.carrier item) xs) (ty : Ready k (M.carrier item) ys) :
    Represents A ρ (.app r.concat [p, q]) (xs ++ ys) := by
  intro z
  rw [Model.denotes, Model.app_binary, Head.subst_id]
  constructor
  · rintro ⟨x, y, hx, hy, rel⟩
    obtain ⟨vx, px⟩ := (left x).mp hx
    obtain ⟨vy, py⟩ := (right y).mp hy
    rw [← px, ← py] at rel
    exact (A.join xs ys tx ty vx vy z).mp rel
  · intro h
    obtain ⟨vx, vy⟩ := h.1.parts
    exact ⟨A.pack xs, A.pack ys, (left _).mpr ⟨vx, rfl⟩, (right _).mpr ⟨vy, rfl⟩,
      (A.join xs ys tx ty vx vy z).mpr h⟩

end KoreLean.Builtin.Collections
