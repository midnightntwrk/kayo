import KoreLean.Builtins.Collections.Search
import KoreLean.Builtins.MInt.Tokens
import KoreLean.Builtins.Collections.Readers
import KoreLean.Theory.CellShape

namespace KoreLean.Builtin.Collections

def offRange : Point := ⟨"list-off-range", "kk:t356-list-off-range"⟩

def wordRange : Point := ⟨"list-mint-variants-off-range", "kk:t456-list-mint-variants-off-range"⟩

def WordAbsent (c : Choice) : Prop :=
  c wordRange.key = "unsigned-index-else-none" ∨ c wordRange.key = "no-value"

def absentWord (rs : Readings) : Bool :=
  rs.contains (wordRange.key, "unsigned-index-else-none") || rs.contains (wordRange.key, "no-value")

theorem absentWord_sound {rs : Readings} {c : Choice} (ext : ExtendsReadings c rs)
    (ok : absentWord rs = true) : WordAbsent c := by
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact .inl (ext _ _ (List.contains_iff_mem.mp h))
  · exact .inr (ext _ _ (List.contains_iff_mem.mp h))

def Kind.sizeKey : Kind → String
  | .list => "LIST.size"
  | .set => "SET.size"
  | .map => "MAP.size"

def Kind.memberKey : Kind → String
  | .list => "LIST.in"
  | .set => "SET.in"
  | .map => "MAP.in_keys"

/-- t791 counts negative indices from the end. Keep the sign check
    before conversion so a negative residual cannot alias index zero. -/
def position {α : Type} (xs : Rows α) (i : Int) : Option (α × α) :=
  let j := if i < 0 then Int.ofNat xs.length + i else i
  if j < 0 then none else xs[j.toNat]?

theorem position_lift {α β : Type} (f : α → β) (xs : Rows α) (i : Int) :
    position (liftRows f xs) i = (position xs i).map (fun e => (f e.1,f e.2)) := by
  by_cases neg : (if i < 0 then Int.ofNat xs.length + i else i) < 0 <;>
    simp only [position, liftRows, List.length_map, neg, ite_true, ite_false,
      List.getElem?_map, Option.map_none]

def Value (M : Model) (ρ : Valuation M) (p : Pat) (v : M.Val) : Prop :=
  ∀ z, M.denotes ρ p z ↔ v = z

def Usable (M : Model) (k : Kind) (xs : Rows M.Val) : Prop :=
  Ready k (M.carrier item) xs ∧ Valid k xs

/-- Model laws at the declared library profiles only. Every operation
    observes finite sequences of model items, with equality in the model.
    No ordering hypothesis on sets or maps appears in the graphs. -/
structure Operations (sig : Signature) (c : Choice) (M : Model) (k : Kind) (r : Roles)
    extends Algebra M k r where
  /-- c1341, t456. The output sort alone fixes the unsigned width. -/
  sizeWord : k = .list → ∀ h s, Named sig h [r.sort] s "LIST.sizeMInt" →
    ∀ w, MInt.Width sig c s w → ∃ rep : Representation (MInt.words w c) M s,
      ∀ xs, Usable M k xs → ∀ x : BitVec w, x.toNat = xs.length →
        ∀ z, M.rel h [pack xs] z ↔ rep.encode x = z
  sizeOverflow : k = .list → ∀ h s, Named sig h [r.sort] s "LIST.sizeMInt" →
    ∀ w, MInt.Width sig c s w → WordAbsent c → ∀ xs, Usable M k xs →
      2^w ≤ xs.length → ∀ z, ¬ M.rel h [pack xs] z
  size : ∀ h s, Named sig h [r.sort] s k.sizeKey → domainName? sig s = some integers.hook →
    ∀ (ri : Representation integers M s) xs, Usable M k xs →
    ∀ z, M.rel h [pack xs] z ↔ ri.encode (Int.ofNat xs.length) = z
  member : ∀ h s, Named sig h [item,r.sort] s k.memberKey →
    domainName? sig s = some booleans.hook →
    ∀ (rb : Representation booleans M s) xs, Usable M k xs →
    ∀ x, M.carrier item x → ∀ b : Bool, (b = true ↔ x ∈ xs.map Prod.fst) →
    ∀ z, M.rel h [x,pack xs] z ↔ rb.encode b = z
  lookup : k = .map → ∀ h, Named sig h [r.sort,item] item "MAP.lookup" →
    ∀ xs, Usable M k xs → ∀ x y, (x,y) ∈ xs →
    ∀ z, M.rel h [pack xs,x] z ↔ y = z
  missing : k = .map → ∀ h, Named sig h [r.sort,item] item "MAP.lookup" →
    ∀ xs, Usable M k xs → ∀ x, M.carrier item x → x ∉ xs.map Prod.fst →
    ∀ z, ¬ M.rel h [pack xs,x] z
  get : k = .list → ∀ h s, Named sig h [r.sort,s] item "LIST.get" →
    domainName? sig s = some integers.hook →
    ∀ (ri : Representation integers M s) xs, Usable M k xs →
    ∀ i a, position xs i = some a →
    ∀ z, M.rel h [pack xs,ri.encode i] z ↔ a.1 = z
  outOfBounds : k = .list → c offRange.key = "no-value" →
    ∀ h s, Named sig h [r.sort,s] item "LIST.get" → domainName? sig s = some integers.hook →
    ∀ (ri : Representation integers M s) xs, Usable M k xs →
    ∀ i, position xs i = none →
    ∀ z, ¬ M.rel h [pack xs,ri.encode i] z

/-- t207. The concatenation of two Set cell collections at a shared instance. -/
def declaredSort : Point := ⟨"hook-at-declared-sort", "kk:t207-hook-result-sort"⟩

def sortDecls (sig : Signature) : List SortDecl :=
  sig.sentences.filterMap fun
    | .sortDecl d => some d
    | _ => none

/-- t405 (5), t39. The element of a cell collection is declared at cell
    sorts. A Map carries its hooks at every reading, and a Set under the
    reading of t207 that carries the library's. -/
structure Cell (sig : Signature) (c : Choice) (f : Meet.Shape) (mode : String) : Prop where
  kind : f.kind = .map ∨ (f.kind = .set ∧ f.val = f.key ∧ c declaredSort.key = mode)
  scope : CellCollection.Scoped (sortDecls sig) sig.declarations f.val f.roles.sort
  elem : Named sig f.roles.elem f.elemArgs f.roles.sort (f.kind.tag ++ ".element")

/-- Under dedup lists present finite sets modulo membership, including repeated instances. -/
structure Union (M : Model) (r : Roles) (key : KSort) where
  pack : List M.Val → M.Val
  unit : ∀ z, M.rel r.unit [] z ↔ pack [] = z
  single : ∀ x, M.carrier key x → ∀ z, M.rel r.elem [x] z ↔ pack [x] = z
  generated : ∀ v, M.carrier r.sort v → ∃ xs, (∀ x ∈ xs, M.carrier key x) ∧ pack xs = v
  exactSet : ∀ xs ys, (∀ x ∈ xs, M.carrier key x) → (∀ y ∈ ys, M.carrier key y) →
    (pack xs = pack ys ↔ ∀ x, x ∈ xs ↔ x ∈ ys)
  join : ∀ xs ys, (∀ x ∈ xs, M.carrier key x) → (∀ y ∈ ys, M.carrier key y) →
    ∀ z, M.rel r.concat [pack xs,pack ys] z ↔ pack (xs ++ ys) = z

theorem Union.idempotent {M : Model} {r : Roles} {key : KSort}
    (g : Union M r key) {v : M.Val} (typed : M.carrier r.sort v) (z : M.Val) :
    M.rel r.concat [v,v] z ↔ v = z := by
  obtain ⟨xs, good, rfl⟩ := g.generated _ typed
  rw [g.join _ _ good good, (g.exactSet (xs ++ xs) xs
    (fun x hx => (List.mem_append.mp hx).elim (good x) (good x)) good).mpr (by simp)]

/-- A library collection has every operation graph. A cell collection has
    the values of its unit, element and concatenation alone. -/
structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  index : HookIndex sig
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  library : ∀ k r, Known sig k r →
    (Named sig r.elem k.args r.sort (k.tag ++ ".element") → Nonempty (Operations sig c M k r)) ∧
    (∀ key val, Cell sig c ⟨k, r, key, val⟩ "hook-carries" →
      Nonempty (Meet.Spec M ⟨k, r, key, val⟩)) ∧
    (∀ key val, k = .set → Cell sig c ⟨k, r, key, val⟩ "dedup" → Nonempty (Union M r key))
  /-- t504 on singleton lists with a t207 writer. Each integer domain
      names the same integers by its own representation (t405). -/
  singletonImage : ∀ t, domainName? sig t = some "SET.Set" →
    ∀ l, domainName? sig l = some "LIST.List" →
    ∀ s, domainName? sig s = some integers.hook → domainName? sig item = some integers.hook →
    c declaredSort.key = "hook-carries" →
    ∀ e h g, Named sig e [item] l "LIST.element" → Named sig h [l] t "SET.list2set" →
    Named sig g [s] t "SET.element" →
    ∀ (ri : Representation integers M item) (rs : Representation integers M s) (n : Int),
    ∃ a b, (∀ z, M.rel e [ri.encode n] z ↔ a = z) ∧
      (∀ z, M.rel h [a] z ↔ b = z) ∧ (∀ z, M.rel g [rs.encode n] z ↔ b = z)

theorem Laws.ops {sig : Signature} {c : Choice} {M : Model} (laws : Laws sig c M)
    {k : Kind} {s : KSort} {r : Roles} (role : roles? sig k s = some r) :
    Nonempty (Operations sig c M k r) :=
  (laws.library k r (roles_sound role).1).1 (roles_item role)

variable {sig : Signature} {c : Call} {M : Model} {ρ : Valuation M}

theorem named_for (checked : CheckedCall sig c) {ts : List KSort} {s : KSort} {key : String}
    (ht : c.op.args = ts) (hs : c.op.result = s) (hk : c.key = key) :
    Named sig c.op.head ts s key := by
  obtain ⟨decl, present, attr⟩ := checked.symbol
  rw [← ht, ← hs, ← hk]
  exact ⟨decl, present, attr⟩

theorem Value.unary {p : Pat} {x : M.Val} (px : Value M ρ p x) (h : Head) (z : M.Val) :
    M.denotes ρ (.app h [p]) z ↔ M.rel h [x] z := by
  rw [Model.denotes, Model.app_unary, Head.subst_id]
  constructor
  · rintro ⟨u, hu, rel⟩
    rw [← (px u).mp hu] at rel
    exact rel
  · exact fun rel => ⟨x, (px x).mpr rfl, rel⟩

theorem Value.binary {p q : Pat} {x y : M.Val} (px : Value M ρ p x) (qy : Value M ρ q y)
    (h : Head) (z : M.Val) :
    M.denotes ρ (.app h [p,q]) z ↔ M.rel h [x,y] z := by
  rw [Model.denotes, Model.app_binary, Head.subst_id]
  constructor
  · rintro ⟨u, v, hu, hv, rel⟩
    rw [← (px u).mp hu, ← (qy v).mp hv] at rel
    exact rel
  · exact fun rel => ⟨x, y, (px x).mpr rfl, (qy y).mpr rfl, rel⟩

end KoreLean.Builtin.Collections
