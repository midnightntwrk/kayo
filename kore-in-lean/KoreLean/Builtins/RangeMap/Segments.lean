import KoreLean.Builtins.Collections.Declarations
import KoreLean.Builtins.RangeMap.Intervals
import KoreLean.Builtins.RangeMap.Keys

namespace KoreLean.Builtin.RangeMap

open Collections (item Roles Named)

/-- Choose one source sort per plugin. A second declaration of INT.Int
    does not license comparing keys across distinct injection paths. -/
def Key (sig : Signature) (s : KSort) (M : Model) (i : Int) (x : M.Val) : Prop :=
  Origin sig integers s ∧ ∃ ri : Representation integers M s,
    M.rel (injection s item).head [ri.encode i] x

def Good (M : Model) (xs : List (Span M.Val)) : Prop :=
  xs.Pairwise Span.apart ∧ ∀ x ∈ xs, x.lo < x.hi ∧ M.carrier item x.payload

def contiguous : Point :=
  ⟨"rangemap-contiguous-split-writing", "kk:t469-rangemap-element-choice-writings"⟩
def emptyUpdate : Point :=
  ⟨"rangemap-update-improper-range", "kk:t717-rangemap-update-improper-range"⟩
def emptyChoice : Point :=
  ⟨"rangemap-choice-empty", "kk:t469-rangemap-element-choice-writings"⟩
def choiceKind : Point :=
  ⟨"rangemap-choice-key-or-range", "kk:t469-rangemap-element-choice-writings"⟩
def adjacency : Point :=
  ⟨"rangemap-adjacent-keys-and-size", "kk:t736-rangemap-keys-size"⟩

/-- A range as the element of KItem that a Set or List of ranges holds. -/
def Boxed (M : Model) (x e : M.Val) : Prop := M.rel (injection rangeSort item).head [x] e

/-- Number of pairs at the t736 adjacency reading. -/
inductive Count {α : Type} (c : Choice) : List (Span α) → Nat → Prop
  | empty : Count c [] 0
  | one (x) : Count c [x] 1
  | apart (x y : Span α) : (x.hi ≠ y.lo ∧ y.hi ≠ x.lo) ∨ x.payload ≠ y.payload →
      Count c [x,y] 2
  | merged (x y : Span α) : (x.hi = y.lo ∨ y.hi = x.lo) → x.payload = y.payload →
      c adjacency.key = "merged" → Count c [x,y] 1
  | written (x y : Span α) : c adjacency.key = "as-written" → Count c [x,y] 2

/-- Independent operation graphs on a finite presentation of proper
    disjoint intervals. There is no injectivity assumption on pack. An
    update and a removal keep the pairs they cut as the parts left of
    them (t565, t359), which every reading of the t469 adjacency point
    gives; find_range speaks of the merged reading alone. The alien laws
    are t806's. A range map binds keys, each to one value (t467 (2)), so
    two presentations that part at a key are two maps. The laws on keys,
    keys_list and values (t736, t566) and on removeAll at a Set of one
    range (t359, t717) speak through the unit, element and concat symbols
    of the result or argument collection. -/
structure Operations (sig : Signature) (s : KSort) (c : Choice) (M : Model) (r : Roles) where
  pack : List (Span M.Val) → M.Val
  interval : M.Val → M.Val → M.Val
  constructorGraph : ∀ h, RangeHead sig c h →
    ∀ a b, M.carrier item a → M.carrier item b →
    ∀ z, M.rel h [a,b] z ↔ interval a b = z
  unit : ∀ z, M.rel r.unit [] z ↔ pack [] = z
  singleton : ∀ (i j : Int), i < j → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∀ v, M.carrier item v →
    ∀ z, M.rel r.elem [interval a b,v] z ↔ pack [⟨i,j,v⟩] = z
  emptyUnit : c improper.key = "empty-range-unit" →
    ∀ (i j : Int), j ≤ i → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∀ v, M.carrier item v →
    ∀ z, M.rel r.elem [interval a b,v] z ↔ pack [] = z
  emptyMissing : c improper.key = "empty-range-no-value" →
    ∀ (i j : Int), j ≤ i → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∀ v, M.carrier item v → ∀ z, ¬ M.rel r.elem [interval a b,v] z
  join : ∀ xs ys, Good M xs → Good M ys → (xs ++ ys).Pairwise Span.apart →
    ∀ z, M.rel r.concat [pack xs,pack ys] z ↔ pack (xs ++ ys) = z
  overlap : c offDomain.key = "no-value" →
    ∀ xs ys, Good M xs → Good M ys → ¬ (xs ++ ys).Pairwise Span.apart →
    ∀ z, ¬ M.rel r.concat [pack xs,pack ys] z
  member : ∀ h out, Named sig h [item,r.sort] out "RANGEMAP.in_keys" →
    domainName? sig out = some booleans.hook → ∀ rb : Representation booleans M out,
    ∀ xs, Good M xs → ∀ i x, Key sig s M i x →
    ∀ b : Bool, (b = true ↔ ∃ y, Binds xs i y) →
    ∀ z, M.rel h [x,pack xs] z ↔ rb.encode b = z
  lookup : ∀ h, Named sig h [r.sort,item] item "RANGEMAP.lookup" →
    ∀ xs, Good M xs → ∀ i x, Key sig s M i x →
    ∀ y, Binds xs i y → ∀ z, M.rel h [pack xs,x] z ↔ y = z
  missing : c offDomain.key = "no-value" →
    ∀ h, Named sig h [r.sort,item] item "RANGEMAP.lookup" →
    ∀ xs, Good M xs → ∀ i x, Key sig s M i x →
    (¬ ∃ y, Binds xs i y) → ∀ z, ¬ M.rel h [pack xs,x] z
  orDefault : ∀ h, Named sig h [r.sort,item,item] item "RANGEMAP.lookupOrDefault" →
    ∀ xs, Good M xs → ∀ i x, Key sig s M i x → ∀ d, M.carrier item d →
    ∀ z, M.rel h [pack xs,x,d] z ↔ Binds xs i z ∨ ((¬ ∃ y, Binds xs i y) ∧ d = z)
  update : ∀ h, Named sig h [r.sort,rangeSort,item] r.sort "RANGEMAP.updateRng" →
    ∀ xs, Good M xs → ∀ (i j : Int), i < j → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∀ v, M.carrier item v →
    ∀ z, M.rel h [pack xs,interval a b,v] z ↔ pack (carve i j xs ++ [⟨i,j,v⟩]) = z
  updateMissing : c emptyUpdate.key = "update-no-value" →
    ∀ h, Named sig h [r.sort,rangeSort,item] r.sort "RANGEMAP.updateRng" →
    ∀ xs, Good M xs → ∀ (i j : Int), j ≤ i → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∀ v, M.carrier item v → ∀ z, ¬ M.rel h [pack xs,interval a b,v] z
  updateUnchanged : c emptyUpdate.key = "update-unchanged" →
    ∀ h, Named sig h [r.sort,rangeSort,item] r.sort "RANGEMAP.updateRng" →
    ∀ xs, Good M xs → ∀ (i j : Int), j ≤ i → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∀ v, M.carrier item v → ∀ z, M.rel h [pack xs,interval a b,v] z ↔ pack xs = z
  remove : ∀ h, Named sig h [r.sort,rangeSort] r.sort "RANGEMAP.removeRng" →
    ∀ xs, Good M xs → ∀ (i j : Int) a b, Key sig s M i a → Key sig s M j b →
    ∀ z, M.rel h [pack xs,interval a b] z ↔ pack (if i < j then carve i j xs else xs) = z
  findRange : c contiguous.key = "merged" →
    ∀ h, Named sig h [r.sort,item] rangeSort "RANGEMAP.find_range" →
    ∀ xs, Good M xs → ∀ k x, Key sig s M k x → ∀ y (lo hi : Int), lo ≤ k → k < hi →
    (∀ m, lo ≤ m → m < hi → Binds xs m y) → ¬ Binds xs (lo - 1) y → ¬ Binds xs hi y →
    ∀ a b, Key sig s M lo a → Key sig s M hi b →
    ∀ z, M.rel h [pack xs,x] z ↔ interval a b = z
  findMissing : c offDomain.key = "no-value" →
    ∀ h, Named sig h [r.sort,item] rangeSort "RANGEMAP.find_range" →
    ∀ xs, Good M xs → ∀ k x, Key sig s M k x →
    (¬ ∃ y, Binds xs k y) → ∀ z, ¬ M.rel h [pack xs,x] z
  alienElement : ∀ a b, M.carrier item a → M.carrier item b → Alien sig M a ∨ Alien sig M b →
    ∀ v z, ¬ M.rel r.elem [interval a b,v] z
  alienUpdate : ∀ h, Named sig h [r.sort,rangeSort,item] r.sort "RANGEMAP.updateRng" →
    ∀ a b, M.carrier item a → M.carrier item b → Alien sig M a ∨ Alien sig M b →
    ∀ m v z, ¬ M.rel h [m,interval a b,v] z
  alienRemove : ∀ h, Named sig h [r.sort,rangeSort] r.sort "RANGEMAP.removeRng" →
    ∀ a b, M.carrier item a → M.carrier item b → Alien sig M a ∨ Alien sig M b →
    ∀ m z, ¬ M.rel h [m,interval a b] z
  alienMember : ∀ h out, Named sig h [item,r.sort] out "RANGEMAP.in_keys" →
    domainName? sig out = some booleans.hook → ∀ rb : Representation booleans M out,
    ∀ xs, Good M xs → ∀ x, M.carrier item x → Alien sig M x →
    ∀ z, M.rel h [x,pack xs] z ↔ rb.encode false = z
  alienLookup : ∀ h, Named sig h [r.sort,item] item "RANGEMAP.lookup" →
    ∀ xs, Good M xs → ∀ x, M.carrier item x → Alien sig M x →
    ∀ z, ¬ M.rel h [pack xs,x] z
  distinct : ∀ xs ys, Good M xs → Good M ys → ∀ k : Int,
    (¬ ∀ y, Binds xs k y ↔ Binds ys k y) → pack xs ≠ pack ys
  choiceMissing : c emptyChoice.key = "empty-no-value" →
    ∀ h, Named sig h [r.sort] item "RANGEMAP.choice" → ∀ z, ¬ M.rel h [pack []] z
  /-- t716. Reordering the same bindings does not change a choice.
      The witness belongs to the model. The host cannot select its value. -/
  sameChoice : ∀ h, Named sig h [r.sort] item "RANGEMAP.choice" →
    ∀ xs ys, Good M xs → Good M ys → xs ≠ [] → xs.Perm ys →
    ∃ a, (∀ z, M.rel h [pack xs] z ↔ a = z) ∧ (∀ z, M.rel h [pack ys] z ↔ a = z) := by
    intro h n
    have found := Collections.Named.inSource n
    exact False.elim ((by decide : ¬ _ = true) found)
  /-- t716 under the key reading. A choice of a nonempty map must
      come from its domain, including maps with several disjoint runs. -/
  boundChoice : c choiceKind.key = "choice-key" → Origin sig integers s →
    ∀ h, Named sig h [r.sort] item "RANGEMAP.choice" →
    ∀ xs, Good M xs → xs ≠ [] → ∀ z, M.rel h [pack xs] z →
    ∃ k v, Binds xs k v ∧ Key sig s M k z
  choiceKey : c choiceKind.key = "choice-key" →
    ∀ h, Named sig h [r.sort] item "RANGEMAP.choice" →
    ∀ xs, Good M xs → ∀ k x, Key sig s M k x → (∀ m, (∃ v, Binds xs m v) ↔ m = k) →
    ∀ z, M.rel h [pack xs] z ↔ x = z
  removeOne : Below sig rangeSort item → ∀ h t, Collections.Known sig .set t →
    Named sig h [r.sort,t.sort] r.sort "RANGEMAP.removeAll" →
    ∀ xs, Good M xs → ∀ (i j : Int) a b, Key sig s M i a → Key sig s M j b →
    ∀ e, Boxed M (interval a b) e →
    (∃ w, M.rel t.elem [e] w) ∧ ∀ w, M.rel t.elem [e] w →
      ∀ z, M.rel h [pack xs,w] z ↔ pack (if i < j then carve i j xs else xs) = z
  keysEmpty : ∀ h t, Collections.Known sig .set t →
    Named sig h [r.sort] t.sort "RANGEMAP.keys" →
    ∀ z, M.rel h [pack []] z ↔ M.rel t.unit [] z
  keysRun : Below sig rangeSort item → ∀ h t, Collections.Known sig .set t →
    Named sig h [r.sort] t.sort "RANGEMAP.keys" →
    ∀ xs, Good M xs → ∀ (lo hi : Int) y, lo < hi →
    (xs = [⟨lo,hi,y⟩] ∨
      (c adjacency.key = "merged" ∧ ∀ m v, Binds xs m v ↔ lo ≤ m ∧ m < hi ∧ v = y)) →
    ∀ a b, Key sig s M lo a → Key sig s M hi b →
    ∀ z, M.rel h [pack xs] z ↔ ∃ e, Boxed M (interval a b) e ∧ M.rel t.elem [e] z
  listEmpty : ∀ h t, Collections.Known sig .list t →
    Named sig h [r.sort] t.sort "RANGEMAP.keys_list" →
    ∀ z, M.rel h [pack []] z ↔ M.rel t.unit [] z
  listOne : Below sig rangeSort item → ∀ h t, Collections.Known sig .list t →
    Named sig h [r.sort] t.sort "RANGEMAP.keys_list" →
    ∀ (i j : Int) y, Good M [⟨i,j,y⟩] → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∀ z, M.rel h [pack [⟨i,j,y⟩]] z ↔ ∃ e, Boxed M (interval a b) e ∧ M.rel t.elem [e] z
  valuesEmpty : ∀ h t, Collections.Known sig .list t →
    Named sig h [r.sort] t.sort "RANGEMAP.values" →
    ∀ z, M.rel h [pack []] z ↔ M.rel t.unit [] z
  valuesOne : ∀ h t, Collections.Known sig .list t →
    Named sig h [r.sort] t.sort "RANGEMAP.values" →
    ∀ (i j : Int) y, Good M [⟨i,j,y⟩] →
    ∀ z, M.rel h [pack [⟨i,j,y⟩]] z ↔ M.rel t.elem [y] z
  valuesTwin : ∀ h t, Collections.Known sig .list t →
    Named sig h [r.sort] t.sort "RANGEMAP.values" →
    ∀ (i j k l : Int) y, Good M [⟨i,j,y⟩,⟨k,l,y⟩] → j ≠ k → l ≠ i →
    ∀ z, M.rel h [pack [⟨i,j,y⟩,⟨k,l,y⟩]] z ↔
      ∃ e f, M.rel t.elem [y] e ∧ M.rel t.elem [y] f ∧ M.rel t.concat [e,f] z
  /-- t737 removes only pairs whose values agree at the same key. -/
  difference : ∀ h, Named sig h [r.sort,r.sort] r.sort "RANGEMAP.difference" →
    ∀ x y : Span M.Val, Good M [x] → Good M [y] → ∀ same : Bool,
      (same = true ↔ x.payload = y.payload) →
      ∀ z, M.rel h [pack [x],pack [y]] z ↔ pack (if same then carve y.lo y.hi [x] else [x]) = z := by
    intro h n
    have found := Collections.Named.inSource n
    exact False.elim ((by decide : ¬ _ = true) found)
  updateAll : ∀ h, Named sig h [r.sort,r.sort] r.sort "RANGEMAP.updateAll" →
    ∀ xs y, Good M xs → Good M [y] →
    ∀ z, M.rel h [pack xs,pack [y]] z ↔ pack (carve y.lo y.hi xs ++ [y]) = z := by
    intro h n
    have found := Collections.Named.inSource n
    exact False.elim ((by decide : ¬ _ = true) found)
  inclusion : ∀ h t, Named sig h [r.sort,r.sort] t "RANGEMAP.inclusion" →
    domainName? sig t = some booleans.hook → ∀ rb : Representation booleans M t,
    ∀ xs ys, Good M xs → Good M ys → ∀ included : Bool,
    (included = true ↔ ∀ i v, Binds xs i v → Binds ys i v) →
    ∀ z, M.rel h [pack xs,pack ys] z ↔ rb.encode included = z := by
    intro h t n
    have found := Collections.Named.inSource n
    exact False.elim ((by decide : ¬ _ = true) found)
  size : ∀ h t, Named sig h [r.sort] t "RANGEMAP.size" →
    domainName? sig t = some integers.hook → ∀ ri : Representation integers M t,
    ∀ xs, Good M xs → ∀ n, Count c xs n →
    ∀ z, M.rel h [pack xs] z ↔ ri.encode (Int.ofNat n) = z := by
    intro h t n
    have found := Collections.Named.inSource n
    exact False.elim ((by decide : ¬ _ = true) found)
  alienDefault : ∀ h, Named sig h [r.sort,item,item] item "RANGEMAP.lookupOrDefault" →
    ∀ xs, Good M xs → ∀ x, M.carrier item x → Alien sig M x → ∀ d, M.carrier item d →
    ∀ z, M.rel h [pack xs,x,d] z ↔ d = z

structure Laws (sig : Signature) (s : KSort) (c : Choice) (M : Model) : Prop where
  index : HookIndex sig
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  injections : M.InjectionLaws sig
  library : ∀ r, Known sig r → Nonempty (Operations sig s c M r)
  /-- t207 at the declared payload sort. On a proper interval t469
      binds the lower endpoint to the payload. Functionality of the
      binding (t467) separates distinct values even without an attribute. -/
  declaredBinding : ∀ t, domainName? sig t = some "RANGEMAP.RangeMap" →
    c Collections.declaredSort.key = "hook-carries" → uniqueInjection sig = true → s ≠ item →
    ∀ h g, Named sig h [rangeSort,s] t "RANGEMAP.elementRng" → RangeHead sig c g →
    ∀ i j : Int, i < j → ∀ a b, Key sig s M i a → Key sig s M j b →
    ∃ d, (∀ z, M.rel g [a,b] z ↔ d = z) ∧
      ∀ v w, M.carrier s v → M.carrier s w → ∀ z, M.rel h [d,v] z → M.rel h [d,w] z → v = w

end KoreLean.Builtin.RangeMap

namespace KoreLean.Builtin.RangeMap

open Collections (Roles Items IsItem Value item Reader)
open CheckedCall

structure Runtime where
  sig : Signature
  rs : Readings
  source : KSort
  accept : Pat → Bool
  cmp : Pat → Pat → Option Bool

structure Basis (u : Runtime) (choice : Choice) (M : Model) (ρ : Valuation M) where
  laws : Laws u.sig u.source choice M
  strings : Interprets strings u.sig M
  selected : ExtendsReadings choice u.rs
  sorted : M.Sorted u.sig
  atoms : Items M ρ u.accept u.cmp

namespace Runtime

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {r : Roles}

def int? (u : Runtime) (p : Pat) : Option Int := do
  let (s, i) ← scalar? Bytes.intCodec u.sig p
  guard (s = u.source)
  return i

theorem int_sound (b : Basis u choice M ρ) {p : Pat} {i : Int}
    (ok : u.int? p = some i) :
    ∃ x, IsItem ρ p x ∧ Key u.sig u.source M i x := by
  unfold int? at ok
  obtain ⟨⟨s, n⟩, read, rest⟩ := bind_some ok
  obtain ⟨eq, out⟩ := guard_some rest
  change s = u.source at eq
  subst s
  have num : n = i := Option.some.inj out
  subst n
  obtain ⟨x, itemx⟩ := scalar_value b.laws.ints b.laws.injections b.sorted read ρ
  have src := (scalar_shape read).1
  obtain ⟨ri⟩ := b.laws.ints _ src.2.1 src.1
  exact ⟨x, itemx, src, ri, (scalar_graph read ri ρ x).mp ((itemx.2 x).mpr rfl)⟩

/-- The canonical writing of an Int key at the plugin's key sort. -/
def numeral (u : Runtime) (i : Int) : Pat := spell Bytes.intCodec u.source i

theorem numeral_sound (b : Basis u choice M ρ) (origin : Origin u.sig integers u.source)
    (i : Int) : ∃ x, IsItem ρ (u.numeral i) x ∧ Key u.sig u.source M i x := by
  obtain ⟨ri⟩ := b.laws.ints _ origin.2.1 origin.1
  obtain ⟨x, itemx, rel⟩ :=
    spell_value Bytes.intCodec b.laws.injections b.sorted origin ri i ρ
  exact ⟨x, itemx, origin, ri, rel⟩

def alien (u : Runtime) (p : Pat) : Bool :=
  outsider Reader.boolCodec u.sig p || outsider Reader.stringCodec u.sig p

theorem alien_sound (b : Basis u choice M ρ) {p : Pat} (ok : u.alien p = true) :
    ∃ x, IsItem ρ p x ∧ Alien u.sig M x := by
  rcases Bool.or_eq_true_iff.mp ok with bool | string
  · exact outsider_alien (by decide) b.laws.bools b.laws.injections b.sorted bool ρ
  · exact outsider_alien (by decide) b.strings b.laws.injections b.sorted string ρ

/-- A key or a bound as the hooks read it: an Int, or by t806 no Int. -/
def bound? (u : Runtime) (p : Pat) : Option (Option Int) :=
  match u.int? p with
  | some i => some (some i)
  | none => if u.alien p then some none else none

def Reads (u : Runtime) (M : Model) (x : M.Val) : Option Int → Prop
  | some i => Key u.sig u.source M i x
  | none => Alien u.sig M x

theorem bound_sound (b : Basis u choice M ρ) {p : Pat} {k : Option Int}
    (ok : u.bound? p = some k) : ∃ x, IsItem ρ p x ∧ Reads u M x k := by
  unfold bound? at ok
  split at ok
  next i read =>
    rw [← Option.some.inj ok]
    exact int_sound b read
  next =>
    split at ok
    next yes =>
      rw [← Option.some.inj ok]
      exact alien_sound b yes
    next => contradiction

/-- A written range with both bounds read. The pair is absent where a bound
    is no Int. -/
def range? (u : Runtime) : Pat → Option (Option (Int × Int))
  | .app h [p,q] => do
    guard (rangeHead u.sig u.rs h)
    guard (u.sig.profile? h = some ([item,item], rangeSort))
    let lo ← u.bound? p
    let hi ← u.bound? q
    return lo.bind fun i => hi.map fun j => (i,j)
  | _ => none

def Ranged (u : Runtime) (choice : Choice) (M : Model) (g : Operations u.sig u.source choice M r)
    (x : M.Val) : Option (Int × Int) → Prop
  | some (i,j) => ∃ a d, Key u.sig u.source M i a ∧ Key u.sig u.source M j d ∧
    x = g.interval a d ∧ M.carrier rangeSort x
  | none => ∃ a d, M.carrier item a ∧ M.carrier item d ∧
    (Alien u.sig M a ∨ Alien u.sig M d) ∧ x = g.interval a d

theorem range_sound (b : Basis u choice M ρ) (g : Operations u.sig u.source choice M r)
    {bounds : Pat} {cut : Option (Int × Int)} (ok : u.range? bounds = some cut) :
    ∃ x, Value M ρ bounds x ∧ Ranged u choice M g x cut := by
  unfold range? at ok
  split at ok
  next h p q =>
    obtain ⟨mark, rest⟩ := guard_some ok
    obtain ⟨profile, rest⟩ := guard_some rest
    obtain ⟨lo, low, rest⟩ := bind_some rest
    obtain ⟨hi, high, out⟩ := bind_some rest
    obtain ⟨a, pa, ra⟩ := bound_sound b low
    obtain ⟨d, qd, rd⟩ := bound_sound b high
    have head := rangeHead_sound b.selected mark
    have typed : M.carrier rangeSort (g.interval a d) := by
      have marked := head
      obtain ⟨_, declared, _⟩ := marked
      exact b.sorted.symbols h _ _ profile declared.2.2.1 [a,d] ⟨pa.1, qd.1, trivial⟩ _
        ((g.constructorGraph h head _ _ pa.1 qd.1 _).mpr rfl)
    have left : Value M ρ p a := pa.2
    have right : Value M ρ q d := qd.2
    refine ⟨g.interval a d, fun z => (left.binary right _ z).trans
      (g.constructorGraph h head _ _ pa.1 qd.1 z), ?_⟩
    rw [← Option.some.inj out]
    cases lo with
    | none => exact ⟨a, d, pa.1, qd.1, Or.inl ra, rfl⟩
    | some i =>
      cases hi with
      | none => exact ⟨a, d, pa.1, qd.1, Or.inr rd, rfl⟩
      | some j => exact ⟨a, d, ra, rd, rfl, typed⟩
  next => contradiction

def Prepared (u : Runtime) (xs : List Segment) : Prop :=
  xs.Pairwise Span.apart ∧ ∀ e ∈ xs, e.lo < e.hi ∧ u.accept e.payload = true

theorem Prepared.good {xs : List Segment} (ok : Prepared u xs) (b : Basis u choice M ρ) :
    Good M (materialize b.atoms.value xs) := by
  refine ⟨(materialize_sep _ _).mpr ok.1, ?_⟩
  intro y hy
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hy
  obtain ⟨lt, yes⟩ := ok.2 e mem
  exact ⟨lt, b.atoms.typed _ yes⟩

theorem Prepared.trimmed {xs : List Segment} (ok : Prepared u xs) {i j : Int} (order : i ≤ j) :
    Prepared u (carve i j xs) := by
  refine ⟨carve_apart order ok.1, ?_⟩
  intro e mem
  obtain ⟨x, hx, same, proper, _⟩ := carve_part mem
  exact ⟨proper, same ▸ (ok.2 x hx).2⟩

theorem Prepared.inserted {xs : List Segment} (ok : Prepared u xs) {i j : Int} (order : i < j)
    {v : Pat} (accept : u.accept v = true) :
    Prepared u (carve i j xs ++ [⟨i,j,v⟩]) := by
  have cut := ok.trimmed (Int.le_of_lt order)
  refine ⟨List.pairwise_append.mpr ⟨cut.1, List.pairwise_singleton _ _, ?_⟩, ?_⟩
  · intro e mem f last
    rw [List.mem_singleton.mp last]
    obtain ⟨_, _, _, _, side⟩ := carve_part mem
    exact side
  · intro e mem
    rcases List.mem_append.mp mem with old | last
    · exact cut.2 e old
    · rw [List.mem_singleton.mp last]
      exact ⟨order, accept⟩

/-- A successful decoder can certify that the pattern denotes nothing.
    Failure of decoding is an outer none, distinct from this outcome. -/
abbrev Decoding := Option (List Segment)

def Represents (b : Basis u choice M ρ) (g : Operations u.sig u.source choice M r)
    (p : Pat) : Decoding → Prop
  | none => ¬ Inhabits (M.denotes ρ p)
  | some xs => Prepared u xs ∧ Value M ρ p (g.pack (materialize b.atoms.value xs))

def segment (u : Runtime) (i j : Int) (v : Pat) : Option Decoding :=
  if i < j then some (some [⟨i,j,v⟩])
  else if (improper.key,"empty-range-unit") ∈ u.rs then some (some [])
  else if (improper.key,"empty-range-no-value") ∈ u.rs then some none
  else none

theorem segment_sound (b : Basis u choice M ρ) (g : Operations u.sig u.source choice M r)
    {i j : Int} {bounds v : Pat} {a d : M.Val} {result : Decoding}
    (lo : Key u.sig u.source M i a) (hi : Key u.sig u.source M j d)
    (value : Value M ρ bounds (g.interval a d))
    (accept : u.accept v = true) (ok : u.segment i j v = some result) :
    Represents b g (.app r.elem [bounds,v]) result := by
  have payload : Value M ρ v (b.atoms.value v) := b.atoms.exactValue _ accept
  have typed := b.atoms.typed _ accept
  unfold segment at ok
  split at ok
  next lt =>
    rw [← Option.some.inj ok]
    refine ⟨⟨List.pairwise_singleton _ _, ?_⟩, fun z => (value.binary payload _ z).trans
      (g.singleton _ _ lt _ _ lo hi _ typed z)⟩
    intro e mem
    rw [List.mem_singleton.mp mem]
    exact ⟨lt, accept⟩
  next invalid =>
    have rev := Int.not_lt.mp invalid
    split at ok
    next unit =>
      rw [← Option.some.inj ok]
      refine ⟨by simp [Prepared], ?_⟩
      exact fun z => (value.binary payload _ z).trans
        (g.emptyUnit (b.selected _ _ unit) _ _ rev _ _ lo hi _ typed z)
    next =>
      split at ok
      next noValue =>
        rw [← Option.some.inj ok]
        rintro ⟨z,hz⟩
        exact g.emptyMissing (b.selected _ _ noValue) _ _ rev _ _ lo hi _ typed z
          ((value.binary payload _ z).mp hz)
      next => contradiction

def element (u : Runtime) (bounds v : Pat) : Option Decoding := do
  guard (u.accept v)
  match ← u.range? bounds with
  | some (i,j) => u.segment i j v
  | none => some none

theorem element_sound (b : Basis u choice M ρ) (g : Operations u.sig u.source choice M r)
    {bounds v : Pat} {result : Decoding} (ok : u.element bounds v = some result) :
    Represents b g (.app r.elem [bounds,v]) result := by
  unfold element at ok
  obtain ⟨accept, rest⟩ := guard_some ok
  obtain ⟨cut, read, out⟩ := bind_some rest
  obtain ⟨x, value, ranged⟩ := range_sound b g read
  cases cut with
  | some pair =>
    obtain ⟨i, j⟩ := pair
    obtain ⟨a, d, lo, hi, rfl, _⟩ := ranged
    exact segment_sound b g lo hi value accept out
  | none =>
    obtain ⟨a, d, ta, td, strange, rfl⟩ := ranged
    rw [← Option.some.inj out]
    rintro ⟨z,hz⟩
    exact g.alienElement a d ta td strange _ z
      ((value.binary (b.atoms.exactValue _ accept) _ z).mp hz)

end Runtime
end KoreLean.Builtin.RangeMap
