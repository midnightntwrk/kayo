import KoreLean.Builtins.RangeMap.Segments

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (Roles Value Named named named_sound item)
open CheckedCall

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {r : Roles}
  {b : Basis u choice M ρ} {g : Operations u.sig u.source choice M r}

theorem ternary {M : Model} {ρ : Valuation M} {p q d : Pat} {x y w : M.Val}
    (px : Value M ρ p x) (qy : Value M ρ q y) (dw : Value M ρ d w)
    (h : Head) (z : M.Val) : M.denotes ρ (.app h [p,q,d]) z ↔ M.rel h [x,y,w] z := by
  rw [Model.denotes, Model.denote, Head.subst_id]
  constructor
  · rintro ⟨vs, hv, rel⟩
    rw [Model.denoteArgs] at hv
    obtain ⟨a, rest, rfl, ha, rem⟩ := hv
    rw [Model.denoteArgs] at rem
    obtain ⟨b, last, rfl, hb, tail⟩ := rem
    rw [Model.denoteArgs] at tail
    obtain ⟨e, empty, rfl, he, done⟩ := tail
    rw [Model.denoteArgs] at done
    subst empty
    rw [← (px a).mp ha, ← (qy b).mp hb, ← (dw e).mp he] at rel
    exact rel
  · intro rel
    refine ⟨[x,y,w], ?_, rel⟩
    rw [Model.denoteArgs]
    refine ⟨_, _, rfl, (px _).mpr rfl, ?_⟩
    rw [Model.denoteArgs]
    refine ⟨_, _, rfl, (qy _).mpr rfl, ?_⟩
    rw [Model.denoteArgs]
    exact ⟨_, _, rfl, (dw _).mpr rfl, rfl⟩

theorem ternary_parts {M : Model} {ρ : Valuation M} {p q d : Pat} {h : Head} {z : M.Val}
    (hz : M.denotes ρ (.app h [p,q,d]) z) :
    ∃ a b e, M.denotes ρ p a ∧ M.denotes ρ q b ∧ M.denotes ρ d e ∧ M.rel h [a,b,e] z := by
  rw [Model.denotes, Model.denote, Head.subst_id] at hz
  obtain ⟨vs, hv, rel⟩ := hz
  rw [Model.denoteArgs] at hv
  obtain ⟨a, rest, rfl, ha, rem⟩ := hv
  rw [Model.denoteArgs] at rem
  obtain ⟨b, last, rfl, hb, tail⟩ := rem
  rw [Model.denoteArgs] at tail
  obtain ⟨e, empty, rfl, he, done⟩ := tail
  rw [Model.denoteArgs] at done
  subst empty
  exact ⟨a, b, e, ha, hb, he, rel⟩

/-- Test only pairs separated by this concat. Each pair of intervals is
    tested at their lowest common concat, without enumerating keys. -/
def separated (xs ys : List Segment) : Bool :=
  xs.all fun x => ys.all fun y => decide (Span.apart x y)

theorem separated_iff {xs ys : List Segment}
    (hx : xs.Pairwise Span.apart) (hy : ys.Pairwise Span.apart) :
    separated xs ys = true ↔ (xs ++ ys).Pairwise Span.apart := by
  simp only [separated, List.all_eq_true, decide_eq_true_eq, List.pairwise_append,
    hx, hy, true_and]

theorem single_join {xs ys : List Segment} {p q : Pat}
    (left : Represents b g p (some xs)) (right : Represents b g q (some ys))
    (sep : (xs ++ ys).Pairwise Span.apart) :
    Represents b g (.app r.concat [p,q]) (some (xs ++ ys)) := by
  obtain ⟨gl, vl⟩ := left
  obtain ⟨gr, vr⟩ := right
  have all := (materialize_sep b.atoms.value _).mpr sep
  rw [materialize, List.map_append] at all
  refine ⟨⟨sep, fun x h => (List.mem_append.mp h).elim (gl.2 x) (gr.2 x)⟩, ?_⟩
  rw [materialize, List.map_append]
  exact fun z => (vl.binary vr _ z).trans (g.join _ _ (gl.good b) (gr.good b) all z)

def merge (u : Runtime) : Decoding → Decoding → Option Decoding
  | some xs, some ys =>
    if separated xs ys then some (some (xs ++ ys))
    else if (offDomain.key,"no-value") ∈ u.rs then some none
    else none
  | none, _ => some none
  | some _, none => some none

theorem merge_sound {xs ys result : Decoding} {p q : Pat}
    (left : Represents b g p xs) (right : Represents b g q ys)
    (ok : u.merge xs ys = some result) :
    Represents b g (.app r.concat [p,q]) result := by
  cases xs with
  | none =>
    rw [merge] at ok
    rw [← Option.some.inj ok]
    rintro ⟨z,hz⟩
    rw [Model.denotes, Model.app_binary] at hz
    obtain ⟨x, _, hx, _⟩ := hz
    exact left ⟨x,hx⟩
  | some xs =>
    cases ys with
    | none =>
      rw [merge] at ok
      rw [← Option.some.inj ok]
      rintro ⟨z,hz⟩
      rw [Model.denotes, Model.app_binary] at hz
      obtain ⟨_, y, _, hy, _⟩ := hz
      exact right ⟨y,hy⟩
    | some ys =>
      rw [merge] at ok
      have splitAt := separated_iff left.1.1 right.1.1
      split at ok
      next disjoint =>
        rw [← Option.some.inj ok]
        exact single_join left right (splitAt.mp disjoint)
      next overlap =>
        split at ok
        next selected =>
          rw [← Option.some.inj ok]
          have bad : ¬ (materialize b.atoms.value (xs ++ ys)).Pairwise Span.apart :=
            fun ok => overlap (splitAt.mpr ((materialize_sep b.atoms.value _).mp ok))
          rw [materialize, List.map_append] at bad
          rintro ⟨z,hz⟩
          exact g.overlap (b.selected _ _ selected) _ _ (left.1.good b) (right.1.good b) bad z
            ((left.2.binary right.2 _ z).mp hz)
        next => contradiction

def erase (xs : Decoding) (cut : Option (Int × Int)) : Decoding :=
  match xs, cut with
  | some xs, some (i,j) => some (if i < j then carve i j xs else xs)
  | _, _ => none

theorem erase_sound {h : Head}
    (hook : Named u.sig h [r.sort,rangeSort] r.sort "RANGEMAP.removeRng")
    {xs : Decoding} {cut : Option (Int × Int)} {p q : Pat} (left : Represents b g p xs)
    {w : M.Val} (value : Value M ρ q w) (ranged : Ranged u choice M g w cut) :
    Represents b g (.app h [p,q]) (erase xs cut) := by
  cases cut with
  | none =>
    obtain ⟨a, d, ta, td, strange, rfl⟩ := ranged
    have out : erase xs none = none := by cases xs <;> rfl
    rw [out]
    rintro ⟨z,hz⟩
    rw [Model.denotes, Model.app_binary, Head.subst_id] at hz
    obtain ⟨m, y, _, hy, rel⟩ := hz
    rw [← (value y).mp hy] at rel
    exact g.alienRemove h hook a d ta td strange m z rel
  | some pair =>
    obtain ⟨i, j⟩ := pair
    obtain ⟨a, d, lo, hi, rfl, _⟩ := ranged
    cases xs with
    | none =>
      rintro ⟨z,hz⟩
      rw [Model.denotes, Model.app_binary] at hz
      obtain ⟨x, _, hx, _⟩ := hz
      exact left ⟨x,hx⟩
    | some xs =>
      obtain ⟨ready, vx⟩ := left
      have law := g.remove h hook _ (ready.good b) i j a d lo hi
      change Represents b g _ (some (if i < j then carve i j xs else xs))
      split
      next proper =>
        refine ⟨ready.trimmed (Int.le_of_lt proper), fun z => (vx.binary value _ z).trans ?_⟩
        have at_z := law z
        simp only [proper, ↓reduceIte] at at_z
        rw [materialize_carve]
        exact at_z
      next reversed =>
        refine ⟨ready, fun z => (vx.binary value _ z).trans ?_⟩
        have at_z := law z
        simp only [reversed, ↓reduceIte] at at_z
        exact at_z

/-- Range has its written subsort sentence into KItem. -/
def boxing (u : Runtime) : Bool :=
  subsorted u.sig rangeSort && u.sig.sortOK [] item

theorem boxing_sound (b : Basis u choice M ρ) (ok : u.boxing = true) :
    Below u.sig rangeSort item ∧ M.Functional (injection rangeSort item) := by
  obtain ⟨edge, valid⟩ := Bool.and_eq_true_iff.mp ok
  have below := subsorted_below valid edge
  exact ⟨below, b.laws.injections.written _ _ below (subsorted_cast edge)⟩

/-- The one range of a Set of one range given to removeAll. -/
def sole (u : Runtime) (r : Roles) (h : Head) : Pat → Option (Roles × Pat)
  | .app sel [.app box [bounds]] => do
    let (_, out) ← u.sig.profile? sel
    let t ← Collections.roles? u.sig .set out
    guard (t.elem = sel ∧ box = (injection rangeSort item).head ∧
      named u.sig h [r.sort,t.sort] r.sort "RANGEMAP.removeAll" = true ∧ u.boxing = true)
    return (t, bounds)
  | _ => none

theorem sole_sound {h : Head} {q bounds : Pat} {t : Roles}
    (ok : u.sole r h q = some (t, bounds)) :
    q = .app t.elem [.app (injection rangeSort item).head [bounds]] ∧
      Collections.Known u.sig .set t ∧
      Named u.sig h [r.sort,t.sort] r.sort "RANGEMAP.removeAll" ∧ u.boxing = true := by
  unfold sole at ok
  split at ok
  next sel box inner =>
    obtain ⟨⟨_, out⟩, _, rest⟩ := bind_some ok
    obtain ⟨t', role, rest⟩ := bind_some rest
    obtain ⟨⟨elem, boxed, hook, boxes⟩, result⟩ := guard_some rest
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj result)
    rw [elem, boxed]
    exact ⟨rfl, (Collections.roles_sound role).1, named_sound hook, boxes⟩
  next => contradiction

theorem clear_sound {h : Head} {t : Roles} (known : Collections.Known u.sig .set t)
    (hook : Named u.sig h [r.sort,t.sort] r.sort "RANGEMAP.removeAll") (boxes : u.boxing = true)
    {xs : List Segment} {i j : Int} {p bounds : Pat} (left : Represents b g p (some xs))
    {w : M.Val} (value : Value M ρ bounds w) (ranged : Ranged u choice M g w (some (i,j))) :
    Represents b g (.app h [p,.app t.elem [.app (injection rangeSort item).head [bounds]]])
      (erase (some xs) (some (i,j))) := by
  obtain ⟨a, d, lo, hi, rfl, typed⟩ := ranged
  obtain ⟨ready, vx⟩ := left
  obtain ⟨below, total⟩ := boxing_sound b boxes
  obtain ⟨e, boxed, _⟩ := M.functional_unique total
    (show M.TypedArgs (injection rangeSort item).args [g.interval a d] from ⟨typed, trivial⟩)
  have law := fun e boxed => g.removeOne below h t known hook _ (ready.good b) i j a d lo hi e boxed
  obtain ⟨set, single⟩ := (law e boxed).1
  have target : ∀ z,
      M.denotes ρ (.app h [p,.app t.elem [.app (injection rangeSort item).head [bounds]]]) z ↔
      g.pack (if i < j then carve i j (materialize b.atoms.value xs)
        else materialize b.atoms.value xs) = z := by
    intro z
    rw [Model.denotes, Model.app_binary, Head.subst_id]
    constructor
    · rintro ⟨m, s, hm, hs, rel⟩
      rw [Model.app_unary, Head.subst_id] at hs
      obtain ⟨f, hf, fs⟩ := hs
      rw [Model.app_unary, Head.subst_id] at hf
      obtain ⟨x, hx, xf⟩ := hf
      rw [← (value x).mp hx] at xf
      rw [← (vx m).mp hm] at rel
      exact ((law f xf).2 s fs z).mp rel
    · intro eq
      refine ⟨_, set, (vx _).mpr rfl, ?_, ((law e boxed).2 set single z).mpr eq⟩
      rw [Model.app_unary, Head.subst_id]
      refine ⟨e, ?_, single⟩
      rw [Model.app_unary, Head.subst_id]
      exact ⟨_, (value _).mpr rfl, boxed⟩
  change Represents b g _ (some (if i < j then carve i j xs else xs))
  split
  next proper =>
    refine ⟨ready.trimmed (Int.le_of_lt proper), fun z => ?_⟩
    have at_z := target z
    simp only [proper, ↓reduceIte] at at_z
    rw [materialize_carve]
    exact at_z
  next reversed =>
    refine ⟨ready, fun z => ?_⟩
    have at_z := target z
    simp only [reversed, ↓reduceIte] at at_z
    exact at_z

def insert (u : Runtime) (xs : Decoding) (cut : Option (Int × Int)) (v : Pat) :
    Option Decoding :=
  match xs, cut with
  | some xs, some (i,j) =>
    if i < j then some (some (carve i j xs ++ [⟨i,j,v⟩]))
    else if (emptyUpdate.key,"update-no-value") ∈ u.rs then some none
    else if (emptyUpdate.key,"update-unchanged") ∈ u.rs then some (some xs)
    else none
  | _, _ => some none

theorem insert_sound {h : Head}
    (hook : Named u.sig h [r.sort,rangeSort,item] r.sort "RANGEMAP.updateRng")
    {xs result : Decoding} {cut : Option (Int × Int)} {p q v : Pat}
    (left : Represents b g p xs) {w : M.Val} (value : Value M ρ q w)
    (ranged : Ranged u choice M g w cut) (accept : u.accept v = true)
    (ok : u.insert xs cut v = some result) :
    Represents b g (.app h [p,q,v]) result := by
  have payload : Value M ρ v (b.atoms.value v) := b.atoms.exactValue _ accept
  have typed := b.atoms.typed _ accept
  cases cut with
  | none =>
    obtain ⟨a, d, ta, td, strange, rfl⟩ := ranged
    have out : result = none := by cases xs <;> exact (Option.some.inj ok).symm
    rw [out]
    rintro ⟨z,hz⟩
    obtain ⟨m, y, e, _, hy, _, rel⟩ := ternary_parts hz
    rw [← (value y).mp hy] at rel
    exact g.alienUpdate h hook a d ta td strange m e z rel
  | some pair =>
    obtain ⟨i, j⟩ := pair
    obtain ⟨a, d, lo, hi, rfl, _⟩ := ranged
    cases xs with
    | none =>
      rw [← Option.some.inj ok]
      rintro ⟨z,hz⟩
      obtain ⟨m, _, _, hm, _⟩ := ternary_parts hz
      exact left ⟨m,hm⟩
    | some xs =>
      obtain ⟨ready, vx⟩ := left
      have good := ready.good b
      rw [insert] at ok
      split at ok
      next proper =>
        rw [← Option.some.inj ok]
        refine ⟨ready.inserted proper accept, fun z => (ternary vx value payload _ z).trans ?_⟩
        rw [materialize_insert]
        exact g.update h hook _ good i j proper a d lo hi _ typed z
      next reversed =>
        have rev := Int.not_lt.mp reversed
        split at ok
        next noValue =>
          rw [← Option.some.inj ok]
          rintro ⟨z,hz⟩
          exact g.updateMissing (b.selected _ _ noValue) h hook _ good i j rev a d lo hi _ typed z
            ((ternary vx value payload _ z).mp hz)
        next =>
          split at ok
          next same =>
            rw [← Option.some.inj ok]
            exact ⟨ready, fun z => (ternary vx value payload _ z).trans
              (g.updateUnchanged (b.selected _ _ same) h hook _ good i j rev a d lo hi _ typed z)⟩
          next => contradiction

def combineMaps (u : Runtime) (r : Roles) (h : Head) : Decoding → Decoding → Option Decoding
  | some xs, some [y] =>
    if named u.sig h [r.sort,r.sort] r.sort "RANGEMAP.updateAll" then
      some (some (carve y.lo y.hi xs ++ [y]))
    else if named u.sig h [r.sort,r.sort] r.sort "RANGEMAP.difference" then
      match xs with
      | [x] => (u.cmp x.payload y.payload).map fun same =>
          some (if same then carve y.lo y.hi [x] else [x])
      | _ => none
    else none
  | _,_ => none

theorem combineMaps_sound {h : Head} {p q : Pat} {xs ys result : Decoding}
    (left : Represents b g p xs) (right : Represents b g q ys)
    (ok : u.combineMaps r h xs ys = some result) :
    Represents b g (.app h [p,q]) result := by
  unfold combineMaps at ok
  split at ok
  next xs y =>
    obtain ⟨ready,vx⟩ := left
    obtain ⟨other,vy⟩ := right
    obtain ⟨lt,accepted⟩ := other.2 y (.head _)
    split at ok
    next mark =>
      cases ok
      refine ⟨ready.inserted lt accepted,fun z => (vx.binary vy _ z).trans ?_⟩
      rw [materialize_insert]
      exact g.updateAll h (named_sound mark) _ (y.map b.atoms.value)
        (ready.good b) (other.good b) z
    next =>
      split at ok
      next mark =>
        split at ok
        next x =>
          obtain ⟨same,test,rfl⟩ := Option.map_eq_some_iff.mp ok
          have eq := b.atoms.reflects _ _ (ready.2 x (.head _)).2 accepted _ test
          have law := g.difference h (named_sound mark) (x.map b.atoms.value) (y.map b.atoms.value)
            (ready.good b) (other.good b) same eq
          refine ⟨?_,fun z => (vx.binary vy _ z).trans ?_⟩
          · split
            · exact ready.trimmed (Int.le_of_lt lt)
            · exact ready
          · cases same
            · exact law z
            · rw [ite_eq_left rfl,materialize_carve]; exact law z
        next => contradiction
      next => contradiction
  next => contradiction

/-- A map term: the unit, an element, a concatenation, or an update or a
    removal of a map term at a written range or at a Set of one. -/
def unpack (u : Runtime) (r : Roles) : Nat → Pat → Option Decoding
  | 0, _ => none
  | n + 1, p =>
    match p with
    | .app h [] => if h = r.unit then some (some []) else none
    | .app h [x,y] =>
      if h = r.concat then do
        let xs ← unpack u r n x
        let ys ← unpack u r n y
        u.merge xs ys
      else if h = r.elem then u.element x y
      else if named u.sig h [r.sort,rangeSort] r.sort "RANGEMAP.removeRng" then do
        let xs ← unpack u r n x
        let cut ← u.range? y
        some (erase xs cut)
      else
        match u.sole r h y with
        | some (_, bounds) => do
          let xs ← unpack u r n x
          let cut ← u.range? bounds
          match xs, cut with
          | some ms, some pair => some (erase (some ms) (some pair))
          | _, _ => none
        | none => do
          let xs ← unpack u r n x
          let ys ← unpack u r n y
          u.combineMaps r h xs ys
    | .app h [x,y,v] =>
      if named u.sig h [r.sort,rangeSort,item] r.sort "RANGEMAP.updateRng" then do
        let xs ← unpack u r n x
        let cut ← u.range? y
        guard (u.accept v)
        u.insert xs cut v
      else none
    | _ => none

def read (u : Runtime) (r : Roles) (p : Pat) : Option Decoding :=
  u.unpack r (p.fold (fun _ ns => ns.foldl max 0 + 1)) p

theorem empty (b : Basis u choice M ρ) (g : Operations u.sig u.source choice M r) :
    Represents b g (.app r.unit []) (some []) := by
  refine ⟨by simp [Prepared], ?_⟩
  intro z
  rw [Model.denotes, Model.app_nullary, Head.subst_id]
  exact g.unit z

theorem unpack_sound (b : Basis u choice M ρ) (g : Operations u.sig u.source choice M r)
    {n : Nat} {p : Pat} {xs : Decoding} (ok : u.unpack r n p = some xs) :
    Represents b g p xs := by
  induction n generalizing p xs with
  | zero => contradiction
  | succ n ih =>
    unfold unpack at ok
    split at ok
    next h =>
      split at ok
      next unit =>
        subst h
        rw [← Option.some.inj ok]
        exact empty b g
      next => contradiction
    next h x y =>
      split at ok
      next concat =>
        subst h
        obtain ⟨ls, hl, rest⟩ := bind_some ok
        obtain ⟨rs, hr, joined⟩ := bind_some rest
        exact merge_sound (ih hl) (ih hr) joined
      next =>
        split at ok
        next elem =>
          subst h
          exact element_sound b g ok
        next =>
          split at ok
          next removal =>
            obtain ⟨ms, hm, rest⟩ := bind_some ok
            obtain ⟨cut, hc, out⟩ := bind_some rest
            obtain ⟨w, value, ranged⟩ := range_sound b g hc
            rw [← Option.some.inj out]
            exact erase_sound (named_sound removal) (ih hm) value ranged
          next =>
            split at ok
            next t bounds one =>
              obtain ⟨shape, known, hook, boxes⟩ := sole_sound one
              obtain ⟨ms, hm, rest⟩ := bind_some ok
              obtain ⟨cut, hc, out⟩ := bind_some rest
              obtain ⟨w, value, ranged⟩ := range_sound b g hc
              split at out
              next ms pair =>
                obtain ⟨i, j⟩ := pair
                rw [← Option.some.inj out, shape]
                exact clear_sound known hook boxes (ih hm) value ranged
              next => contradiction
            next =>
              obtain ⟨ls,hl,rest⟩ := bind_some ok
              obtain ⟨rs,hr,out⟩ := bind_some rest
              exact combineMaps_sound (ih hl) (ih hr) out
    next h x y v =>
      split at ok
      next update =>
        obtain ⟨ms, hm, rest⟩ := bind_some ok
        obtain ⟨cut, hc, rest⟩ := bind_some rest
        obtain ⟨accept, out⟩ := guard_some rest
        obtain ⟨w, value, ranged⟩ := range_sound b g hc
        exact insert_sound (named_sound update) (ih hm) value ranged accept out
      next => contradiction
    next => contradiction

theorem read_sound (b : Basis u choice M ρ) (g : Operations u.sig u.source choice M r)
    {p : Pat} {xs : Decoding} (ok : u.read r p = some xs) : Represents b g p xs :=
  unpack_sound b g ok

end KoreLean.Builtin.RangeMap.Runtime
