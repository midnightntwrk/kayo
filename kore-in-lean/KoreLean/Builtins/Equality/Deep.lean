import KoreLean.Builtins.Equality

/-! t32 with t34 (2)(c). KEQUAL on a written collection and across a
    subsort. A collection whose keys the reader tells apart has one value.
    Two such collections are equal only if their entries agree, and a cast
    from a smaller sort is compared at the sort between. -/

namespace KoreLean.Builtin.Equality.Deep

open Collections (Value Kind Roles Rows Ready Valid liftRows roles? roles_sound read read_sound
  status status_sound item Items Algebra)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}

def rows? (u : Runtime) (k : Kind) (r : Roles) (p : Pat) : Option (Rows Pat) :=
  match read k r (u.accept item) p with
  | some rows => if status k u.compare rows = some true then some rows else none
  | none => none

def rowsIndexed? (u : Runtime) (k : Kind) (r : Roles) (p : Pat) : Option (Rows Pat) :=
  match read k r (u.accept item) p with
  | some rows =>
    if (if k = .list then some true else Collections.KeyBuckets.uniqueIndexed u.index rows) =
        some true then some rows else none
  | none => none

@[csimp] theorem rows_eq_indexed : rows? = rowsIndexed? := by
  funext u k r p
  simp only [rowsIndexed?, Collections.KeyBuckets.uniqueIndexed_eq, rows?, status]
  rfl

def literal? (u : Runtime) (p : Pat) : Option (Kind × Roles × Rows Pat) :=
  match u.sig.result? p with
  | none => none
  | some s =>
    [Kind.list, .set, .map].findSome? fun k =>
      match u.cache.roles.val u.sig k s with
      | some r => (rows? u k r p).map fun rows => (k, r, rows)
      | none => none

def singleWith (u : Runtime) (extra : Head → List Pat → Bool) : Pat → Bool
  | .app h ps => (u.cache.one h && ps.all (fun p => singleWith u extra p)) || extra h ps
  | .var x => !x.isSet
  | .dv s t => (u.scalar.scalar? s t).isSome || (Text.tokensEnabled u.rs && Text.hookless u.sig s)
  | _ => false

def single (u : Runtime) := singleWith u fun h ps => (literal? u (.app h ps)).isSome

/-- Entries of equal collections agree up to order, and in order for a list. -/
def rowsApart (k : Kind) (cmp : Pat → Pat → Option Bool) (xs ys : Rows Pat) : Bool :=
  xs.length != ys.length ||
    (decide (k = .list) && (xs.zip ys).any fun e => cmp e.1.1 e.2.1 == some false) ||
    xs.any fun e => ys.all fun f => cmp e.1 f.1 == some false || cmp e.2 f.2 == some false

private def diagonalApart (cmp : Pat → Pat → Option Bool) : Rows Pat → Rows Pat → Bool
  | [], [] => false
  | (x, _) :: xs, (y, _) :: ys => cmp x y == some false || diagonalApart cmp xs ys
  | _, _ => true

private theorem diagonalApart_eq (cmp : Pat → Pat → Option Bool) (xs ys : Rows Pat) :
    diagonalApart cmp xs ys =
      (xs.length != ys.length || (xs.zip ys).any (fun e => cmp e.1.1 e.2.1 == some false)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      obtain ⟨x, v⟩ := x
      obtain ⟨y, w⟩ := y
      simp [diagonalApart, ih, Bool.or_left_comm]

def rowsApartFast (k : Kind) (cmp : Pat → Pat → Option Bool) (xs ys : Rows Pat) : Bool :=
  (if k = .list then diagonalApart cmp xs ys else xs.length != ys.length) ||
    xs.any fun e => ys.all fun f => cmp e.1 f.1 == some false || cmp e.2 f.2 == some false

@[csimp] theorem rowsApart_eq_fast : rowsApart = rowsApartFast := by
  funext k cmp xs ys
  cases k <;> simp [rowsApart, rowsApartFast, diagonalApart_eq]

private def misses (cmp : Pat → Pat → Option Bool) (e : Pat × Pat) (ys : Rows Pat) :=
  ys.all fun f => cmp e.1 f.1 == some false || cmp e.2 f.2 == some false

private def missesIn {cmp : Pat → Pat → Option Bool} {i : Collections.KeyIndex cmp}
    {ys : Rows Pat} (b : Collections.KeyBuckets i ys) (e : Pat × Pat) :=
  match i.key e.1 with
  | some k => misses cmp e (b.table.getD k [])
  | none => misses cmp e ys

private theorem missesIn_eq {cmp : Pat → Pat → Option Bool} {i : Collections.KeyIndex cmp}
    {ys : Rows Pat} (b : Collections.KeyBuckets i ys) :
    missesIn b = fun e => misses cmp e ys := by
  funext e
  unfold missesIn
  split
  next k hk =>
    rw [b.valid]
    rw [Bool.eq_iff_iff]
    simp only [misses, List.all_eq_true, List.mem_filter]
    constructor
    · intro all f mem
      obtain ⟨j,hj⟩ := b.covered f mem
      by_cases h : k = j
      · exact all f ⟨mem, by simp [hj,h]⟩
      · simp [i.apart _ _ _ _ hk hj h]
    · exact fun all f mem => all f mem.1
  · rfl

private def disjointRow (u : Runtime) (xs ys : Rows Pat) : Bool :=
  let plain := fun _ : Unit => xs.any fun e => misses u.compare e ys
  match ys with
  | (p,_) :: _ :: _ =>
    match u.index p with
    | none => plain ()
    | some i =>
      match Collections.KeyBuckets.build i ys with
      | none => plain ()
      | some b => xs.any (missesIn b)
  | _ => plain ()

private theorem disjointRow_eq (u : Runtime) (xs ys : Rows Pat) :
    disjointRow u xs ys = xs.any (fun e => misses u.compare e ys) := by
  unfold disjointRow
  dsimp only
  split
  · split
    · rfl
    · split
      · rfl
      · rw [missesIn_eq]
  · rfl

def rowsApartIndexed (u : Runtime) (k : Kind) (xs ys : Rows Pat) : Bool :=
  (if k = .list then diagonalApart u.compare xs ys else xs.length != ys.length) ||
    disjointRow u xs ys

theorem rowsApartIndexed_eq (u : Runtime) (k : Kind) :
    rowsApartIndexed u k = rowsApart k u.compare := by
  funext xs ys
  rw [rowsApart_eq_fast, rowsApartIndexed, disjointRow_eq]
  rfl

def collApart (u : Runtime) (p q : Pat) : Bool :=
  match literal? u p with
  | some (k, r, xs) =>
    match rows? u k r q with
    | some ys => rowsApartIndexed u k xs ys
    | none => false
  | none => false

/-- The left cast factors through the source sort of the right one. -/
def castApart (u : Runtime) (h : Head) (ps : List Pat) (k : Head) (qs : List Pat) : Bool :=
  match h, ps, k, qs with
  | ⟨"inj", [a, t]⟩, [_], ⟨"inj", [v, t']⟩, [.app g _] =>
    decide (uniqueInjection u.sig = true ∧ t = t' ∧ a ≠ v ∧ v ≠ t ∧ a ≠ t ∧ u.cache.below a v = true ∧ u.cache.below v t = true ∧
      u.sig.profile? (injection a t).head = some ([a], t) ∧
      u.sig.profile? (injection v t).head = some ([v], t) ∧
      u.sig.profile? (injection a v).head = some ([a], v) ∧
      u.sig.sortOK [] a = true ∧ u.sig.sortOK [] v = true ∧
      u.cache.separate (injection a v).head g = true)
  | _, _, _, _ => false

/-- A concrete list exposes its first stored value, or the default when
    empty. A different observable item distinguishes arrays independently
    of how many trailing copies of the default are explicitly stored. -/
def arrayFirst? (u : Runtime) : List Pat → Option Pat
  | [l, _, d] => do
    let r ← u.cache.roles.val u.sig .list (← u.sig.result? l)
    let rows ← rows? u .list r l
    return (rows.head?.map Prod.fst).getD d
  | _ => none

def decompose (u : Runtime) (h : Head) (ps qs : List Pat) : Bool :=
  u.cache.injectiveEvidence h && (u.scalar.unrestricted h ||
    (selected u.rs Exec.Context.arrayIdentity == some "rest" &&
    (arrayFirst? u ps).any fun a => (arrayFirst? u qs).any fun b => u.apart a b))

mutual
  def apart (u : Runtime) : Pat → Pat → Bool
    | .app h ps, .app k qs =>
      u.apart (.app h ps) (.app k qs) || collApart u (.app h ps) (.app k qs) ||
        castApart u h ps k qs || castApart u k qs h ps ||
        (decide (h = k) && decompose u h ps qs && apartArgs u ps qs)
    | p, q => u.apart p q

  def apartArgs (u : Runtime) : List Pat → List Pat → Bool
    | p :: ps, q :: qs => apart u p q || apartArgs u ps qs
    | _, _ => false
end

def accept (u : Runtime) (p : Pat) : Bool :=
  decide (u.sig.result? p = some kSort ∧ p.every (P1.nodeOK u.sig []) = true ∧ single u p = true)

def compare (u : Runtime) (p q : Pat) : Option Bool :=
  if p == q || u.agree p q then some true
  else if apart u p q then some false else none

theorem compare_false (u : Runtime) (p q : Pat) (h : u.compare p q = some false) :
    compare u p q = some false := by
  obtain ⟨ne,neg,pos⟩ := (u.compare_false_iff p q).mp h
  have yes : apart u p q = true := by
    cases p <;> cases q <;> simp only [apart, pos, Bool.true_or]
  simp [compare, ne, neg, yes]

def index (u : Runtime) : Collections.Indexer (compare u) := fun p =>
  (u.index p).map fun i =>
    ⟨i.key, fun x y a b hx hy ne => compare_false u x y (i.apart x y a b hx hy ne)⟩

def equalUsing (u : Runtime) (test : Pat → Bool) (negated : Bool) (c : Call) : Result :=
  match c.args with
  | [p,q] =>
    if c.op.args = [kSort,kSort] ∧ domainName? u.sig c.op.result = some booleans.hook ∧
        test p = true ∧ test q = true then
      match compare u p q with
      | none => .unknown
      | some same => .value (.dv c.op.result (toString (answer negated same)))
    else .unknown
  | _ => .unknown

def equal (u : Runtime) := equalUsing u (accept u)

structure Values (u : Runtime) (choice : Choice) (M : Model) (ρ : Valuation M) where
  basis : Basis u choice M ρ
  library : Collections.Laws u.sig choice M
  atoms : Items M ρ (u.accept item) u.compare

structure Facts (u : Runtime) (choice : Choice) (M : Model) (ρ : Valuation M)
    extends Values u choice M ρ where
  casts : M.InjectionLaws u.sig

theorem rows_value (f : Values u choice M ρ) {k : Kind} {r : Roles} (g : Algebra M k r)
    {p : Pat} {rows : Rows Pat} (hit : rows? u k r p = some rows) :
    Ready k (fun q => u.accept item q = true) rows ∧ Valid k (liftRows f.atoms.value rows) ∧
      Value M ρ p (g.pack (liftRows f.atoms.value rows)) := by
  unfold rows? at hit
  split at hit
  next found =>
    split at hit
    next ok =>
      obtain rfl := Option.some.inj hit
      obtain ⟨ready, value⟩ := read_sound g f.atoms found
      have valid := (status_sound f.atoms ready ok).mp rfl
      exact ⟨ready, valid, fun z => (value z).trans (and_iff_right valid)⟩
    next => contradiction
  next => contradiction

theorem literal_sound {p : Pat} {k : Kind} {r : Roles} {rows : Rows Pat}
    (hit : literal? u p = some (k, r, rows)) :
    (∃ s, roles? u.sig k s = some r) ∧ rows? u k r p = some rows := by
  unfold literal? at hit
  rw [u.cache.roles.property] at hit
  split at hit
  · contradiction
  next s _ =>
    obtain ⟨k', _, found⟩ := List.exists_of_findSome?_eq_some hit
    split at found
    next r' role =>
      obtain ⟨rows', got, eq⟩ := Option.map_eq_some_iff.mp found
      cases eq
      exact ⟨⟨_, role⟩, got⟩
    next => contradiction

mutual
  theorem valueWith (f : Values u choice M ρ) {extra : Head → List Pat → Bool}
      (sound : ∀ h ps, extra h ps = true → ∃ x, Value M ρ (.app h ps) x) {p : Pat}
      (typed : p.every (P1.nodeOK u.sig []) = true) (accepted : singleWith u extra p = true) :
      ∃ x, Value M ρ p x := by
    cases p with
    | app h ps =>
      rw [singleWith] at accepted
      rcases Bool.or_eq_true_iff.mp accepted with plain | written
      · obtain ⟨ts, s, profile, args, children⟩ := Exec.Context.app_profile typed
        obtain ⟨head, every⟩ := Bool.and_eq_true_iff.mp plain
        have kids : ∀ p ∈ ps, singleWith u extra p = true := List.all_eq_true.mp every
        obtain ⟨xs, vals⟩ := valuesWith f sound children kids
        have tuple := f.basis.sorted.args_of_every ps ts children args ρ f.basis.typed xs
          ((vals _).mpr rfl)
        obtain ⟨x, rel, only⟩ := M.functional_unique (f.basis.laws.heads.1 _ profile head) tuple
        refine ⟨x, ?_⟩
        intro z
        rw [Model.denotes, Model.denote, Head.subst_id]
        constructor
        · rintro ⟨ys, hy, hz⟩
          rw [← (vals ys).mp hy] at hz
          exact (only z hz).symm
        · rintro rfl
          exact ⟨xs, (vals _).mpr rfl, rel⟩
      · exact sound h ps written
    | var x =>
      exact f.basis.value typed (by simpa [singleWith, Runtime.single, Pat.fold] using accepted)
    | dv s t =>
      exact f.basis.value typed (by simpa [singleWith, Runtime.single, Pat.fold] using accepted)
    | _ => simp [singleWith] at accepted

  theorem valuesWith (f : Values u choice M ρ) {extra : Head → List Pat → Bool}
      (sound : ∀ h ps, extra h ps = true → ∃ x, Value M ρ (.app h ps) x) {ps : List Pat}
      (typed : ∀ p ∈ ps, p.every (P1.nodeOK u.sig []) = true)
      (accepted : ∀ p ∈ ps, singleWith u extra p = true) :
      ∃ xs, ∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ xs = ys := by
    cases ps with
    | nil => exact ⟨[], fun _ => eq_comm⟩
    | cons p ps =>
      obtain ⟨x, val⟩ := valueWith f sound (typed p (.head _)) (accepted p (.head _))
      obtain ⟨xs, vals⟩ := valuesWith f sound (ps := ps) (fun a h => typed a (.tail _ h))
        (fun a h => accepted a (.tail _ h))
      refine ⟨x :: xs, ?_⟩
      intro ys
      rw [Model.denoteArgs]
      constructor
      · rintro ⟨z, zs, rfl, hz, hs⟩
        rw [(val z).mp hz, (vals zs).mp hs]
      · rintro rfl
        exact ⟨x, xs, rfl, (val _).mpr rfl, (vals _).mpr rfl⟩
end

theorem value (f : Values u choice M ρ) {p : Pat}
    (typed : p.every (P1.nodeOK u.sig []) = true) (accepted : single u p = true) :
    ∃ x, Value M ρ p x := by
  refine valueWith f ?_ typed accepted
  intro h ps written
  obtain ⟨⟨k, r, rows⟩, hit⟩ := Option.isSome_iff_exists.mp written
  obtain ⟨⟨_, role⟩, got⟩ := literal_sound hit
  obtain ⟨g⟩ := f.library.ops role
  exact ⟨_, (rows_value f g.toAlgebra got).2.2⟩

theorem zip_values {α β : Type} (v : α → β) {xs ys : Rows α}
    (same : liftRows v xs = liftRows v ys) : ∀ e ∈ xs.zip ys, v e.1.1 = v e.2.1 := by
  induction xs generalizing ys with
  | nil => exact fun _ h => nomatch h
  | cons a xs ih =>
    cases ys with
    | nil => exact fun _ h => nomatch h
    | cons b ys =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      intro e he
      rcases List.mem_cons.mp he with rfl | rest
      · exact (Prod.mk.inj head).1
      · exact ih tail e rest

theorem rowsApart_sound {k : Kind} (a : Items M ρ (u.accept item) u.compare) {xs ys : Rows Pat}
    (rx : Ready k (fun q => u.accept item q = true) xs)
    (ry : Ready k (fun q => u.accept item q = true) ys)
    (ok : rowsApart k u.compare xs ys = true)
    (perm : (liftRows a.value xs).Perm (liftRows a.value ys))
    (list : k = .list → liftRows a.value xs = liftRows a.value ys) : False := by
  unfold rowsApart at ok
  rcases Bool.or_eq_true_iff.mp ok with first | entry
  · rcases Bool.or_eq_true_iff.mp first with size | place
    · have eq := perm.length_eq
      rw [Collections.liftRows_length, Collections.liftRows_length] at eq
      exact (bne_iff_ne.mp size) eq
    · obtain ⟨isList, hit⟩ := Bool.and_eq_true_iff.mp place
      obtain ⟨e, he, test⟩ := List.any_eq_true.mp hit
      have left := rx e.1 (List.of_mem_zip he).1
      have right := ry e.2 (List.of_mem_zip he).2
      have eq := zip_values a.value (list (of_decide_eq_true isList)) e he
      exact Bool.false_ne_true ((a.reflects _ _ left.1 right.1 false (eq_of_beq test)).mpr eq)
  · obtain ⟨e, he, all⟩ := List.any_eq_true.mp entry
    have mem : (a.value e.1, a.value e.2) ∈ liftRows a.value ys :=
      perm.mem_iff.mp (List.mem_map.mpr ⟨e, he, rfl⟩)
    obtain ⟨g, hg, eq⟩ := List.mem_map.mp mem
    obtain ⟨key, val⟩ := Prod.mk.inj eq
    have left := rx e he
    have right := ry g hg
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all g hg) with test | test
    · exact Bool.false_ne_true
        ((a.reflects _ _ left.1 right.1 false (eq_of_beq test)).mpr key.symm)
    · exact Bool.false_ne_true
        ((a.reflects _ _ left.2.1 right.2.1 false (eq_of_beq test)).mpr val.symm)

theorem collApart_sound (f : Facts u choice M ρ) {p q : Pat} (ok : collApart u p q = true)
    (z : M.Val) (hp : M.denotes ρ p z) (hq : M.denotes ρ q z) : False := by
  unfold collApart at ok
  simp only [rowsApartIndexed_eq] at ok
  split at ok
  next k r xs hit =>
    split at ok
    next ys other =>
      obtain ⟨⟨_, role⟩, got⟩ := literal_sound hit
      obtain ⟨g⟩ := f.library.ops role
      obtain ⟨rx, vx, px⟩ := rows_value f.toValues g.toAlgebra got
      obtain ⟨ry, vy, py⟩ := rows_value f.toValues g.toAlgebra other
      have same := ((px z).mp hp).trans ((py z).mp hq).symm
      obtain ⟨perm, list⟩ := g.faithful _ _ (f.atoms.ready rx) vx (f.atoms.ready ry) vy same
      exact rowsApart_sound f.atoms rx ry ok perm list
    next => contradiction
  next => contradiction

theorem castApart_sound (f : Facts u choice M ρ) {h k : Head} {ps qs : List Pat} {s : KSort}
    (left : (Pat.app h ps).every (P1.nodeOK u.sig []) = true)
    (right : (Pat.app k qs).every (P1.nodeOK u.sig []) = true)
    (sp : u.sig.result? (.app h ps) = some s) (sq : u.sig.result? (.app k qs) = some s)
    (ok : castApart u h ps k qs = true) (z : M.Val)
    (hp : M.denotes ρ (.app h ps) z) (hq : M.denotes ρ (.app k qs) z) : False := by
  unfold castApart at ok
  split at ok
  next a t p v t' g rest =>
    obtain ⟨unique, rfl, av, vt, at', e1, e2, pat, pvt, pav, oka, okv, sep⟩ := of_decide_eq_true ok
    have bav := f.basis.laws.heads.2.2.2.2 a v e1
    have bvt := f.basis.laws.heads.2.2.2.2 v t e2
    obtain ⟨ts, ph, _, args, kids⟩ := P1.checked_app left sp
    obtain ⟨us, pk, _, more, others⟩ := P1.checked_app right sq
    obtain ⟨e, e'⟩ := Prod.mk.inj (Option.some.inj (pat.symm.trans ph))
    subst e e'
    obtain ⟨e, _⟩ := Prod.mk.inj (Option.some.inj (pvt.symm.trans pk))
    subst e
    have sortP := (P1.checked_args_cons args).1
    have sortQ := (P1.checked_args_cons more).1
    have nodesQ := others _ (.head _)
    rw [Model.denotes, Model.app_unary, Head.subst_id] at hp hq
    obtain ⟨x, hx, relx⟩ := hp
    obtain ⟨w, hw, relw⟩ := hq
    have cx : M.carrier a x :=
      f.basis.sorted.of_every _ _ (kids _ (.head _)) sortP ρ f.basis.typed x hx
    have cw : M.carrier v w := f.basis.sorted.of_every _ _ nodesQ sortQ ρ f.basis.typed w hw
    have tx : M.TypedArgs (injection a v).args [x] := ⟨cx, trivial⟩
    obtain ⟨y, rely, relz⟩ := (f.casts.triangle a v t bav bvt unique av vt at' x z cx).mp relx
    have grounds : (injection a v).head.sorts.all (u.sig.sortOK []) = true :=
      Bool.and_eq_true_iff.mpr ⟨oka, Bool.and_eq_true_iff.mpr ⟨okv, rfl⟩⟩
    have cy : M.carrier v y := f.basis.sorted.symbols _ _ _ pav grounds _ tx _ rely
    have ty : M.TypedArgs (injection v t).args [y] := ⟨cy, trivial⟩
    have eq := f.casts.mono v t bvt unique [y] [w] ty ⟨cw, trivial⟩ z relz relw
    obtain rfl := (List.cons.inj eq).1
    obtain ⟨vs, pg, gs, gargs, gkids⟩ := P1.checked_app nodesQ sortQ
    rw [Model.denote, Head.subst_id] at hw
    obtain ⟨ws, dws, relg⟩ := hw
    have tw := f.basis.sorted.args_of_every rest vs gkids gargs ρ f.basis.typed ws dws
    exact f.basis.laws.heads.2.2.1 (injection a v) ⟨g, vs, v⟩ ⟨pav, grounds⟩ ⟨pg, gs⟩ rfl sep y
      ⟨[x], tx, rely⟩ ⟨ws, tw, relg⟩
  next => contradiction

mutual
  theorem apart_sound (f : Facts u choice M ρ) {p q : Pat} {s : KSort}
      (left : p.every (P1.nodeOK u.sig []) = true)
      (right : q.every (P1.nodeOK u.sig []) = true)
      (sp : u.sig.result? p = some s) (sq : u.sig.result? q = some s)
      (ok : apart u p q = true) (z : M.Val)
      (hp : M.denotes ρ p z) (hq : M.denotes ρ q z) : False := by
    cases p with
    | app h ps =>
      cases q with
      | app k qs =>
        rw [apart] at ok
        simp only [Bool.or_eq_true] at ok
        rcases ok with (((base | written) | cast) | cast) | args
        · exact f.basis.apart left right sp sq base z hp hq
        · exact collApart_sound f written z hp hq
        · exact castApart_sound f left right sp sq cast z hp hq
        · exact castApart_sound f right left sq sp cast z hq hp
        · obtain ⟨test, sep⟩ := Bool.and_eq_true_iff.mp args
          obtain ⟨head, inj⟩ := Bool.and_eq_true_iff.mp test
          obtain rfl := of_decide_eq_true head
          obtain ⟨ts, ph, hs, typedP, kids⟩ := P1.checked_app left sp
          obtain ⟨us, pk, _, typedQ, others⟩ := P1.checked_app right sq
          obtain rfl : ts = us := (Prod.mk.inj (Option.some.inj (ph.symm.trans pk))).1
          rw [Model.denotes, Model.denote, Head.subst_id] at hp hq
          obtain ⟨xs, dx, x⟩ := hp
          obtain ⟨zs, dz, y⟩ := hq
          have tx := f.basis.sorted.args_of_every ps ts kids typedP ρ f.basis.typed xs dx
          have tz := f.basis.sorted.args_of_every qs ts others typedQ ρ f.basis.typed zs dz
          obtain rfl := f.basis.laws.heads.2.1 ⟨h, ts, s⟩ ⟨ph, hs⟩
            (Bool.and_eq_true_iff.mp inj).1 xs zs tx tz z x y
          exact apartArgs_sound f kids others typedP typedQ sep xs dx dz
      | _ => exact f.basis.apart left right sp sq (by rw [apart] at ok <;> first | exact ok | (intros; contradiction)) z hp hq
    | _ => exact f.basis.apart left right sp sq (by rw [apart] at ok <;> first | exact ok | (intros; contradiction)) z hp hq

  theorem apartArgs_sound (f : Facts u choice M ρ) {ps qs : List Pat} {ts : List KSort}
      (left : ∀ p ∈ ps, p.every (P1.nodeOK u.sig []) = true)
      (right : ∀ q ∈ qs, q.every (P1.nodeOK u.sig []) = true)
      (sp : P1.argumentsOK u.sig ps ts = true) (sq : P1.argumentsOK u.sig qs ts = true)
      (ok : apartArgs u ps qs = true) (xs : List M.Val)
      (hp : M.denoteArgs KSort.var ρ ps xs) (hq : M.denoteArgs KSort.var ρ qs xs) : False := by
    cases ps with
    | nil => simp [apartArgs] at ok
    | cons p ps =>
      cases qs with
      | nil => simp [apartArgs] at ok
      | cons q qs =>
        cases ts with
        | nil => simp [P1.argumentsOK] at sp
        | cons t ts =>
          obtain ⟨pType, pt⟩ := P1.checked_args_cons sp
          obtain ⟨qType, qt⟩ := P1.checked_args_cons sq
          rw [Model.denoteArgs] at hp hq
          obtain ⟨v, vs, rfl, pv, pvs⟩ := hp
          obtain ⟨w, ws, eq, qw, qws⟩ := hq
          cases eq
          rw [apartArgs, Bool.or_eq_true] at ok
          rcases ok with a | tail
          · exact apart_sound f (left p (.head _)) (right q (.head _)) pType qType a _ pv qw
          · exact apartArgs_sound f (fun y h => left y (.tail _ h))
              (fun y h => right y (.tail _ h)) pt qt tail _ pvs qws
end

theorem accepted (f : Facts u choice M ρ) {p : Pat} (ok : accept u p = true) :
    ∃ x, M.carrier kSort x ∧ Value M ρ p x := by
  obtain ⟨sort, typed, one⟩ := of_decide_eq_true ok
  obtain ⟨x, val⟩ := value f.toValues typed one
  exact ⟨x, f.basis.sorted.of_every p kSort typed sort ρ f.basis.typed x ((val _).mpr rfl), val⟩

theorem compare_typed (f : Facts u choice M ρ) {p q : Pat} {x y : M.Val} {result : Bool}
    {s : KSort} (sp : u.sig.result? p = some s) (sq : u.sig.result? q = some s)
    (hp : p.every (P1.nodeOK u.sig []) = true) (hq : q.every (P1.nodeOK u.sig []) = true)
    (ok : compare u p q = some result) (px : Value M ρ p x) (qy : Value M ρ q y) :
    result = true ↔ x = y := by
  unfold compare at ok
  split at ok
  next eq =>
    refine ⟨fun _ => (px y).mp ?_, fun _ => (Option.some.inj ok).symm⟩
    have hy := (qy y).mpr rfl
    rcases Bool.or_eq_true_iff.mp eq with same | agree
    · rw [eq_of_beq same]; exact hy
    · exact (f.basis.agree agree y).mpr hy
  next =>
    split at ok
    next sep =>
      rw [← Option.some.inj ok]
      refine ⟨fun h => by contradiction, ?_⟩
      intro eq
      subst y
      exact False.elim (apart_sound f hp hq sp sq sep x ((px x).mpr rfl) ((qy x).mpr rfl))
    next => contradiction

theorem compare_sound (f : Facts u choice M ρ) {p q : Pat} {x y : M.Val} {result : Bool}
    (lp : accept u p = true) (lq : accept u q = true)
    (ok : compare u p q = some result) (px : Value M ρ p x) (qy : Value M ρ q y) :
    result = true ↔ x = y := by
  obtain ⟨sp, hp, _⟩ := of_decide_eq_true lp
  obtain ⟨sq, hq, _⟩ := of_decide_eq_true lq
  exact compare_typed f sp sq hp hq ok px qy

open Collections (named_for) in
theorem equalUsing_correct {c : Call} {test : Pat → Bool}
    (single : ∀ p, test p = true → u.sig.result? p = some kSort ∧
      p.every (P1.nodeOK u.sig []) = true ∧ ∃ x, M.carrier kSort x ∧ Value M ρ p x)
     (f : Facts u choice M ρ) (laws : Operations u.sig M)
    (checked : CheckedCall u.sig c) {negated : Bool} (key : c.key = name negated) :
    CorrectResult M ρ c (equalUsing u test negated c) := by
  unfold equalUsing
  split
  next p q args =>
    split
    next yes =>
      obtain ⟨types, out, lp, lq⟩ := yes
      obtain ⟨sp,hp,x, tx, vx⟩ := single p lp
      obtain ⟨sq,hq,y, ty, vy⟩ := single q lq
      obtain ⟨r⟩ := f.basis.laws.scalar.bools _ checked.output out
      cases result : compare u p q with
      | none => exact True.intro
      | some same =>
        have eq := compare_typed f sp sq hp hq result vx vy
        have val := laws.equality negated _ _ (named_for checked types rfl key) out r x y tx ty
          same eq
        intro z
        rw [args]
        exact (vx.binary vy _ z).trans ((val z).trans
          ((Scalar.Spells.printBool (answer negated same)).denotes r ρ z).symm)
    next => exact True.intro
  next => exact True.intro

theorem equal_correct {c : Call} (f : Facts u choice M ρ) (laws : Operations u.sig M)
    (checked : CheckedCall u.sig c) {negated : Bool} (key : c.key = name negated) :
    CorrectResult M ρ c (equal u negated c) := by
  refine equalUsing_correct (test := accept u) ?_ f laws checked key
  intro p ok
  obtain ⟨sort,typed,_⟩ := of_decide_eq_true ok
  exact ⟨sort,typed,accepted f ok⟩

def host (cache : Cache) : Host := fun sig rs c =>
  let u : Runtime := ⟨sig, rs, cache⟩
  if c.key = name false then equal u false c
  else if c.key = name true then equal u true c
  else .unknown

def plugin (cache : Cache) : Plugin :=
  ⟨fun sig choice M => (Laws cache sig choice M ∧ Operations sig M) ∧
    Collections.Laws sig choice M ∧ M.InjectionLaws sig, host cache⟩

theorem plugin_sound (cache : Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change (Laws cache sig choice M ∧ Operations sig M) ∧
    Collections.Laws sig choice M ∧ M.InjectionLaws sig at laws
  let u : Runtime := ⟨sig, rs, cache⟩
  obtain ⟨atoms⟩ := reader_sound cache sig rs choice ext M sorted laws.1.1 ρ typed
  have f : Facts u choice M ρ := ⟨⟨⟨ext, laws.1.1, sorted, typed⟩, laws.2.1, atoms⟩, laws.2.2⟩
  have checked := CheckedCall.of_call laws.1.1.scalar.index ok
  change CorrectResult M ρ c (host cache sig rs c)
  unfold host
  split
  next key => exact equal_correct (negated := false) f laws.1.2 checked key
  next =>
    split
    next key => exact equal_correct (negated := true) f laws.1.2 checked key
    next => exact True.intro

end KoreLean.Builtin.Equality.Deep
