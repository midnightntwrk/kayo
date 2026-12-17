import KoreLean.Builtins.RangeMap.Ranges

/-! The matcher asks a collection host for the meet of a pattern with a
    closed term as `concat(unit, p ∧ q)`, after `concat(unit, q)` has come
    back as `q`. Two map terms that part at a key share no element, which
    is the empty answer. -/

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (Roles Value item named_for)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def clash (u : Runtime) (xs ys : List Segment) (k : Int) : Bool :=
  match search xs k, search ys k with
  | some x, some y => u.cmp x.payload y.payload == some false
  | some _, none => true
  | none, some _ => true
  | none, none => false

theorem clash_sound (b : Basis u choice M ρ) {xs ys : List Segment} (left : Prepared u xs)
    (right : Prepared u ys) {k : Int} (ok : u.clash xs ys k = true) :
    ¬ ∀ y, Binds (materialize b.atoms.value xs) k y ↔ Binds (materialize b.atoms.value ys) k y := by
  intro same
  unfold clash at ok
  split at ok
  next x y at_x at_y =>
    obtain ⟨mx, bx⟩ := hit b.atoms.value at_x
    obtain ⟨my, by_⟩ := hit b.atoms.value at_y
    have equal := Binds.unique (right.good b).1 ((same _).mp bx) by_
    have test := b.atoms.reflects _ _ (left.2 x mx).2 (right.2 y my).2 _ (eq_of_beq ok)
    exact Bool.false_ne_true (test.mpr equal)
  next x at_x at_y =>
    exact miss b.atoms.value at_y ⟨_, (same _).mp (hit b.atoms.value at_x).2⟩
  next y at_x at_y =>
    exact miss b.atoms.value at_x ⟨_, (same _).mpr (hit b.atoms.value at_y).2⟩
  next => contradiction

/-- The keys at and beside each bound of a pair, where two maps can part. -/
def cuts (xs : List Segment) : List Int :=
  xs.flatMap fun x => [x.lo - 1, x.lo, x.hi - 1, x.hi]

def differ (u : Runtime) (xs ys : List Segment) : Bool :=
  (cuts xs ++ cuts ys).any (u.clash xs ys)

def concat (u : Runtime) (c : Call) : Result :=
  match roles? u.sig c.op.result with
  | none => .unknown
  | some r =>
    match c.args with
    | [.app unit [], .bin .conj s p q] =>
      if c.op.head = r.concat ∧ unit = r.unit then
        match u.read r p, u.read r q with
        | some (some xs), some (some ys) => if u.differ xs ys then .value (.bot s) else .unknown
        | _, _ => .unknown
      else .unknown
    | [.app unit [], q] =>
      if c.op.head = r.concat ∧ unit = r.unit then
        match u.read r q with
        | some (some _) => .singleton q
        | _ => u.normalize c
      else u.normalize c
    | _ => u.normalize c

theorem concat_correct (b : Basis u choice M ρ) : CorrectResult M ρ c (u.concat c) := by
  unfold concat
  cases role : roles? u.sig c.op.result with
  | none => exact True.intro
  | some r =>
    obtain ⟨g⟩ := b.laws.library _ (roles_sound role).1
    dsimp only
    split
    next unit s p q args =>
      split
      next heads =>
        cases left : u.read r p with
        | none => exact True.intro
        | some xs =>
          cases right : u.read r q with
          | none => cases xs <;> exact True.intro
          | some ys =>
            cases xs with
            | none => exact True.intro
            | some xs =>
              cases ys with
              | none => exact True.intro
              | some ys =>
                dsimp only
                split
                next apart =>
                  obtain ⟨k, _, at_k⟩ := List.any_eq_true.mp apart
                  obtain ⟨px, vx⟩ := read_sound b g left
                  obtain ⟨py, vy⟩ := read_sound b g right
                  have ne := g.distinct _ _ (px.good b) (py.good b) k (clash_sound b px py at_k)
                  intro z
                  rw [args]
                  constructor
                  · intro hz
                    rw [Model.denotes, Model.app_binary] at hz
                    obtain ⟨_, w, _, hw, _⟩ := hz
                    simp only [Model.denote, Model.binary] at hw
                    exact False.elim (ne (((vx w).mp hw.1).trans ((vy w).mp hw.2).symm))
                  · intro hz
                    simp only [Model.denotes, Model.denote] at hz
                next => exact True.intro
      next => exact True.intro
    next unit q other args =>
      split
      next heads =>
        cases rows : u.read r q with
        | none => exact normalize_correct b
        | some ys =>
          cases ys with
          | none => exact normalize_correct b
          | some ys =>
            obtain ⟨ready, vq⟩ := read_sound b g rows
            have joined := single_join (empty b g) ⟨ready, vq⟩ (by simpa using ready.1)
            rw [← heads.1, ← heads.2, ← args] at joined
            exact ⟨fun z => (joined.2 z).trans (vq z).symm, _, fun y => (joined.2 y).trans eq_comm⟩
      next => exact normalize_correct b
    next => exact normalize_correct b

/-- Share a residual choice across two presentations of the same pair
    of intervals. Keep the larger lower bound first. Both presentations
    must decode, and their complete bindings must agree up to permutation. -/
def pairChoice (u : Runtime) (r : Roles) (c : Call) (p : Pat) (x y : Segment) : Result :=
  match p with
  | .app h [l,t] =>
    if h = r.concat ∧ x.lo < y.lo ∧ u.read r (.app h [t,l]) = some (some [y,x])
    then .singleton (.app c.op.head [.app h [t,l]])
    else .singleton (.app c.op.head c.args)
  | _ => .singleton (.app c.op.head c.args)

theorem pairChoice_correct (b : Basis u choice M ρ) {r : Roles}
    (g : Operations u.sig u.source choice M r) {p : Pat} {x y : Segment}
    (named : Collections.Named u.sig c.op.head [r.sort] item "RANGEMAP.choice")
    (args : c.args = [p]) (rows : u.read r p = some (some [x,y])) :
    CorrectResult M ρ c (u.pairChoice r c p x y) := by
  obtain ⟨ready,val⟩ := read_sound b g rows
  have good := ready.good b
  have self : CorrectResult M ρ c (.singleton (.app c.op.head c.args)) := by
    obtain ⟨a,law,_⟩ := g.sameChoice _ named _ _ good good (by simp [materialize]) (.refl _)
    refine ⟨fun _ => Iff.rfl,a,fun z => ?_⟩
    rw [args]
    exact (val.unary _ z).trans ((law z).trans eq_comm)
  unfold pairChoice
  split
  next h l t =>
    split
    next ok =>
      obtain ⟨other,val'⟩ := read_sound b g ok.2.2
      obtain ⟨a,left,right⟩ := g.sameChoice _ named _ _ good (other.good b)
        (by simp [materialize]) ((List.Perm.swap y x []).map _)
      have full : Value M ρ (.app c.op.head c.args) a := by
        rw [args]
        exact fun z => (val.unary _ z).trans (left z)
      exact ⟨fun z => (full z).trans ((val'.unary _ z).trans (right z)).symm,
        a,fun z => (full z).trans eq_comm⟩
    next => exact self
  next => exact self

/-- t469: choice has no value at the map that binds no key under
    empty-no-value, and under choice-key it is the key of a map of one. -/
def pick (u : Runtime) (c : Call) (s : KSort) (p : Pat) : Result :=
  match roles? u.sig s with
  | none => .unknown
  | some r =>
    if c.op.result = item then
      match u.read r p with
      | some (some []) =>
        if (emptyChoice.key,"empty-no-value") ∈ u.rs then .undefined else .unknown
      | some (some [x]) =>
        if x.hi = x.lo + 1 ∧ (choiceKind.key,"choice-key") ∈ u.rs ∧
            Origin u.sig integers u.source then .value (u.numeral x.lo)
        else .unknown
      | some (some [x,y]) => u.pairChoice r c p x y
      | _ => .unknown
    else .unknown

theorem pick_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s : KSort} {p : Pat} (hook : c.key = "RANGEMAP.choice")
    (types : c.op.args = [s]) (args : c.args = [p]) :
    CorrectResult M ρ c (u.pick c s p) := by
  unfold pick
  cases role : roles? u.sig s with
  | none => exact True.intro
  | some r =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨g⟩ := b.laws.library _ known
    dsimp only
    split
    next output =>
      subst s
      have named := named_for checked types output hook
      split
      next rows =>
        split
        next active =>
          obtain ⟨_, value⟩ := read_sound b g rows
          rintro ⟨z,hz⟩
          rw [args] at hz
          exact g.choiceMissing (b.selected _ _ active) _ named z ((value.unary _ z).mp hz)
        next => exact True.intro
      next x rows =>
        split
        next ok =>
          obtain ⟨one, active, origin⟩ := ok
          obtain ⟨ready, value⟩ := read_sound b g rows
          obtain ⟨a, pa, ka⟩ := numeral_sound b origin x.lo
          have proper := (ready.2 x (.head _)).1
          have law := g.choiceKey (b.selected _ _ active) _ named _ (ready.good b) x.lo a ka
            (fun m => ⟨fun ⟨_, y, hy, hold, _⟩ => by
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
                rw [List.mem_singleton.mp he] at hold
                have lower : x.lo ≤ m := hold.1
                have upper : m < x.hi := hold.2
                omega,
              fun at_lo => ⟨_, held b.atoms.value (.head _) (at_lo ▸ ⟨Int.le_refl _, proper⟩)⟩⟩)
          intro z
          rw [args]
          exact (value.unary _ z).trans ((law z).trans (pa.2 z).symm)
        next => exact True.intro
      next x y rows => exact pairChoice_correct b g named args rows
      next => exact True.intro
    next => exact True.intro

end KoreLean.Builtin.RangeMap.Runtime

/-! t736 and t566 where the text states one answer: keys of a map whose
    keys form one run, keys_list and values at the empty map and at one
    pair, values at two pairs of one value, and choice at a map of one key
    (t469 under choice-key). A list of two or more entries whose order the
    text leaves open is left unread. -/

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (Roles Value item named_for)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def boxed (u : Runtime) (h : Head) (lo hi : Int) : Pat :=
  .app (injection rangeSort item).head [.app h [u.numeral lo,u.numeral hi]]

theorem boxed_sound (b : Basis u choice M ρ) {r : Roles}
    (g : Operations u.sig u.source choice M r) (origin : Origin u.sig integers u.source)
    {h : Head} (mark : rangeHead u.sig u.rs h = true) (lo hi : Int) :
    ∃ a d, Key u.sig u.source M lo a ∧ Key u.sig u.source M hi d ∧
      ∀ e, M.denotes ρ (u.boxed h lo hi) e ↔ Boxed M (g.interval a d) e := by
  obtain ⟨a, pa, ka⟩ := numeral_sound b origin lo
  obtain ⟨d, pd, kd⟩ := numeral_sound b origin hi
  have left : Value M ρ (u.numeral lo) a := pa.2
  have right : Value M ρ (u.numeral hi) d := pd.2
  have range : Value M ρ (.app h [u.numeral lo,u.numeral hi]) (g.interval a d) :=
    fun z => (left.binary right _ z).trans
      (g.constructorGraph h (rangeHead_sound b.selected mark) _ _ pa.1 pd.1 z)
  exact ⟨a, d, ka, kd, fun e => range.unary _ e⟩

private def rawSpan? (u : Runtime) (xs : List Segment) : Option (Int × Int × Pat) :=
  match xs with
  | [] => none
  | [x] => some (x.lo, x.hi, x.payload)
  | x :: _ =>
    if (adjacency.key,"merged") ∈ u.rs then do
      let lo ← u.descend xs x.payload (xs.length + 1) x.lo
      let hi ← u.climb xs x.payload (xs.length + 1) x.hi
      guard (xs.all fun e => decide (lo ≤ e.lo ∧ e.hi ≤ hi))
      return (lo, hi, x.payload)
    else none

/-- A run always contains at least one key, even when called before
    preparation of the segments has been checked. -/
def span? (u : Runtime) (xs : List Segment) : Option (Int × Int × Pat) :=
  (rawSpan? u xs).filter fun span => decide (span.1 < span.2.1)

theorem span_proper {xs : List Segment} {lo hi : Int} {v : Pat}
    (ok : u.span? xs = some (lo, hi, v)) : lo < hi :=
  of_decide_eq_true (Option.filter_eq_some_iff.mp ok).2

theorem span_sound (b : Basis u choice M ρ) {xs : List Segment} (ready : Prepared u xs)
    {lo hi : Int} {v : Pat} (ok : u.span? xs = some (lo, hi, v)) :
    lo < hi ∧ (materialize b.atoms.value xs = [⟨lo,hi,b.atoms.value v⟩] ∨
      (choice adjacency.key = "merged" ∧ ∀ m w, Binds (materialize b.atoms.value xs) m w ↔
        lo ≤ m ∧ m < hi ∧ w = b.atoms.value v)) := by
  refine ⟨span_proper ok,?_⟩
  replace ok := (Option.filter_eq_some_iff.mp ok).1
  unfold rawSpan? at ok
  split at ok
  next => contradiction
  next x =>
    obtain ⟨rfl, rfl, rfl⟩ : x.lo = lo ∧ x.hi = hi ∧ x.payload = v := by
      have eq := Option.some.inj ok
      exact ⟨congrArg (·.1) eq, congrArg (·.2.1) eq, congrArg (·.2.2) eq⟩
    exact .inl rfl
  next x rest _ =>
    split at ok
    next merged =>
      obtain ⟨bottom, down, more⟩ := CheckedCall.bind_some ok
      obtain ⟨top, up, more⟩ := CheckedCall.bind_some more
      obtain ⟨inside, out⟩ := CheckedCall.guard_some more
      obtain ⟨rfl, rfl, rfl⟩ : bottom = lo ∧ top = hi ∧ x.payload = v := by
        have eq := Option.some.inj out
        exact ⟨congrArg (·.1) eq, congrArg (·.2.1) eq, congrArg (·.2.2) eq⟩
      have mem : x ∈ x :: rest := .head _
      have accept := (ready.2 x mem).2
      obtain ⟨under, low, _⟩ := descend_sound b ready accept (hi := x.hi) down
        (fun m a d => held b.atoms.value mem ⟨a, d⟩)
      obtain ⟨above, all, _⟩ := climb_sound b ready accept up low
      refine Or.inr ⟨b.selected _ _ merged, fun m w => ⟨?_, ?_⟩⟩
      · intro bound
        obtain ⟨y, hy, hold, _⟩ := id bound
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        obtain ⟨from_, to⟩ := of_decide_eq_true (List.all_eq_true.mp inside e he)
        have lower : bottom ≤ m := Int.le_trans from_ hold.1
        have upper : m < top := Int.lt_of_lt_of_le hold.2 to
        exact ⟨lower, upper, Binds.unique (ready.good b).1 bound (all m lower upper)⟩
      · rintro ⟨lower, upper, rfl⟩
        exact all m lower upper
    next => contradiction

def keys (u : Runtime) (c : Call) (s : KSort) (p : Pat) : Result :=
  match roles? u.sig s, Collections.roles? u.sig .set c.op.result with
  | some r, some t =>
    match u.read r p with
    | some (some []) => .value (.app t.unit [])
    | some (some xs) =>
      if u.boxing = true ∧ Origin u.sig integers u.source then
        match u.pairing, u.span? xs with
        | some h, some (lo, hi, _) => .value (.app t.elem [u.boxed h lo hi])
        | _, _ => .unknown
      else .unknown
    | _ => .unknown
  | _, _ => .unknown

theorem keys_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s : KSort} {p : Pat} (hook : c.key = "RANGEMAP.keys")
    (types : c.op.args = [s]) (args : c.args = [p]) :
    CorrectResult M ρ c (u.keys c s p) := by
  unfold keys
  split
  next r t role set =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨library, out⟩ := Collections.roles_sound set
    obtain ⟨g⟩ := b.laws.library _ known
    subst s
    have named := named_for checked types out.symm hook
    split
    next rows =>
      obtain ⟨_, value⟩ := read_sound b g rows
      intro z
      rw [args]
      refine (value.unary _ z).trans ((g.keysEmpty _ t library named z).trans ?_)
      rw [Model.denotes, Model.app_nullary, Head.subst_id]
    next xs _ rows =>
      obtain ⟨ready, value⟩ := read_sound b g rows
      split
      next ok =>
        obtain ⟨boxes, origin⟩ := ok
        split
        next h lo hi v head run =>
          obtain ⟨below, _⟩ := boxing_sound b boxes
          obtain ⟨a, d, ka, kd, box⟩ := boxed_sound b g origin (List.find?_some head) lo hi
          obtain ⟨proper, span⟩ := span_sound b ready run
          have law := g.keysRun below _ t library named _ (ready.good b) lo hi _
            proper span a d ka kd
          intro z
          rw [args]
          refine (value.unary _ z).trans ((law z).trans ?_)
          rw [Model.denotes, Model.app_unary, Head.subst_id]
          exact ⟨fun ⟨e, he, rel⟩ => ⟨e, (box e).mpr he, rel⟩,
            fun ⟨e, he, rel⟩ => ⟨e, (box e).mp he, rel⟩⟩
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def keysList (u : Runtime) (c : Call) (s : KSort) (p : Pat) : Result :=
  match roles? u.sig s, Collections.roles? u.sig .list c.op.result with
  | some r, some t =>
    match u.read r p with
    | some (some []) => .value (.app t.unit [])
    | some (some [x]) =>
      if u.boxing = true ∧ Origin u.sig integers u.source then
        match u.pairing with
        | some h => .value (.app t.elem [u.boxed h x.lo x.hi])
        | none => .unknown
      else .unknown
    | _ => .unknown
  | _, _ => .unknown

theorem keysList_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s : KSort} {p : Pat} (hook : c.key = "RANGEMAP.keys_list")
    (types : c.op.args = [s]) (args : c.args = [p]) :
    CorrectResult M ρ c (u.keysList c s p) := by
  unfold keysList
  split
  next r t role list =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨library, out⟩ := Collections.roles_sound list
    obtain ⟨g⟩ := b.laws.library _ known
    subst s
    have named := named_for checked types out.symm hook
    split
    next rows =>
      obtain ⟨_, value⟩ := read_sound b g rows
      intro z
      rw [args]
      refine (value.unary _ z).trans ((g.listEmpty _ t library named z).trans ?_)
      rw [Model.denotes, Model.app_nullary, Head.subst_id]
    next x rows =>
      obtain ⟨ready, value⟩ := read_sound b g rows
      split
      next ok =>
        obtain ⟨boxes, origin⟩ := ok
        split
        next h head =>
          obtain ⟨below, _⟩ := boxing_sound b boxes
          obtain ⟨a, d, ka, kd, box⟩ := boxed_sound b g origin (List.find?_some head) x.lo x.hi
          have law := g.listOne below _ t library named x.lo x.hi _ (ready.good b) a d ka kd
          intro z
          rw [args]
          refine (value.unary _ z).trans ((law z).trans ?_)
          rw [Model.denotes, Model.app_unary, Head.subst_id]
          exact ⟨fun ⟨e, he, rel⟩ => ⟨e, (box e).mpr he, rel⟩,
            fun ⟨e, he, rel⟩ => ⟨e, (box e).mp he, rel⟩⟩
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def values (u : Runtime) (c : Call) (s : KSort) (p : Pat) : Result :=
  match roles? u.sig s, Collections.roles? u.sig .list c.op.result with
  | some r, some t =>
    match u.read r p with
    | some (some []) => .value (.app t.unit [])
    | some (some [x]) => .value (.app t.elem [x.payload])
    | some (some [x,y]) =>
      if u.cmp x.payload y.payload = some true ∧ x.hi ≠ y.lo ∧ y.hi ≠ x.lo then
        .value (.app t.concat [.app t.elem [x.payload],.app t.elem [y.payload]])
      else .unknown
    | _ => .unknown
  | _, _ => .unknown

theorem values_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s : KSort} {p : Pat} (hook : c.key = "RANGEMAP.values")
    (types : c.op.args = [s]) (args : c.args = [p]) :
    CorrectResult M ρ c (u.values c s p) := by
  unfold values
  split
  next r t role list =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨library, out⟩ := Collections.roles_sound list
    obtain ⟨g⟩ := b.laws.library _ known
    subst s
    have named := named_for checked types out.symm hook
    split
    next rows =>
      obtain ⟨_, value⟩ := read_sound b g rows
      intro z
      rw [args]
      refine (value.unary _ z).trans ((g.valuesEmpty _ t library named z).trans ?_)
      rw [Model.denotes, Model.app_nullary, Head.subst_id]
    next x rows =>
      obtain ⟨ready, value⟩ := read_sound b g rows
      have payload : Value M ρ x.payload (b.atoms.value x.payload) :=
        b.atoms.exactValue _ (ready.2 x (.head _)).2
      intro z
      rw [args]
      exact (value.unary _ z).trans
        ((g.valuesOne _ t library named x.lo x.hi _ (ready.good b) z).trans (payload.unary _ z).symm)
    next x y rows =>
      obtain ⟨ready, value⟩ := read_sound b g rows
      split
      next ok =>
        obtain ⟨test, gap, back⟩ := ok
        have ax := (ready.2 x (.head _)).2
        have ay := (ready.2 y (.tail _ (.head _))).2
        have same : b.atoms.value x.payload = b.atoms.value y.payload :=
          (b.atoms.reflects _ _ ax ay _ test).mp rfl
        have px : Value M ρ x.payload (b.atoms.value x.payload) := b.atoms.exactValue _ ax
        have py : Value M ρ y.payload (b.atoms.value x.payload) := by
          rw [same]
          exact b.atoms.exactValue _ ay
        have good := ready.good b
        have shape : materialize b.atoms.value [x,y] =
            [⟨x.lo,x.hi,b.atoms.value x.payload⟩,⟨y.lo,y.hi,b.atoms.value x.payload⟩] := by
          change [(⟨x.lo,x.hi,b.atoms.value x.payload⟩ : Span M.Val),
            ⟨y.lo,y.hi,b.atoms.value y.payload⟩] = _
          rw [← same]
        rw [shape] at good value
        have law := g.valuesTwin _ t library named x.lo x.hi y.lo y.hi _ good gap back
        intro z
        rw [args]
        refine (value.unary _ z).trans ((law z).trans ?_)
        rw [Model.denotes, Model.app_binary, Head.subst_id]
        exact ⟨fun ⟨e, f, he, hf, rel⟩ => ⟨e, f, (px.unary _ e).mpr he, (py.unary _ f).mpr hf, rel⟩,
          fun ⟨e, f, he, hf, rel⟩ => ⟨e, f, (px.unary _ e).mp he, (py.unary _ f).mp hf, rel⟩⟩
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.RangeMap.Runtime
