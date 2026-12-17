import KoreLean.Builtins.RangeMap.Spine

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (Roles Value item named_for)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

/-- A map term that has a value stays as the text writes it. -/
def normalize (u : Runtime) (c : Call) : Result :=
  match roles? u.sig c.op.result with
  | none => .unknown
  | some r =>
    match u.read r (.app c.op.head c.args) with
    | none => .unknown
    | some none => .undefined
    | some (some _) => .singleton (.app c.op.head c.args)

theorem normalize_correct (b : Basis u choice M ρ) :
    CorrectResult M ρ c (u.normalize c) := by
  unfold normalize
  cases role : roles? u.sig c.op.result with
  | none => exact True.intro
  | some r =>
    obtain ⟨g⟩ := b.laws.library _ (roles_sound role).1
    dsimp only
    cases rows : u.read r (.app c.op.head c.args) with
    | none => exact True.intro
    | some result =>
      have rep := read_sound b g rows
      cases result with
      | none => exact rep
      | some xs => exact ⟨fun _ => Iff.rfl, _, fun y => (rep.2 y).trans eq_comm⟩

/-- t717, t359. A removal at a range that holds no key gives its map back. -/
def removal (u : Runtime) (c : Call) (s t : KSort) (p q : Pat) : Result :=
  match roles? u.sig s with
  | none => .unknown
  | some r =>
    if t = rangeSort ∧ c.op.result = s then
      match u.read r p, u.range? q with
      | some xs, some cut =>
        match xs, cut with
        | some _, some (i,j) => if i < j then .singleton (.app c.op.head c.args) else .value p
        | _, _ => .undefined
      | _, _ => .unknown
    else .unknown

theorem removal_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s t : KSort} {p q : Pat} (hook : c.key = "RANGEMAP.removeRng")
    (types : c.op.args = [s,t]) (args : c.args = [p,q]) :
    CorrectResult M ρ c (u.removal c s t p q) := by
  unfold removal
  cases role : roles? u.sig s with
  | none => exact True.intro
  | some r =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨g⟩ := b.laws.library _ known
    dsimp only
    split
    next ok =>
      obtain ⟨input, output⟩ := ok
      subst t
      subst s
      have named := named_for checked types output hook
      cases rows : u.read r p with
      | none => exact True.intro
      | some xs =>
        cases bounds : u.range? q with
        | none => exact True.intro
        | some cut =>
          have left := read_sound b g rows
          obtain ⟨w, value, ranged⟩ := range_sound b g bounds
          have rep := erase_sound named left value ranged
          rw [← args] at rep
          cases xs with
          | none => exact rep
          | some ms =>
            cases cut with
            | none => exact rep
            | some pair =>
              obtain ⟨i, j⟩ := pair
              change Represents b g _ (some (if i < j then carve i j ms else ms)) at rep
              dsimp only
              split
              next proper => exact ⟨fun _ => Iff.rfl, _, fun y => (rep.2 y).trans eq_comm⟩
              next reversed =>
                simp only [reversed, ↓reduceIte] at rep
                exact fun z => (rep.2 z).trans (left.2 z).symm
    next => exact True.intro

/-- t717, t359. removeAll at a Set of one range that holds no key gives its
    map back. -/
def clearing (u : Runtime) (c : Call) (s : KSort) (p q : Pat) : Result :=
  match roles? u.sig s with
  | none => .unknown
  | some r =>
    if c.op.result = s then
      match u.sole r c.op.head q with
      | none => .unknown
      | some (_, bounds) =>
        match u.read r p, u.range? bounds with
        | some (some _), some (some (i,j)) =>
          if i < j then .singleton (.app c.op.head c.args) else .value p
        | _, _ => .unknown
    else .unknown

theorem clearing_correct (b : Basis u choice M ρ) {s : KSort} {p q : Pat}
    (args : c.args = [p,q]) : CorrectResult M ρ c (u.clearing c s p q) := by
  unfold clearing
  cases role : roles? u.sig s with
  | none => exact True.intro
  | some r =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨g⟩ := b.laws.library _ known
    dsimp only
    split
    next output =>
      split
      next => exact True.intro
      next t bounds one =>
        obtain ⟨shape, set, hook, boxes⟩ := sole_sound one
        split
        next ms i j rows cut =>
          have left := read_sound b g rows
          obtain ⟨w, value, ranged⟩ := range_sound b g cut
          have rep := clear_sound set hook boxes left value ranged
          rw [← shape, ← args] at rep
          change Represents b g _ (some (if i < j then carve i j ms else ms)) at rep
          split
          next proper => exact ⟨fun _ => Iff.rfl, _, fun y => (rep.2 y).trans eq_comm⟩
          next reversed =>
            simp only [reversed, ↓reduceIte] at rep
            exact fun z => (rep.2 z).trans (left.2 z).symm
        next => exact True.intro
    next => exact True.intro

def query (u : Runtime) (s : KSort) (p q : Pat) (use : List Segment → Option Int → Result) :
    Result :=
  match roles? u.sig s with
  | none => .unknown
  | some r =>
    match u.read r p with
    | some (some xs) =>
      match u.bound? q with
      | some k => use xs k
      | none => .unknown
    | _ => .unknown

theorem query_correct (b : Basis u choice M ρ) {s : KSort} {p q : Pat}
    {use : List Segment → Option Int → Result}
    (step : ∀ (r : Roles), r.sort = s → ∀ g : Operations u.sig u.source choice M r,
      ∀ xs, Prepared u xs → Value M ρ p (g.pack (materialize b.atoms.value xs)) →
      ∀ k x, Reads u M x k → M.carrier item x → Value M ρ q x →
      CorrectResult M ρ c (use xs k)) :
    CorrectResult M ρ c (u.query s p q use) := by
  unfold query
  cases role : roles? u.sig s with
  | none => exact True.intro
  | some r =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨g⟩ := b.laws.library _ known
    dsimp only
    cases rows : u.read r p with
    | none => exact True.intro
    | some result =>
      cases result with
      | none => exact True.intro
      | some xs =>
        dsimp only
        cases key : u.bound? q with
        | none => exact True.intro
        | some k =>
          obtain ⟨ready, value⟩ := read_sound b g rows
          obtain ⟨x, itemx, reads⟩ := bound_sound b key
          exact step r sort g xs ready value k x reads itemx.1 itemx.2

def member (u : Runtime) (c : Call) (t s : KSort) (q p : Pat) : Result :=
  if t = item ∧ domainName? u.sig c.op.result = some booleans.hook then
    u.query s p q fun xs k =>
      .value (.dv c.op.result (toString (k.any fun i => (search xs i).isSome)))
  else .unknown

theorem member_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s t : KSort} {q p : Pat} (hook : c.key = "RANGEMAP.in_keys")
    (types : c.op.args = [t,s]) (args : c.args = [q,p]) :
    CorrectResult M ρ c (u.member c t s q p) := by
  unfold member
  split
  next ok =>
    obtain ⟨input, output⟩ := ok
    subst t
    obtain ⟨rb⟩ := b.laws.bools _ checked.output output
    apply query_correct b
    intro r sort g xs ready val k x reads typed key
    subst s
    have named := named_for checked types rfl hook
    intro z
    rw [args]
    refine (key.binary val _ z).trans (Iff.trans ?_
      ((Scalar.Spells.printBool (k.any fun i => (search xs i).isSome)).denotes rb ρ z).symm)
    cases k with
    | some i =>
      exact g.member _ _ named output rb _ (ready.good b) i x reads
        (search xs i).isSome (present b.atoms.value) z
    | none => exact g.alienMember _ _ named output rb _ (ready.good b) x typed reads z
  next => exact True.intro

def lookup (u : Runtime) (c : Call) (s t : KSort) (p q : Pat) : Result :=
  if t = item ∧ c.op.result = item then
    u.query s p q fun xs k =>
      match k with
      | none => .undefined
      | some i =>
        match search xs i with
        | some x => .value x.payload
        | none => if (offDomain.key,"no-value") ∈ u.rs then .undefined else .unknown
  else .unknown

theorem lookup_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s t : KSort} {p q : Pat} (hook : c.key = "RANGEMAP.lookup")
    (types : c.op.args = [s,t]) (args : c.args = [p,q]) :
    CorrectResult M ρ c (u.lookup c s t p q) := by
  unfold lookup
  split
  next ok =>
    obtain ⟨input, output⟩ := ok
    subst t
    apply query_correct b
    intro r sort g xs ready val k x reads typed key
    subst s
    have named := named_for checked types output hook
    cases k with
    | none =>
      rintro ⟨z,hz⟩
      rw [args] at hz
      exact g.alienLookup _ named _ (ready.good b) x typed reads z ((val.binary key _ z).mp hz)
    | some i =>
      dsimp only
      cases at_i : search xs i with
      | none =>
        dsimp only
        split
        next active =>
          have absent := g.missing (b.selected _ _ active) _ named _ (ready.good b) i x reads
            (miss b.atoms.value at_i)
          rintro ⟨z,hz⟩
          rw [args] at hz
          exact absent z ((val.binary key _ z).mp hz)
        next => exact True.intro
      | some y =>
        obtain ⟨mem, binding⟩ := hit b.atoms.value at_i
        have law := g.lookup _ named _ (ready.good b) i x reads _ binding
        have payload := b.atoms.exactValue _ (ready.2 y mem).2
        intro z
        rw [args]
        exact (val.binary key _ z).trans ((law z).trans (payload z).symm)
  next => exact True.intro

end KoreLean.Builtin.RangeMap.Runtime

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (Value item named_for)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def orDefault (u : Runtime) (c : Call) (s t out : KSort) (p q d : Pat) : Result :=
  if t = item ∧ out = item ∧ c.op.result = item ∧ u.accept d = true then
    u.query s p q fun xs k =>
      match k.bind (search xs) with
      | some x => .value x.payload
      | none => .value d
  else .unknown

theorem orDefault_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s t out : KSort} {p q d : Pat} (hook : c.key = "RANGEMAP.lookupOrDefault")
    (types : c.op.args = [s,t,out]) (args : c.args = [p,q,d]) :
    CorrectResult M ρ c (u.orDefault c s t out p q d) := by
  unfold orDefault
  split
  next ok =>
    obtain ⟨input, fallbackSort, output, accepted⟩ := ok
    subst t
    subst out
    have fallback : Value M ρ d (b.atoms.value d) := b.atoms.exactValue _ accepted
    apply query_correct b
    intro r sort g xs ready val k x reads typed key
    subst s
    have named := named_for checked types output hook
    cases k with
    | none =>
      intro z
      rw [args]
      exact (ternary val key fallback _ z).trans
        ((g.alienDefault _ named _ (ready.good b) x typed reads _ (b.atoms.typed _ accepted) z).trans
          (fallback z).symm)
    | some i =>
      have law := g.orDefault _ named _ (ready.good b) i x reads _ (b.atoms.typed _ accepted)
      change CorrectResult M ρ c (match search xs i with
        | some x => .value x.payload
        | none => .value d)
      cases at_i : search xs i with
      | none =>
        have absent := miss b.atoms.value at_i
        intro z
        rw [args]
        refine (ternary val key fallback _ z).trans ((law z).trans (Iff.trans ?_ (fallback z).symm))
        exact ⟨fun h => h.elim (fun hz => False.elim (absent ⟨z,hz⟩)) And.right,
          fun eq => Or.inr ⟨absent,eq⟩⟩
      | some y =>
        obtain ⟨mem, binding⟩ := hit b.atoms.value at_i
        have payload := b.atoms.exactValue _ (ready.2 y mem).2
        intro z
        rw [args]
        refine (ternary val key fallback _ z).trans ((law z).trans (Iff.trans ?_ (payload z).symm))
        constructor
        · rintro (hz | ⟨absent,_⟩)
          · exact Binds.unique (ready.good b).1 binding hz
          · exact False.elim (absent ⟨_,binding⟩)
        · intro eq
          subst z
          exact Or.inl binding
  next => exact True.intro

end KoreLean.Builtin.RangeMap.Runtime

/-! t469 under its merged reading: contiguous ranges of one value are one
    range, so find_range gives the longest run of keys around its key that
    the map binds to the key's value. Equality of values is the reader's. -/

namespace KoreLean.Builtin.RangeMap.Runtime

open Collections (Roles Value item named_for)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def climb (u : Runtime) (xs : List Segment) (v : Pat) : Nat → Int → Option Int
  | 0, _ => none
  | n + 1, hi =>
    match search xs hi with
    | none => some hi
    | some y =>
      match u.cmp v y.payload with
      | some true => climb u xs v n y.hi
      | some false => some hi
      | none => none

def descend (u : Runtime) (xs : List Segment) (v : Pat) : Nat → Int → Option Int
  | 0, _ => none
  | n + 1, lo =>
    match search xs (lo - 1) with
    | none => some lo
    | some y =>
      match u.cmp v y.payload with
      | some true => descend u xs v n y.lo
      | some false => some lo
      | none => none

theorem step_sound (b : Basis u choice M ρ) {xs : List Segment} (ready : Prepared u xs)
    {v : Pat} (accept : u.accept v = true) {i : Int} {y : Segment} (at_i : search xs i = some y)
    {same : Bool} (test : u.cmp v y.payload = some same) :
    if same then ∀ m, y.lo ≤ m → m < y.hi →
        Binds (materialize b.atoms.value xs) m (b.atoms.value v)
    else ¬ Binds (materialize b.atoms.value xs) i (b.atoms.value v) := by
  obtain ⟨mem, inside⟩ := found at_i
  have equal := b.atoms.reflects _ _ accept (ready.2 y mem).2 _ test
  cases same with
  | true =>
    intro m lo hi
    rw [equal.mp rfl]
    exact held b.atoms.value mem ⟨lo, hi⟩
  | false =>
    intro bound
    have other := held b.atoms.value mem inside
    exact Bool.false_ne_true (equal.mpr (Binds.unique (ready.good b).1 bound other))

theorem climb_sound (b : Basis u choice M ρ) {xs : List Segment} (ready : Prepared u xs)
    {v : Pat} (accept : u.accept v = true) {lo : Int} {n : Nat} {hi top : Int}
    (ok : u.climb xs v n hi = some top)
    (run : ∀ m, lo ≤ m → m < hi → Binds (materialize b.atoms.value xs) m (b.atoms.value v)) :
    hi ≤ top ∧
      (∀ m, lo ≤ m → m < top → Binds (materialize b.atoms.value xs) m (b.atoms.value v)) ∧
      ¬ Binds (materialize b.atoms.value xs) top (b.atoms.value v) := by
  induction n generalizing hi with
  | zero => contradiction
  | succ n ih =>
    rw [climb] at ok
    split at ok
    next absent =>
      rw [← Option.some.inj ok]
      exact ⟨Int.le_refl _, run, fun bound => miss b.atoms.value absent ⟨_, bound⟩⟩
    next y at_hi =>
      have inside := (found at_hi).2
      split at ok
      next test =>
        have more := step_sound b ready accept at_hi test
        obtain ⟨above, all, stop⟩ := ih ok (fun m low high =>
          if before : m < hi then run m low before
          else more m (Int.le_trans inside.1 (Int.not_lt.mp before)) high)
        exact ⟨Int.le_trans (Int.le_of_lt inside.2) above, all, stop⟩
      next test =>
        rw [← Option.some.inj ok]
        exact ⟨Int.le_refl _, run, step_sound b ready accept at_hi test⟩
      next => contradiction

theorem descend_sound (b : Basis u choice M ρ) {xs : List Segment} (ready : Prepared u xs)
    {v : Pat} (accept : u.accept v = true) {hi : Int} {n : Nat} {lo bottom : Int}
    (ok : u.descend xs v n lo = some bottom)
    (run : ∀ m, lo ≤ m → m < hi → Binds (materialize b.atoms.value xs) m (b.atoms.value v)) :
    bottom ≤ lo ∧
      (∀ m, bottom ≤ m → m < hi → Binds (materialize b.atoms.value xs) m (b.atoms.value v)) ∧
      ¬ Binds (materialize b.atoms.value xs) (bottom - 1) (b.atoms.value v) := by
  induction n generalizing lo with
  | zero => contradiction
  | succ n ih =>
    rw [descend] at ok
    split at ok
    next absent =>
      rw [← Option.some.inj ok]
      exact ⟨Int.le_refl _, run, fun bound => miss b.atoms.value absent ⟨_, bound⟩⟩
    next y at_lo =>
      have inside := (found at_lo).2
      split at ok
      next test =>
        have more := step_sound b ready accept at_lo test
        obtain ⟨under, all, stop⟩ := ih ok (fun m low high =>
          if before : lo ≤ m then run m before high
          else more m low (by omega))
        exact ⟨Int.le_trans under (by omega), all, stop⟩
      next test =>
        rw [← Option.some.inj ok]
        exact ⟨Int.le_refl _, run, step_sound b ready accept at_lo test⟩
      next => contradiction

/-- Some constructor of Range the hooks read, to write a result with. -/
def pairing (u : Runtime) : Option Head :=
  (u.sig.declarations.map fun d => (⟨d.name, []⟩ : Head)).find? (rangeHead u.sig u.rs)

def findRange (u : Runtime) (c : Call) (s t : KSort) (p q : Pat) : Result :=
  if t = item ∧ c.op.result = rangeSort then
    u.query s p q fun xs k =>
      match k with
      | none => .unknown
      | some i =>
        match search xs i with
        | none => if (offDomain.key,"no-value") ∈ u.rs then .undefined else .unknown
        | some x =>
          if (contiguous.key,"merged") ∈ u.rs then
            match u.pairing, u.descend xs x.payload (xs.length + 1) x.lo,
              u.climb xs x.payload (xs.length + 1) x.hi with
            | some h, some lo, some hi => .value (.app h [u.numeral lo,u.numeral hi])
            | _, _, _ => .unknown
          else .unknown
  else .unknown

theorem findRange_correct (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    {s t : KSort} {p q : Pat} (hook : c.key = "RANGEMAP.find_range")
    (types : c.op.args = [s,t]) (args : c.args = [p,q]) :
    CorrectResult M ρ c (u.findRange c s t p q) := by
  unfold findRange
  split
  next ok =>
    obtain ⟨input, output⟩ := ok
    subst t
    apply query_correct b
    intro r sort g xs ready val k x reads typed key
    subst s
    have named := named_for checked types output hook
    cases k with
    | none => exact True.intro
    | some i =>
      dsimp only
      cases at_i : search xs i with
      | none =>
        dsimp only
        split
        next active =>
          have absent := g.findMissing (b.selected _ _ active) _ named _ (ready.good b) i x reads
            (miss b.atoms.value at_i)
          rintro ⟨z,hz⟩
          rw [args] at hz
          exact absent z ((val.binary key _ z).mp hz)
        next => exact True.intro
      | some y =>
        dsimp only
        split
        next merged =>
          split
          next h lo hi head down up =>
            obtain ⟨mem, inside⟩ := found at_i
            have accept := (ready.2 y mem).2
            obtain ⟨under, low, floor⟩ := descend_sound b ready accept (hi := y.hi) down
              (fun m a d => held b.atoms.value mem ⟨a, d⟩)
            obtain ⟨above, all, roof⟩ := climb_sound b ready accept up low
            obtain ⟨a, pa, ka⟩ := numeral_sound b reads.1 lo
            obtain ⟨d, pd, kd⟩ := numeral_sound b reads.1 hi
            have marked := rangeHead_sound b.selected (List.find?_some head)
            have law := g.findRange (b.selected _ _ merged) _ named _ (ready.good b) i x reads
              _ lo hi (Int.le_trans under inside.1) (Int.lt_of_lt_of_le inside.2 above)
              all floor roof a d ka kd
            have left : Value M ρ (u.numeral lo) a := pa.2
            have right : Value M ρ (u.numeral hi) d := pd.2
            intro z
            rw [args]
            exact (val.binary key _ z).trans ((law z).trans
              ((left.binary right _ z).trans (g.constructorGraph h marked _ _ pa.1 pd.1 z)).symm)
          next => exact True.intro
        next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.RangeMap.Runtime
