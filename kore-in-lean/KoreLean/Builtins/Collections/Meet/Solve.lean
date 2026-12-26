import KoreLean.Builtins.Collections.Spine

/-! kk:t34 [ruling.kore] (2)-(3), kk:t38 [ruling.kore] (2)-(3).
    The meet of a collection pattern with a closed collection is a finite
    disjunction. Each disjunct lists memberships of closed values in
    subpatterns. A frame is one such subpattern. -/

namespace KoreLean.Builtin.Collections.Meet

/-- Some element of the pattern is the value of the closed term. -/
abbrev Goal := KSort × Pat × Pat

abbrev Solution := List Goal

def parts {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | x :: xs => (parts xs).flatMap fun pair => [(x :: pair.1, pair.2), (pair.1, x :: pair.2)]

def cuts {α : Type} (xs : List α) : List (List α × List α) :=
  (List.range (xs.length + 1)).map fun i => (xs.take i, xs.drop i)

def splits {α : Type} (k : Kind) (xs : List α) : List (List α × List α) :=
  if k = .list then cuts xs else parts xs

namespace Shape

def leaf (f : Shape) (p : Pat) (rows : Rows Pat) : List Solution :=
  [[(f.roles.sort, p, write f.kind f.roles rows)]]

/-- The budget bounds descent. An exhausted traversal keeps the whole
    subpattern as one membership, which is exact for any pattern. -/
def solve (f : Shape) : Nat → Pat → Rows Pat → List Solution
  | 0, p, rows => f.leaf p rows
  | fuel + 1, p, rows =>
    match p with
    | .app h [] =>
      if h = f.roles.unit then (if rows.isEmpty then [[]] else []) else f.leaf p rows
    | .app h [e] =>
      if h = f.roles.elem ∧ f.kind ≠ .map then
        match rows with
        | [(g, _)] => [[(f.key, e, g)]]
        | _ => []
      else f.leaf p rows
    | .app h [a, b] =>
      if h = f.roles.concat then
        (splits f.kind rows).flatMap fun pair =>
          (f.solve fuel a pair.1).flatMap fun left =>
            (f.solve fuel b pair.2).map fun right => left ++ right
      else if h = f.roles.elem ∧ f.kind = .map then
        match rows with
        | [(g, v)] => [[(f.key, a, g), (f.val, b, v)]]
        | _ => []
      else f.leaf p rows
    | _ => f.leaf p rows

end Shape

def depth (p : Pat) : Nat := p.fold (fun _ ns => ns.foldl max 0 + 1)

/-- Take a cost from an allowance. -/
def spend (cost allowance : Nat) : Option Nat :=
  if cost ≤ allowance then some (allowance - cost) else none

/-- The number of splits of that many rows. -/
def splitCount (k : Kind) (n : Nat) : Nat := if k = .list then n + 1 else 2 ^ n

/-- Every split is paid for before any is built. More rows than the
    allowance holds already exceed it. -/
def admit (k : Kind) (n allowance : Nat) : Option Nat :=
  if n ≤ allowance then spend (splitCount k n) allowance else none

/-- Each step returns its results with the allowance left. One ended
    step ends the whole, so no part of a disjunction stands for all of it. -/
def gather {α β : Type} (step : α → Nat → Option (List β × Nat)) :
    List α → Nat → Option (List β × Nat)
  | [], allowance => some ([], allowance)
  | x :: xs, allowance =>
    match step x allowance with
    | none => none
    | some (here, left) =>
      match gather step xs left with
      | none => none
      | some (later, rest) => some (here ++ later, rest)

theorem gather_exact {α β : Type} {step : α → Nat → Option (List β × Nat)} {g : α → List β}
    (sound : ∀ x allowance out left, step x allowance = some (out, left) → out = g x) :
    ∀ (xs : List α) (allowance : Nat) (out : List β) (left : Nat),
      gather step xs allowance = some (out, left) → out = xs.flatMap g
  | [], _, _, _, h => by
    rw [gather] at h
    cases h
    simp only [List.flatMap_nil]
  | x :: xs, allowance, out, left, h => by
    rw [gather] at h
    split at h
    · cases h
    next here mid first =>
      split at h
      · cases h
      next later rest second =>
        cases h
        rw [List.flatMap_cons, sound x allowance here mid first,
          gather_exact sound xs mid later left second]

/-- Both sides of one split. A side without solutions leaves the other
    unsolved, and the product is paid for before it is built. -/
def joinStep (left right : Rows Pat → Nat → Option (List Solution × Nat))
    (pair : Rows Pat × Rows Pat) (allowance : Nat) : Option (List Solution × Nat) :=
  match left pair.1 allowance with
  | none => none
  | some (ls, mid) =>
    if ls.isEmpty then some ([], mid)
    else
      match right pair.2 mid with
      | none => none
      | some (rs, rest) =>
        match spend (ls.length * rs.length) rest with
        | none => none
        | some last => some (ls.flatMap fun l => rs.map fun r => l ++ r, last)

theorem joinStep_exact {left right : Rows Pat → Nat → Option (List Solution × Nat)}
    {l r : Rows Pat → List Solution}
    (hl : ∀ rows allowance out rest, left rows allowance = some (out, rest) → out = l rows)
    (hr : ∀ rows allowance out rest, right rows allowance = some (out, rest) → out = r rows)
    (pair : Rows Pat × Rows Pat) (allowance : Nat) (out : List Solution) (last : Nat)
    (h : joinStep left right pair allowance = some (out, last)) :
    out = (l pair.1).flatMap fun x => (r pair.2).map fun y => x ++ y := by
  unfold joinStep at h
  split at h
  · cases h
  next ls mid first =>
    have hls : ls = l pair.1 := hl _ _ _ _ first
    split at h
    next empty =>
      cases h
      have vacant : l pair.1 = [] := hls.symm.trans (List.isEmpty_iff.mp empty)
      simp only [vacant, List.flatMap_nil]
    next =>
      split at h
      · cases h
      next rs rest second =>
        have hrs : rs = r pair.2 := hr _ _ _ _ second
        split at h
        · cases h
        · cases h
          rw [hls, hrs]

namespace Shape

/-- The two operands of a concatenation of the shape. -/
def join? (f : Shape) : Pat → Option (Pat × Pat)
  | .app h [x, y] => if h = f.roles.concat then some (x, y) else none
  | _ => none

theorem solve_binary (f : Shape) (n : Nat) (h : Head) (a b : Pat) (rows : Rows Pat) :
    f.solve (n + 1) (.app h [a, b]) rows =
      if h = f.roles.concat then
        (splits f.kind rows).flatMap fun pair =>
          (f.solve n a pair.1).flatMap fun left =>
            (f.solve n b pair.2).map fun right => left ++ right
      else if h = f.roles.elem ∧ f.kind = .map then
        match rows with
        | [(g, v)] => [[(f.key, a, g), (f.val, b, v)]]
        | _ => []
      else f.leaf (.app h [a, b]) rows := rfl

theorem solve_join (f : Shape) {p a b : Pat} (fuel : Nat) (rows : Rows Pat)
    (joined : f.join? p = some (a, b)) :
    f.solve (fuel + 1) p rows = (splits f.kind rows).flatMap fun pair =>
      (f.solve fuel a pair.1).flatMap fun left =>
        (f.solve fuel b pair.2).map fun right => left ++ right := by
  unfold join? at joined
  split at joined
  next h x y =>
    split at joined
    next head =>
      have ha : x = a := congrArg Prod.fst (Option.some.inj joined)
      have hb : y = b := congrArg Prod.snd (Option.some.inj joined)
      rw [f.solve_binary fuel h x y rows, ha, hb]
      simp [head]
    · contradiction
  · contradiction

/-- The traversal of `solve` under an allowance. Each visit, each split
    and each joined solution is paid for before it is built. Where the
    allowance ends there is no answer. -/
def solveWithin (f : Shape) : Nat → Pat → Rows Pat → Nat → Option (List Solution × Nat)
  | 0, p, rows, allowance =>
    match spend 1 allowance with
    | none => none
    | some paid => some (f.leaf p rows, paid)
  | fuel + 1, p, rows, allowance =>
    match spend 1 allowance with
    | none => none
    | some paid =>
      match f.join? p with
      | none => some (f.solve (fuel + 1) p rows, paid)
      | some (a, b) =>
        match admit f.kind rows.length paid with
        | none => none
        | some ready =>
          gather (joinStep (f.solveWithin fuel a) (f.solveWithin fuel b)) (splits f.kind rows) ready

/-- A traversal that ends within its allowance returns the disjunction
    of `solve` itself. -/
theorem solveWithin_exact (f : Shape) :
    ∀ (fuel : Nat) (p : Pat) (rows : Rows Pat) (allowance : Nat) (sols : List Solution)
      (left : Nat),
      f.solveWithin fuel p rows allowance = some (sols, left) → sols = f.solve fuel p rows
  | 0, p, rows, allowance, sols, left, h => by
    rw [solveWithin] at h
    split at h
    · cases h
    · cases h
      rfl
  | fuel + 1, p, rows, allowance, sols, left, h => by
    rw [solveWithin] at h
    split at h
    · cases h
    · split at h
      · cases h
        rfl
      next a b joined =>
        split at h
        · cases h
        · have hl : ∀ rows allowance out rest,
              f.solveWithin fuel a rows allowance = some (out, rest) →
                out = f.solve fuel a rows :=
            fun rows allowance out rest => f.solveWithin_exact fuel a rows allowance out rest
          have hr : ∀ rows allowance out rest,
              f.solveWithin fuel b rows allowance = some (out, rest) →
                out = f.solve fuel b rows :=
            fun rows allowance out rest => f.solveWithin_exact fuel b rows allowance out rest
          rw [f.solve_join fuel rows joined]
          exact gather_exact (joinStep_exact hl hr) _ _ _ _ h

private abbrev Split := Rows Pat × Rows Pat

private def keep (one : Bool) (pair : Split) : Bool :=
  match pair.1 with
  | [] => !one
  | [_] => one
  | _ => false

private def singles : Rows Pat → List Split
  | [] => []
  | x :: xs => (singles xs).map (fun p => (p.1, x :: p.2)) ++ [([x], xs)]

private def selected (k : Kind) (rows : Rows Pat) (one : Bool) : List Split :=
  if !one then [([], rows)] else
  if k = .list then
    match rows with
    | [] => []
    | x :: xs => [([x], xs)]
  else singles rows

private theorem parts_last (rows : Rows Pat) :
    ∃ pre : List Split, parts rows = pre ++ [([], rows)] ∧ ∀ p ∈ pre, p.1 ≠ [] := by
  induction rows with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨pre, hp, ne⟩ := ih
    rw [parts, hp, List.flatMap_append, List.flatMap_singleton]
    refine ⟨_ ++ [([x], xs)], by rw [List.append_assoc]; rfl, ?_⟩
    intro p mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨q,hq,hit⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl
      · simp
      · exact ne q hq
    · rw [List.mem_singleton.mp h]
      simp

private theorem filter_parts (rows : Rows Pat) :
    (parts rows).filter (keep true) = singles rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨pre, hp, ne⟩ := parts_last xs
    let add := fun p : Split => (p.1, x :: p.2)
    let both := fun p : Split => [(x :: p.1, p.2), add p]
    have aux : ∀ ps : List Split, (∀ p ∈ ps, p.1 ≠ []) →
        (ps.flatMap both).filter (keep true) = (ps.filter (keep true)).map add := by
      intro ps
      induction ps with
      | nil => intro; rfl
      | cons p ps ih =>
        intro nonempty
        have np := nonempty p (.head _)
        rw [List.flatMap_cons, List.filter_append, ih (fun q h => nonempty q (.tail _ h))]
        obtain ⟨(_|⟨a,(_|⟨b,bs⟩)⟩),r⟩ := p
        · contradiction
        · simp [both, add, keep, List.filter_cons]
        · simp [both, add, keep]
    change ((parts xs).flatMap both).filter (keep true) = (singles xs).map add ++ _
    rw [← ih, hp, List.flatMap_append, List.filter_append, aux pre ne, List.filter_append]
    simp [both, add, keep, List.filter_cons]

private theorem filter_cuts (rows : Rows Pat) (one : Bool) :
    (cuts rows).filter (keep one) = selected .list rows one := by
  cases rows with
  | nil => cases one <;> rfl
  | cons x xs =>
    rw [cuts, List.length_cons, List.range_succ_eq_map, List.range_succ_eq_map (n := xs.length)]
    simp only [List.map_cons, List.map_map, Function.comp_def]
    have empty : ((List.range xs.length).map fun i =>
        ((x :: xs).take (i+2), (x :: xs).drop (i+2))).filter (keep one) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro pair h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      cases xs with
      | nil => simp at hi
      | cons y ys => exact Bool.false_ne_true
    rw [List.filter_cons, List.filter_cons, empty]
    cases one <;> cases xs <;> rfl

private theorem filter_splits (k : Kind) (rows : Rows Pat) (one : Bool) :
    (splits k rows).filter (keep one) = selected k rows one := by
  unfold splits
  split
  · subst k; exact filter_cuts rows one
  next hk =>
    cases one
    · obtain ⟨pre, hp, ne⟩ := parts_last rows
      have no : pre.filter (keep false) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p h
        have := ne p h
        obtain ⟨(_|⟨_,(_|_)⟩),_⟩ := p <;> first | contradiction | exact Bool.false_ne_true
      rw [hp, List.filter_append, no]
      rfl
    · simp [selected, hk, filter_parts]

private theorem count_splits (k : Kind) (rows : Rows Pat) :
    (splits k rows).length = splitCount k rows.length := by
  unfold splits splitCount
  split
  · simp [cuts]
  · induction rows with
    | nil => rfl
    | cons x xs ih =>
      have twice (ps : List Split) :
          (ps.flatMap fun p => [(x :: p.1, p.2), (p.1, x :: p.2)]).length = ps.length * 2 := by
        induction ps <;> simp_all [List.flatMap_cons, Nat.add_mul]
      rw [parts, twice, ih, List.length_cons, Nat.pow_succ]

private def paidResults (total : Nat) (hits : List Split) (out : Split → Solution)
    (allowance : Nat) : Option (List Solution × Nat) :=
  let cost := total + 2 * hits.length
  if cost ≤ allowance then some (hits.map out, allowance - cost) else none

private theorem gather_paid (one : Bool) (out : Split → Solution)
    (step : Split → Nat → Option (List Solution × Nat))
    (eq : ∀ pair a, step pair a = paidResults 1 ([pair].filter (keep one)) out a)
    (ps : List Split) (a : Nat) :
    gather step ps a = paidResults ps.length (ps.filter (keep one)) out a := by
  induction ps generalizing a with
  | nil => simp [gather, paidResults]
  | cons p ps ih =>
    rw [gather, eq]
    cases h : keep one p <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        ih, paidResults, List.length_cons, List.length_nil, List.map_cons, List.map_nil]
    all_goals grind

private def frameJoin (f : Shape) (b : Pat) (left : Rows Pat → Solution)
    (pair : Split) : Solution :=
  left pair.1 ++ [(f.roles.sort, b, write f.kind f.roles pair.2)]

private theorem join_paid (f : Shape) (n : Nat) (a b : Pat) (one : Bool)
    (left : Rows Pat → Solution) (ha : f.join? a = none) (hb : f.join? b = none)
    (lhs : ∀ xs, f.solve (n+1) a xs = if keep one (xs, []) then [left xs] else [])
    (rhs : ∀ xs, f.solve (n+1) b xs = f.leaf b xs) (rows : Rows Pat) (allowance : Nat) :
    gather (joinStep (f.solveWithin (n+1) a) (f.solveWithin (n+1) b)) (splits f.kind rows) allowance =
      paidResults (splitCount f.kind rows.length) (selected f.kind rows one)
        (f.frameJoin b left) allowance := by
  rw [← count_splits, ← filter_splits]
  apply gather_paid
  intro pair k
  have same : keep one (pair.1, []) = keep one pair := rfl
  simp only [joinStep, solveWithin, ha, hb, lhs, rhs, same, List.filter_cons, List.filter_nil]
  cases keep one pair <;> match k with
    | 0 | 1 | 2 => rfl
    | m+3 =>
      simp [spend, paidResults, frameJoin, leaf]

private def element (f : Shape) (x : Pat) (y : Option Pat) : Rows Pat → Solution
  | [(g,v)] => (f.key, x, g) :: (y.map (fun p => (f.val, p, v))).toList
  | _ => []

private def direct (f : Shape) : Pat → Option (Bool × (Rows Pat → Solution))
  | .app h [] => if h = f.roles.unit then some (false, fun _ => []) else none
  | .app h [x] =>
    if h = f.roles.elem ∧ f.kind ≠ .map then some (true, f.element x none) else none
  | .app h [x,y] =>
    if h ≠ f.roles.concat ∧ h = f.roles.elem ∧ f.kind = .map then
      some (true, f.element x (some y)) else none
  | _ => none

private theorem direct_spec (f : Shape) (n : Nat) {a : Pat} {one : Bool} {left : Rows Pat → Solution}
    (hit : f.direct a = some (one, left)) :
    f.join? a = none ∧ ∀ xs, f.solve (n+1) a xs = if keep one (xs, []) then [left xs] else [] := by
  unfold direct at hit
  split at hit
  all_goals try contradiction
  all_goals
    split at hit <;> try contradiction
    rename_i ok
    cases hit
    constructor
    · simp_all [join?] <;> grind
    · try have separate : f.roles.elem ≠ f.roles.concat := ok.2.1 ▸ ok.1
      rintro (_|⟨⟨g,v⟩, (_|⟨b,bs⟩)⟩) <;> simp_all [solve, keep, element]

def solveFast (f : Shape) (fuel : Nat) (p : Pat) (rows : Rows Pat) (allowance : Nat) :=
  match fuel, f.join? p with
  | n+2, some (a,b) =>
    match f.direct a, b with
    | some (one, left), .var _ => do
      let paid ← spend 1 allowance
      let ready ← admit f.kind rows.length paid
      paidResults (splitCount f.kind rows.length) (selected f.kind rows one) (f.frameJoin b left) ready
    | _, _ => f.solveWithin (n+2) p rows allowance
  | _, _ => f.solveWithin fuel p rows allowance

@[csimp] theorem solveWithin_eq_fast : @solveWithin = @solveFast := by
  funext f fuel p rows allowance
  unfold solveFast
  split
  next n a b joined =>
    split
    next one left x hit =>
      obtain ⟨ha, lhs⟩ := f.direct_spec n hit
      rw [solveWithin, joined]
      cases spend 1 allowance with
      | none => rfl
      | some paid =>
        cases ready : admit f.kind rows.length paid with
        | none => simp [ready]
        | some k =>
          simp only [ready, Option.bind_eq_bind, Option.bind_some]
          exact f.join_paid n _ _ one left ha rfl lhs (fun _ => rfl) rows k
    · rfl
  · rfl

/-- The whole disjunction, or no answer where the allowance ends first. -/
def solveBounded (f : Shape) (allowance : Nat) (p : Pat) (rows : Rows Pat) :
    Option (List Solution) :=
  (f.solveWithin (depth p) p rows allowance).map Prod.fst

theorem solveBounded_exact {f : Shape} {allowance : Nat} {p : Pat} {rows : Rows Pat}
    {sols : List Solution} (found : f.solveBounded allowance p rows = some sols) :
    sols = f.solve (depth p) p rows := by
  unfold solveBounded at found
  obtain ⟨⟨out, left⟩, inner, rfl⟩ := Option.map_eq_some_iff.mp found
  exact f.solveWithin_exact _ _ _ _ out left inner

end Shape

/-- The allowance of one meet. A larger traversal is left to the symbolic path. -/
def reach : Nat := 4194304

def goalPat (s : KSort) (g : Goal) : Pat :=
  .test .ceil g.1 s (.bin .conj g.1 g.2.1 g.2.2)

def branch (s : KSort) (source : Pat) : Solution → Pat
  | [] => source
  | g :: gs => .bin .conj s (goalPat s g) (branch s source gs)

/-- The closed side is kept in every disjunct, so the result denotes a
    part of it at every valuation. -/
def render (s : KSort) (source : Pat) : List Solution → Pat
  | [] => .bot s
  | σ :: rest => .bin .disj s (branch s source σ) (render s source rest)

def readBranch (s : KSort) (source : Pat) : Nat → Pat → Option Solution
  | 0, _ => none
  | fuel + 1, p =>
    if p = source then some []
    else
      match p with
      | .bin .conj _ (.test .ceil t _ (.bin .conj _ a b)) rest =>
        (readBranch s source fuel rest).map fun gs => (t, a, b) :: gs
      | _ => none

def readAll (s : KSort) (source : Pat) : Nat → Pat → Option (List Solution)
  | 0, _ => none
  | fuel + 1, p =>
    match p with
    | .bot _ => some []
    | .bin .disj _ a rest => do
      let σ ← readBranch s source (depth a) a
      let more ← readAll s source fuel rest
      return σ :: more
    | _ => none

/-- A reader accepts an answer only in the exact written form. -/
def decode (s : KSort) (source answer : Pat) : Option (List Solution) := do
  let sols ← readAll s source (depth answer) answer
  if render s source sols = answer then some sols else none

theorem decode_sound {s : KSort} {source answer : Pat} {sols : List Solution}
    (ok : decode s source answer = some sols) : render s source sols = answer := by
  unfold decode at ok
  cases found : readAll s source (depth answer) answer with
  | none => simp [found] at ok
  | some out =>
    simp only [found, Option.bind_eq_bind, Option.bind_some] at ok
    split at ok
    next same =>
      cases ok
      exact same
    next => contradiction

end KoreLean.Builtin.Collections.Meet
