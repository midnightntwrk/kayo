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
