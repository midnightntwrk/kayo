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
