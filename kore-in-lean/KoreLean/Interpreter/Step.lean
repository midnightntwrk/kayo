import KoreLean.Interpreter.Schedule
import KoreLean.Interpreter.Certificate
import KoreLean.Interpreter.Normalize
import KoreLean.Interpreter.Match

namespace KoreLean.Exec


def close (s : KSort) (p : Pat) : Pat :=
  p.freeVars.eraseDups.foldr (fun x body => .bind .ex s x body) p


/-- Region of the source blocked for later ranks and the successor contribution.
    A bottom successor may still have a nonempty blocker. -/
structure Contribution where
  blocks : Pat
  target : Pat

def unite (s : KSort) (a b : Pat) : Pat :=
  if isBot b then a else if isBot a then b else .bin .disj s a b

/-- One rule with several matches. Each match keeps its own successor. -/
def Contribution.join (s : KSort) : List Contribution → Contribution
  | [] => ⟨.bot s, .bot s⟩
  | c :: cs =>
    let rest := Contribution.join s cs
    ⟨disjoin s c.blocks rest.blocks, unite s c.target rest.target⟩

/-- The successors written in a joined target. -/
def branches : Pat → List Pat
  | .bot _ => []
  | .bin .disj _ a b => branches a ++ branches b
  | p => [p]

def splitConditions : Pat → Pat × List Pat
  | .bin .conj s p q =>
    if predicate q then
      let (base, conds) := splitConditions p
      (base, q :: conds)
    else (.bin .conj s p q, [])
  | p => (p, [])

/-- Re-entering a cycle with the same guard must not grow a tower of ceils.
    Preserve the first occurrence of each condition along a path. -/
def attach (s : KSort) (conds : List Pat) (target : Pat) : Pat :=
  let (base, extra) := splitConditions target
  let allConds := (conds.reverse ++ extra.reverse).eraseDups
  if allConds.any (fun a => allConds.any (complement a)) then .bot s
  else allConds.foldl (conjoin s) base

/-- The loop accumulates targets in reverse order. Here the input list
    is already in discovery order, after reversing that accumulator. -/
def Guards.conditioned (s : KSort) (cs ps : List Pat) : List Pat :=
  ((ps.map (attach s cs)).filter fun a => !isBot a).eraseDups

def Guards.finish (s : KSort) (cs : List Pat) (e : Expansion) : Expansion :=
  ⟨Guards.conditioned s cs e.finals, Guards.conditioned s cs e.successors⟩

namespace Arrange

def varOrder (x y : Var) : Ordering :=
  (compare x.isSet y.isSet).then ((compare x.name y.name).then (sortOrder x.ty y.ty))

mutual
  /-- SCHEMA 2.3's order: the rank, the variant's own fields, then the
      children left to right and their number; applications of two
      different symbols keep the order they were built in. -/
  def order : Pat → Pat → Ordering
    | p, q =>
      (compare (rank p) (rank q)).then <|
      match p, q with
      | .app f ps, .app g qs =>
        if f == g then orders ps qs else .eq
      | .dv s a, .dv t b => (sortOrder s t).then (compare a b)
      | .var x, .var y => varOrder x y
      | .lit a, .lit b => compare a b
      | .top s, .top t | .bot s, .bot t => sortOrder s t
      | .un _ s a, .un _ t b => (sortOrder s t).then (order a b)
      | .bin _ s a b, .bin _ t c d => (sortOrder s t).then ((order a c).then (order b d))
      | .bind _ s x a, .bind _ t y b =>
        (sortOrder s t).then ((varOrder x y).then (order a b))
      | .test _ a s p, .test _ b t q =>
        (sortOrder a b).then ((sortOrder s t).then (order p q))
      | .cmp _ a s p q, .cmp _ b t u v =>
        (sortOrder a b).then ((sortOrder s t).then ((order p u).then (order q v)))
      | _, _ => .eq

  def orders : List Pat → List Pat → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | p :: ps, q :: qs => (order p q).then (orders ps qs)
end

/-- Stable: an operand goes before the first that is not less than it. -/
def insert (p : Pat) : List Pat → List Pat
  | [] => [p]
  | q :: qs => if order p q == .gt then q :: insert p qs else p :: q :: qs

def sortOps : List Pat → List Pat
  | [] => []
  | p :: ps => insert p (sortOps ps)

def conjuncts (s : KSort) : Pat → List Pat
  | .bin .conj t a b => if t == s then conjuncts s a ++ conjuncts s b else [.bin .conj t a b]
  | p => [p]

def rebuild (s : KSort) : List Pat → Pat
  | [] => .top s
  | [p] => p
  | p :: ps => .bin .conj s p (rebuild s ps)

def closure : Pat → Bool
  | .bind .ex .. => true
  | _ => false

def kind : Pat → Bool
  | .bind b _ x _ => x.isSet == b.fixed
  | _ => true

/-- Closed operands written under the binders of an existential closure. -/
def into (s : KSort) (closed : List Pat) : Pat → Pat
  | .bind .ex t x b =>
    if t == s then .bind .ex t x (into s closed b)
    else rebuild s (sortOps (closed ++ [.bind .ex t x b])).eraseDups
  | b => rebuild s (sortOps (closed ++ conjuncts s b)).eraseDups

/-- A closure whose body states a condition beside its term. -/
def conditioned (s : KSort) : Pat → Bool
  | .bind .ex t _ b => t == s && conditioned s b
  | .bin .conj t _ _ => t == s
  | _ => false

/-- A meet of closed terms with one conditioned existential closure is the
    closure of the meet. -/
def inward (s : KSort) (p : Pat) : Pat :=
  let ps := conjuncts s p
  match ps.filter closure, ps.filter fun r => !closure r with
  | [e], c :: cs =>
    if conditioned s e && (c :: cs).all fun a => a.closed && a.every kind then into s (c :: cs) e else p
  | _, _ => p

/-- A conjunction's operands flattened, each once, in SCHEMA 2.3's order,
    under the predicates a conditioned final writes. -/
def canonical : Pat → Pat
  | .bin .conj s a b =>
    rebuild s (sortOps (conjuncts s (canonical a) ++ conjuncts s (canonical b))).eraseDups
  | .un .neg s p => .un .neg s (canonical p)
  | .test .ceil a s p => .test .ceil a s (inward a (canonical p))
  | .bind .ex s x p => .bind .ex s x (canonical p)
  | p => p

/-- An element variable's existential closure at its own sort is the
    whole carrier. -/
def whole (s : KSort) : Pat → Pat
  | .bind .ex t x (.var y) => if !x.isSet && y == x && x.ty == s then .top s else .bind .ex t x (.var y)
  | p => p

/-- A cut by several left sides is one cut by each. -/
def deny (s : KSort) : Pat → Pat
  | .bin .disj _ a b => .bin .conj s (deny s a) (deny s b)
  | p => .un .neg s p

/-- W1 at each left side that cuts a state. -/
def cuts : Pat → Pat
  | .bin .conj s a b => .bin .conj s (cuts a) (cuts b)
  | .un .neg s p => deny s p
  | p => p

def finals (s : KSort) (e : Expansion) : Expansion :=
  ⟨e.finals.map fun p => canonical (cuts p), e.successors.map (whole s)⟩

/-- A pattern with an operand that holds only inside the sort. -/
def anchored (s : KSort) : Pat → Bool
  | .bin .conj _ a b => anchored s a || anchored s b
  | .test _ _ t _ => t == s
  | _ => false

/-- A state under each condition and under its negation. -/
def variants (s : KSort) (q : Pat) : List Pat → List Pat
  | [] => [q]
  | c :: cs =>
    (variants s q cs).flatMap fun r => [.bin .conj s r c, .bin .conj s r (.un .neg s c)]

/-- The verdicts the peers of a successor are written under and it is
    not. A successor written where a verdict of this one fails is no peer. -/
def peerVerdicts (s : KSort) (own : List Pat) (all : List (List Pat)) : List Pat :=
  (all.flatMap fun conds =>
    if own.any (fun p => (p matches .test .ceil ..) && conds.contains (.un .neg s p)) then []
    else conds.filter fun c =>
      (c matches .test .ceil ..) && !own.contains c && !own.contains (.un .neg s c)).eraseDups

/-- Open verdicts are split on: a successor stands under each verdict of
    its peers and under its negation. A successor whose peers leave more
    than two verdicts open is kept as written. -/
def verdicts (s : KSort) (e : Expansion) : Expansion :=
  let all := e.successors.map fun q => (splitConditions q).2
  ⟨e.finals, e.successors.flatMap fun q =>
    let cs := peerVerdicts s (splitConditions q).2 all
    if anchored s q && cs.length ≤ 2 then variants s q cs else [q]⟩

end Arrange

def cutParts : Pat → List Pat
  | .bin .disj _ a b => cutParts a ++ cutParts b
  | p => [p]

def peel : Pat → Pat × List Pat
  | .bin .conj _ p (.un .neg _ c) =>
    let rest := peel p
    (rest.1, rest.2 ++ cutParts c)
  | p => (p, [])

namespace Context

/-- The one argument of a total head carries the definedness of the
    whole application. -/
def narrow (ctx : Context) : Nat → Pat → Pat
  | 0, p => p
  | n + 1, p =>
    match p with
    | .app h [q] => if ctx.total h then ctx.narrow n q else p
    | _ => p

def narrowFuel : Nat := 64

/-- The source is inhabited exactly when its narrowed subterm is. -/
def reachable (ctx : Context) (s : KSort) (p : Pat) : Pat :=
  let q := ctx.narrow narrowFuel p
  match ctx.sig.result? q with
  | some a => ctx.defined a s q
  | none => ctx.defined s s p

/-- Whether a result has a value. A term with a value under a predicate
    has one exactly where the predicate holds. -/
def alive (ctx : Context) (s : KSort) : Pat → Pat
  | .bin .conj t q c =>
    if t == s && predicate c && ctx.inhabited q then c else ctx.reachable s (.bin .conj t q c)
  | p => ctx.reachable s p

def blocker (ctx : Context) (s : KSort) (pre : Pat) : Except End Pat :=
  if ctx.inhabited pre then .ok (.top s)
  else
    match selected ctx.readings Point.blocking with
    | some v =>
      if v = "applied-blocks" then .ok (.top s)
      else if v = "undefined-rhs-does-not-block" then .ok (ctx.alive s pre)
      else .error (.unsupported "unsupported:readings-inadmissible")
    | none => .error (.openPoints { first := Point.blocking.entry })

def matchFuel : Nat := 4096

def matchLimit : Nat := 64

/-- Each candidate carries the residual domain of the left side under its
    bindings. An instantiated shape equal to the source needs no test. -/
def candidates (ctx : Context) (s : KSort) (lhs shape condition base : Pat) :
    Option (List (Bindings × Pat)) :=
  match ctx.solve matchFuel [] [(s, shape, base)] with
  | none => none
  | some found =>
    let envs := found.eraseDups
    if envs.length ≤ matchLimit ∧ (∀ env ∈ envs, (env.map Prod.fst).Nodup) ∧
        envs.all (fun env => env.all fun b => lhs.freeVars.contains b.1) = true then
      some (envs.map fun env =>
        (env, if ctx.applyBindings env shape == base then ctx.applyBindings env condition
          else ctx.applyBindings env lhs))
    else none

def decides (ctx : Context) (lhs source : Pat) (env : Bindings) : Bool :=
  let inst := ctx.applyBindings env lhs
  inst == source || ctx.apart inst source || ctx.apart source inst

/-- Several candidates stay in the domain as a disjunction of solved forms. -/
def specialize (ctx : Context) (s : KSort) (lhs source : Pat) : Bindings × Pat :=
  let (shape, condition) := match lhs with
    | .bin .conj _ shape cond => (shape, cond)
    | _ => (lhs, Pat.top s)
  let source := (splitConditions source).1
  match ctx.bindTree [] shape source with
  | some env => (env, ctx.applyBindings env condition)
  | none =>
    match ctx.candidates s lhs shape condition source with
    | some [] => ([], .bot s)
    | some [one] => one
    | some many => ([], solved s many)
    | none =>
      let env := ctx.forced [] shape source
      if env.isEmpty || !ctx.decides lhs source env then ([], lhs)
      else (env, ctx.applyBindings env lhs)

def checkedBinding (ctx : Context) (b : Var × Pat) : Bool :=
  !b.1.isSet && ctx.singleton b.2 && b.2.closed &&
    ctx.sig.result? b.2 == some b.1.ty && b.2.every (P1.nodeOK ctx.sig [])

/-- One solved form, instantiated. An empty overlap contributes nothing. -/
def solvedCase (ctx : Context) (s : KSort) (source guardPat result : Pat)
    (c : Bindings × Pat) : Contribution :=
  let applicable := ctx.both s (ctx.applyBindings c.1 c.2) (ctx.applyBindings c.1 guardPat)
  let overlap := ctx.both s source applicable
  if isBot overlap then ⟨.bot s, .bot s⟩
  else
    ⟨close s applicable,
      close s (ctx.both s (ctx.applyBindings c.1 result) (ctx.defined s s overlap))⟩

def flat : Pat → Bool := Pat.every fun
  | .bind .. => false
  | _ => true

def valueBindings (ctx : Context) (env : Bindings) (vs : List Var) : Bool :=
  vs.all fun x => (env.lookup x).any fun q => !x.isSet && ctx.singleton q &&
    ctx.sig.result? q == some x.ty && q.every (P1.nodeOK ctx.sig [])

/-- A syntactic instance of the left side. Every bound term has at most
    one value, so the source lies inside the left side at one valuation,
    even below a head that is not injective. -/
def directInstance? (ctx : Context) (s : KSort) (lhs view : Pat) : Option Bindings :=
  let (shape, condition) := match lhs with
    | .bin .conj _ shape cond => (shape, cond)
    | _ => (lhs, Pat.top s)
  match matchEquation ctx.atMostOne [] shape view with
  | some θ => if isTop (ctx.applyBindings θ condition) then some θ else none
  | none => none

/-- A conjunction below an application may bind several variables to
    the same singleton. Check the whole instantiated pattern again. -/
def instance? (ctx : Context) (s : KSort) (lhs view : Pat) : Option Bindings :=
  match ctx.directInstance? s lhs view with
  | some θ => some θ
  | none => do
    guard (!lhs.every fun | .bin .conj .. => false | _ => true)
    let θ ← matchHint ctx.singleton [] lhs view
    let p := lhs.subst KSort.var (fun x => θ.lookup x)
    guard (flat lhs && ctx.valueBindings θ lhs.freeVars && ctx.lawTyped s p && ctx.normalize p == view)
    return θ

/-- A variable at the only argument can take the particular witness
    supplied by an application, even if the argument has many values. -/
def unaryDomain (ctx : Context) : Pat → Pat → Bool
  | .app h [.var x], .app g [q] =>
      h == g && !x.isSet && ctx.sig.result? q == some x.ty && q.every (P1.nodeOK ctx.sig [])
  | _, _ => false

/-- A closed right side has one image whichever valuation matched. Where
    the source is an instance of the domain and nothing blocks, the whole
    source is consumed and the successor holds where the source does. -/
def inside (ctx : Context) (s : KSort) (source domain guardPat : Pat) : Bool :=
  let view := ctx.matchView domain (peel source).1
  isTop guardPat && ((ctx.instance? s domain view).isSome || ctx.unaryDomain domain view)

def covers (ctx : Context) (s : KSort) (source domain guardPat result : Pat) : Bool :=
  result.closed && ctx.inside s source domain guardPat

def carried (ctx : Context) (s : KSort) (state : Pat) (cuts : List Pat) (base : Pat) : Pat :=
  cuts.foldl (fun acc c => conjoin s acc (neg s (ctx.defined s s (ctx.both s state c)))) base

def consumed (ctx : Context) (s : KSort) (source result : Pat) : Pat :=
  let parts := peel source
  if parts.2.isEmpty then ctx.both s result (ctx.reachable s source)
  else if ctx.atMostOne parts.1 then
    ctx.carried s parts.1 parts.2 (ctx.both s result (ctx.reachable s parts.1))
  else ctx.both s result (ctx.defined s s source)

/-- Replace the variables of each solved form by their values. Any other
    domain not covering the source keeps the symbolic contribution. -/
def resolve (ctx : Context) (s : KSort) (source domain guardPat result : Pat)
    (base : Contribution) : Contribution :=
  match unsolved s domain with
  | none => base
  | some cases =>
    if (∀ c ∈ cases, (c.1.map Prod.fst).Nodup) ∧
        cases.all (fun c => c.1.all ctx.checkedBinding) = true then
      Contribution.join s (cases.map (ctx.solvedCase s source guardPat result))
    else base

def settle (ctx : Context) (s : KSort) (source domain guardPat result : Pat)
    (base : Contribution) : Contribution :=
  if ctx.covers s source domain guardPat result then
    ⟨source, ctx.consumed s source result⟩
  else
    let c := ctx.resolve s source domain guardPat result base
    if ctx.inside s source domain guardPat then ⟨source, c.target⟩ else c

def cardinalityGap (ctx : Context) (rhs : Pat) : End :=
  let single := { ctx with readings := (Point.cardinality.key, "one-value") :: ctx.readings }
  if (selected ctx.readings Point.cardinality).isNone && single.atMostOne rhs then
    .openPoints { first := Point.cardinality.entry }
  else .unsupported "unsupported:unbuilt"

def image (ctx : Context) (s : KSort) (source applicable result : Pat) : Pat :=
  let target := ctx.both s result (ctx.defined s s (ctx.both s source applicable))
  if result.closed then
    let parts := peel source
    if !parts.2.isEmpty && ctx.atMostOne parts.1 then
      ctx.carried s parts.1 parts.2
        (ctx.both s result (ctx.defined s s (ctx.both s parts.1 (close s applicable))))
    else if !target.closed then
      ctx.both s result (ctx.defined s s (ctx.both s source (close s applicable)))
    else close s target
  else close s target

def emit (ctx : Context) (s : KSort) (source domain guardPat : Pat) (rhs raw : Unit → Pat) :
    Except End Contribution :=
  let applicable := ctx.both s domain guardPat
  let overlap := ctx.both s source applicable
  if isBot overlap then .ok ⟨.bot s, .bot s⟩
  -- Check before closing free variables. An existential already inside
  -- the right side may still denote several possible witnesses.
  else
    let result := rhs ()
    if ctx.resultBound result || ctx.resultBound (raw ()) then
      .ok (ctx.settle s source domain guardPat result
        ⟨close s applicable, ctx.image s source applicable result⟩)
    else .error (ctx.cardinalityGap result)

def attempt (ctx : Context) (source : Pat) (r : Schemas.Instance) (env : Bindings) (domain : Pat) :
    Except End Contribution :=
  let s := r.sort
  if isBot (ctx.both s source domain) then .ok ⟨.bot s, .bot s⟩
  else
    match ctx.blocker s (ctx.applyBindings env r.blocker) with
    | .error err => .error err
    | .ok guardPat =>
      ctx.emit s source domain guardPat (fun _ => ctx.applyBindings env r.rhs)
        (fun _ => r.rhs.subst KSort.var (fun x => env.lookup x))

/-- With applied blocking, the blocker cannot depend on the right side.
    Do not evaluate the entire program twice to recover that constant. -/
def fastGate (ctx : Context) (r : Schemas.Instance) (env : Bindings) : Except End Pat :=
  if selected ctx.readings Point.blocking == some "applied-blocks" then .ok (.top r.sort)
  else ctx.blocker r.sort (ctx.applyBindings env r.blocker)

theorem fastGate_eq (ctx : Context) (r : Schemas.Instance) (env : Bindings) :
    ctx.fastGate r env = ctx.blocker r.sort (ctx.applyBindings env r.blocker) := by
  unfold fastGate
  split
  next h => simp [blocker, eq_of_beq h]
  · rfl

def fastAttempt (ctx : Context) (source : Pat) (r : Schemas.Instance) (env : Bindings) (domain : Pat) :
    Except End Contribution :=
  let s := r.sort
  if isBot (ctx.both s source domain) then .ok ⟨.bot s, .bot s⟩
  else
    match ctx.fastGate r env with
    | .error err => .error err
    | .ok guardPat =>
      ctx.emit s source domain guardPat (fun _ => ctx.applyBindings env r.rhs)
        (fun _ => r.rhs.subst KSort.var (fun x => env.lookup x))

@[csimp] theorem attempt_eq_fast : @attempt = @fastAttempt := by
  funext ctx p r env domain
  simp only [fastAttempt, fastGate_eq, attempt]

/-- A negative equality is symmetric and its truth is independent of
    the predicate's result sort. Check the two operands together. -/
def excludesPair (ctx : Context) (x y : Pat) (f : Formula) : Bool :=
  match f.body with
  | .un .neg t (.cmp .eq _ u a b) =>
    t == u && f.params.isEmpty && ctx.sig.sortOK [] t && flat a && flat b &&
      (matchOpenArgs [] [a,b] [x,y]).any (fun env =>
        ctx.valueBindings env (a.freeVars ++ b.freeVars) &&
          a.subst KSort.var (fun v => env.lookup v) == x &&
          b.subst KSort.var (fun v => env.lookup v) == y) && factAxiom ctx.sig f
  | _ => false

def resolveGuard (ctx : Context) : Pat → Pat
  | p@(.un .neg s (.cmp .eq _ _ x y)) =>
    if ctx.sig.axioms.any (ctx.excludesPair x y) || ctx.sig.axioms.any (ctx.excludesPair y x)
    then .top s else p
  | p => p

/-- A written disjointness sentence can be about these particular
    applications without separating their heads at every argument. -/
def excludesMeet (ctx : Context) (s : KSort) (x y : Pat) : Bool :=
  ctx.sig.axioms.any fun f =>
    match f.body with
    | .un .neg t (.bin .conj u a b) =>
      t == s && u == s && ((a == x && b == y) || (a == y && b == x)) &&
        f.params.isEmpty && factAxiom ctx.sig f
    | _ => false

/-- Ground matching is an optimization. For a residual match the common
    free variables are existentially closed *outside* the conjunction, so the
    condition and the successor refer to the same valuation. -/
def contribution (ctx : Context) (source : Pat) (r : Schemas.Instance) : Except End Contribution :=
  let s := r.sort
  let lhs := ctx.normalize r.lhs
  let view := ctx.matchView lhs source
  if isBot source || ctx.apart lhs view || ctx.apart view (splitConditions lhs).1 ||
      ctx.refutedGuard ctx.singleton lhs || ctx.excludesMeet s lhs view then
    .ok ⟨.bot s, .bot s⟩
  else
    let (env, domain) := ctx.specialize s lhs view
    ctx.attempt source r env (ctx.resolveGuard domain)

def openInstance (ctx : Context) (lhs view : Pat) : Bool :=
  match matchOpen [] lhs view with
  | some θ => θ.all fun b => !b.1.isSet && ctx.atMostOne b.2 &&
      ctx.sig.result? b.2 == some b.1.ty && b.2.every (P1.nodeOK ctx.sig [])
  | none => false

def openImage (ctx : Context) (s : KSort) (source applicable result : Pat) : Pat :=
  let parts := peel source
  if !parts.2.isEmpty && ctx.atMostOne parts.1 then
    ctx.carried s parts.1 parts.2
      (ctx.both s result (ctx.defined s s (ctx.both s parts.1 (close s applicable))))
  else ctx.both s result (ctx.defined s s (ctx.both s source (close s applicable)))

/-- Whether the pattern is built from variables and injective symbols alone
    below each application it writes. -/
def rigid (ctx : Context) : Pat → Bool := Pat.every fun
  | .app h _ => ctx.injective h
  | _ => true

/-- A right side that keeps variables of a left side built from injective
    symbols takes, at a syntactic instance of that left side, the terms
    the source writes for them. -/
def openSuccessor (ctx : Context) (s : KSort) (source lhs guardPat result : Pat) :
    Option Contribution :=
  let view := ctx.matchView lhs (peel source).1
  match matchOpen [] lhs view with
  | none => none
  | some θ =>
    if isTop guardPat && ctx.openInstance lhs view && ctx.rigid lhs && flat result &&
        ctx.atMostOne result && result.freeVars.all (fun x => (θ.lookup x).isSome) then
      some ⟨source, ctx.consumed s source (result.subst KSort.var fun x => θ.lookup x)⟩
    else none

def openContribution (ctx : Context) (source : Pat) (r : Schemas.Instance) : Option Contribution :=
  let s := r.sort
  let lhs := ctx.normalize r.lhs
  let view := ctx.matchView lhs source
  if r.freeVars.any source.freeVars.contains then none
  else if isBot source || ctx.apart lhs view || ctx.apart view (splitConditions lhs).1 ||
      ctx.refutedGuard ctx.singleton lhs then
    some ⟨.bot s, .bot s⟩
  else
    match ctx.blocker s (ctx.normalize r.blocker) with
    | .error _ => none
    | .ok guardPat =>
      let applicable := ctx.both s lhs guardPat
      let result := ctx.normalize r.rhs
      if isBot (ctx.both s source applicable) then some ⟨.bot s, .bot s⟩
      else if !(result.closed && ctx.atMostOne result) then
        ctx.openSuccessor s source lhs guardPat result
      else if isTop guardPat && ctx.openInstance lhs (ctx.matchView lhs (peel source).1) then
        some ⟨source, ctx.consumed s source result⟩
      else some ⟨close s applicable, ctx.openImage s source applicable result⟩

def pin? (text : String) (f : Formula) : Option String :=
  match f.body with
  | .cmp .eq (.var a) (.var b) (.dv (.var c) t) (.dv (.var d) u) =>
    if a == b && b == c && c == d && t == text then some u else none
  | .cmp .eq (.var a) (.var b) (.dv (.var c) t)
      (.bin .conj (.var d) (.top (.var e)) (.dv (.var g) u)) =>
    if a == b && b == c && c == d && d == e && e == g && t == text then some u else none
  | .bind .all (.var a) x (.cmp .eq (.var b) (.var c) (.dv (.var d) t) (.dv (.var e) u)) =>
    if a == b && b == c && c == d && d == e && x.ty == .var a && t == text then some u else none
  | _ => none

def identityAlias (s : KSort) (h : Head) : Sentence → Bool
  | .aliasDecl _ (.app g [.var x]) (.var y) =>
    !x.isSet && x == y && x.ty.subst (fun _ => s) == s && g.subst (fun _ => s) == h
  | _ => false

/-- Look for a single-valued spelling of a held term. A token needs a
    written equality or a call that normalizes to it. An identity alias
    can be removed at the checked sort instance. -/
def explainTerm (ctx : Context) : Pat → Pat
  | p@(.dv s t) =>
    if ctx.uniqueToken s t then p else
    match ctx.sig.axioms.findSome? (fun f =>
        if factAxiom ctx.sig f then pin? t f else none) with
    | some u => ctx.retain p (.dv s u)
    | none =>
      let calls := ctx.sig.sentences.filterMap fun
        | .symbol d | .aliasDecl d .. =>
          if d.args.isEmpty && d.params.isEmpty then some (Pat.app ⟨d.name, []⟩ []) else none
        | _ => none
      match calls.find? (fun q => ctx.sig.result? q == some s && q.every (P1.nodeOK ctx.sig []) &&
          ctx.resultBound q && ctx.normalize q == p) with
      | some q => ctx.retain p q
      | none => p
  | p@(.app h [q]) =>
    match ctx.sig.result? q with
    | some s =>
      if ctx.sig.sentences.any (identityAlias s h) then ctx.retain p q else p
    | none => p
  | p => p

def key (p : Pat) : Pat := Schemas.ground (Schemas.keys p) KSort.var p

/-- Closed results and blockers do not observe the names in the domain.
    Give equivalent domains one representative for the residual cut. -/
def representative (ctx : Context) (src : Pat) (r : Schemas.Instance) : Pat :=
  if r.rhs.closed && r.blocker.closed && !r.lhs.closed then
    let k := key r.lhs
    let names := ctx.sig.rules.map Rule.lhs
    let choices := if src.closed then names else names ++ [k]
    (choices.find? fun q =>
      ctx.sig.result? q == some r.sort && q.every (P1.nodeOK ctx.sig []) &&
      !(q.freeVars.any Var.isSet) && !(q.freeVars.any src.freeVars.contains) && key q == k).getD r.lhs
  else r.lhs

def revise (ctx : Context) (src : Pat) (r : Schemas.Instance) : Schemas.Instance :=
  {r with lhs := ctx.representative src r,
          rhs := if ctx.groundMode || ctx.resultBound r.rhs then r.rhs else r.rhs.bottomUp ctx.explainTerm}

def generalFirst (f : Formula) (a : Pat) : Bool :=
  match a with
  | .app h _ => (overloadPairs f).any fun pair => pair.2 == h.name
  | _ => false

/-- Use the general side of a written overload equation. Match only
    singleton arguments and reconstruct the entire specific side. -/
def overloadAt (ctx : Context) (s : KSort) (p : Pat) (f : Formula) : Option Pat := do
  guard (hasOverload f.conventions && factAxiom ctx.sig f)
  let .cmp .eq _ (.var _) a b := f.body | none
  let vs := Schemas.keys a ++ Schemas.keys b
  let left := Schemas.ground vs (fun _ => s) (if generalFirst f a then a else b)
  let right := Schemas.ground vs (fun _ => s) (if generalFirst f a then b else a)
  let env ← matchOpen [] right p
  guard (flat left && flat right &&
    ctx.valueBindings env (left.freeVars ++ right.freeVars) &&
    right.subst KSort.var (fun x => env.lookup x) == p)
  return left.subst KSort.var (fun x => env.lookup x)

def generalizeCall (ctx : Context) (s : KSort) (p : Pat) : Pat :=
  match ctx.sig.axioms.findSome? (ctx.overloadAt s p) with
  | some q => ctx.retain p q
  | none => p

def guardLast : Pat → Pat
  | .bin .conj s a b =>
    if predicate a && !predicate b then .bin .conj s b a else .bin .conj s a b
  | p => p

/-- An element variable cannot equal a cover containing two
    inhabited, disjoint terms. -/
def multiple (ctx : Context) (t : KSort) (q : Pat) : Bool :=
  ctx.onlyValue? t == some q &&
    (let constants := (ctx.sig.declarations.map fun d => Pat.app ⟨d.name, []⟩ []).filter fun a =>
       ctx.sig.result? a == some t && a.every (P1.nodeOK ctx.sig []) && ctx.inhabited a
     constants.any fun a => constants.any (ctx.apart a))

def rejectMany (ctx : Context) : Pat → Pat
  | p@(.cmp .eq t s (.var x) q) =>
    if !x.isSet && ctx.multiple t q then .bot s else p
  | p => p

/-- t407's covered-only representation keeps the original blocker even
    when t493 rule 5 would separate the generalized applications. -/
def generalApart (ctx : Context) (a b : Pat) : Bool :=
  let eligible := fun p => Pat.every (fun
    | .app h _ => !ctx.coveredOnly h
    | _ => true) p
  ctx.apart a b && eligible a && eligible b

/-- A common signature can expose either a disjoint argument or a
    direct instance. Leave unresolved symbolic cuts in the input notation. -/
def comparisonView (ctx : Context) (s : KSort) (lhs src : Pat) : Pat × Pat :=
  let lhs := (guardLast lhs).bottomUp ctx.rejectMany
  if ctx.info.overloads.isEmpty || !src.fits 256 then (lhs, src)
  else
    let a := lhs.bottomUp (ctx.generalizeCall s)
    let b := src.bottomUp (ctx.generalizeCall s)
    if ctx.generalApart a b || (ctx.instance? s a b).isSome then (a,b) else (lhs,src)

/-- Return a complete cut in the original source notation so that the
    residual simplifies even when matching used an equivalent overload. -/
def groundRow (ctx : Context) (src : Pat) (r : Schemas.Instance) : Except End Contribution :=
  let pair := ctx.comparisonView r.sort r.lhs src
  match ctx.contribution pair.2 { r with lhs := pair.1 } with
  | .error err => .error err
  | .ok c => .ok (if c.blocks == pair.2 then { c with blocks := src } else c)

def contributeRow (ctx : Context) (source : Pat) (r : Schemas.Instance) :
    Except End Contribution :=
  let r := ctx.revise source r
  if source.closed then ctx.groundRow source r
  else
    match ctx.openContribution source r with
    | some c => .ok c
    | none => .error (.unsupported "unsupported:nonground")

/-- The rows of this row's rule at every choice of closed sorts for the
    parameters that the requested sort leaves open. -/
def kin (ctx : Context) (r : Schemas.Instance) : Except End (List Schemas.Instance) :=
  match Schemas.closed ctx.sig with
  | none => .error (.unsupported "unsupported:sortvar")
  | some cs =>
    let rows := (Schemas.members ctx.sig cs r.sort r.source).map (Schemas.settle ctx.readings)
    if rows.any (fun m => m.freeVars.any Var.isSet) then
      .error (.unsupported "unsupported:setvar")
    else .ok rows

/-- A row whose requested sort fixes every parameter stands for its whole
    rule. Otherwise the rule contributes the union over its family. -/
def contribute (ctx : Context) (source : Pat) (r : Schemas.Instance) : Except End Contribution :=
  if Schemas.determines r.source || Schemas.sole ctx.sig r.sort || Schemas.bound r.source then
    ctx.contributeRow source r
  else
    match ctx.kin r with
    | .error e => .error e
    | .ok rows =>
      match rows.mapM (ctx.contributeRow source) with
      | .error e => .error e
      | .ok parts => .ok (Contribution.join r.sort parts)

end Context

/-- All peers at the current rank see the same source. The blocker is
    their union so far. Store prior targets in reverse discovery order. -/
structure Sweep where
  source : Pat
  blocked : Pat
  targets : List Pat

namespace Sweep

def residual (q : Sweep) (s : KSort) : Pat := conjoin s q.source (neg s q.blocked)

def finish (q : Sweep) (s : KSort) : Expansion :=
  ⟨[q.residual s], q.targets.reverse.flatMap branches⟩

def add (q : Sweep) (s : KSort) (c : Contribution) : Sweep :=
  ⟨q.source, disjoin s q.blocked c.blocks, c.target :: q.targets⟩

def advance (q : Sweep) (s : KSort) (rank : Int) : List Ranked → Sweep
  | [] => q
  | next :: _ =>
    if rank = next.rank then q else ⟨q.residual s, .bot s, q.targets⟩

end Sweep

namespace Context

/-- Structural recursion on the remaining schedule. A bottom source at
    the beginning of a rank discharges all later ranks. No semantic
    separation test is needed to compute the set difference. -/
def sweep (ctx : Context) (s : KSort) : List Ranked → Sweep → Except End Expansion
  | [], q => .ok (q.finish s)
  | i :: rest, q =>
    if isBot q.source then .ok (q.finish s)
    else
      match ctx.contribute q.source i.row with
      | .error e => .error e
      | .ok c => ctx.sweep s rest ((q.add s c).advance s i.rank rest)

def expandBase (ctx : Context) (s : KSort) (rules : List Ranked) (base : Pat) :
    Except End Expansion :=
  ctx.sweep s rules ⟨base, .bot s, []⟩

/-- The disjuncts written in a blocked region. -/
def alternatives : Pat → List Pat
  | .bin .disj _ a b => alternatives a ++ alternatives b
  | p => [p]

/-- Both lie in a sort of at most one element, and the second has one. -/
def listedOne (ctx : Context) (state c : Pat) : Bool :=
  ctx.info.oneSorts.any fun s =>
    ctx.sig.result? state == some s && ctx.sig.result? c == some s &&
      state.every (P1.nodeOK ctx.sig []) && c.every (P1.nodeOK ctx.sig []) && ctx.inhabited c

/-- As `listedOne`, or the sort is bounded to one element by its
    sentences. -/
def oneSorted (ctx : Context) (state c : Pat) : Bool :=
  ctx.listedOne state c ||
  (ctx.info.collapsible && match ctx.sig.result? state with
    | some s =>
      ctx.oneSort collapseFuel s && ctx.sig.result? c == some s &&
        state.every (P1.nodeOK ctx.sig []) && c.every (P1.nodeOK ctx.sig []) && ctx.inhabited c
    | none => false)

/-- An equation at the state's head gives one of the cut's alternatives,
    the state and an alternative are values of one call, both lie in a
    sort of one element, or the state is itself an alternative, so the
    state lies inside the cut. -/
def heldSame (ctx : Context) (state cut : Pat) : Bool :=
  (match state with
  | .app h args =>
    match ctx.info.equations[h.name]? with
    | none => false
    | some eqns => eqns.any fun e =>
      match ctx.applyEquation? ctx.simplify (state.nodeCount + 64) h args e with
      | some c => (alternatives cut).contains c
      | none => false
  | _ => false) || (alternatives cut).any (ctx.sameValue state) ||
    (alternatives cut).any (ctx.oneSorted state) || (alternatives cut).contains state

/-- A state of at most one value that was cut by a left side cannot also
    share an element with it, nor can a state an equation places inside it
    or one whose normal form is empty. -/
def void (ctx : Context) (s : KSort) (p : Pat) : Bool :=
  let parts := splitConditions p
  match parts.1 with
  | .bin .conj _ state (.un .neg _ cut) =>
    ((ctx.atMostOne state &&
      (parts.2.any fun c =>
        match c with
        | .test .ceil _ _ (.bin .conj _ a b) =>
          (a == state && (alternatives cut).contains b) ||
            (b == state && (alternatives cut).contains a)
        | _ => false)) || ctx.heldSame state cut || isBot (ctx.normalize p)) &&
      (ctx.sig.result? p == some s && p.every (P1.nodeOK ctx.sig []))
  | _ => false

/-- Drop the outputs that denote nothing. -/
def prune (ctx : Context) (s : KSort) (e : Expansion) : Expansion :=
  ⟨e.finals.filter fun p => !ctx.void s p, e.successors.filter fun p => !ctx.void s p⟩

/-- Large residual existential images already contain normalized rule
    instances. Keep the exact symbolic image instead of walking its history
    again for optional simplifications on each search tick. -/
def sourceForm (ctx : Context) (p : Pat) : Pat :=
  if !p.closed then p
  else if (match p with | .bind .ex .. => !p.fits 256 | _ => false) then p else ctx.normalize p

/-- Every occurrence of a term read as another. -/
def swap (t v : Pat) : Pat → Pat := Pat.bottomUp fun q => if q == t then v else q

/-- The applications a pattern writes. -/
def calls : Pat → List Pat := Pat.fold fun p subs =>
  match p with
  | .app .. => p :: subs.flatten
  | _ => subs.flatten

/-- A base under the conditions of its state and the conjuncts of one
    more condition. -/
def casePart (s : KSort) (conds : List Pat) (base cond : Pat) : Pat :=
  attach s conds ((EquationOrder.conjuncts cond).foldl (fun acc c => .bin .conj s acc c) base)

/-- A closed state with one call its equations leave to conditions is the
    union of the states that read the call as each value under its
    condition, and of the state itself where every condition fails. A
    state with several such calls is kept whole. -/
def caseParts (ctx : Context) (s : KSort) (q : Pat) : List Pat :=
  let parts := splitConditions q
  if ctx.groundMode || !q.closed then [q]
  else
    match (calls parts.1).eraseDups.filterMap fun t =>
        (ctx.stateCases? s q parts.2 t).map fun found => (t, found) with
    | [(t, cases, rest)] =>
      let read := cases.map fun c => (swap t c.1 parts.1, c.2)
      let out := read.map (fun c => casePart s parts.2 c.1 c.2) ++ [casePart s parts.2 parts.1 rest]
      let typed := fun a => ctx.sig.result? a == some s && a.every (P1.nodeOK ctx.sig [])
      if read.all (fun c => typed c.1) && out.all typed then out.filter fun a => !isBot a
      else [q]
    | _ => [q]

/-- A fact a value is held under, written at any result sort. -/
def heldCondition : Pat → Bool
  | .test .ceil .. => true
  | .un .neg s (.test .ceil _ t _) => s == t
  | _ => false

def atSort (s : KSort) : Pat → Pat
  | .test .ceil k _ body => .test .ceil k s body
  | .un .neg _ (.test .ceil k _ body) => .un .neg s (.test .ceil k s body)
  | p => p

/-- The values a term has under facts of which at most one list holds:
    one value under its facts, or two values under a fact and its negation. -/
def heldValues : Pat → Option (List (Pat × List Pat))
  | .bin .disj _ l r =>
    match splitConditions l, splitConditions r with
    | (v, [c]), (w, [d]) =>
      if heldCondition c && heldCondition d && complement c d then some [(v, [c]), (w, [d])] else none
    | _, _ => none
  | .bin .conj s p c =>
    match splitConditions (.bin .conj s p c) with
    | (v, d :: ds) => if (d :: ds).all heldCondition then some [(v, d :: ds)] else none
    | _ => none
  | _ => none

mutual
  /-- An application of an argument that denotes nothing. -/
  def dead : Pat → Bool
    | .bot _ => true
    | .app _ args => deadArgs args
    | _ => false

  def deadArgs : List Pat → Bool
    | [] => false
    | p :: ps => dead p || deadArgs ps
end

def subterms : Pat → List Pat := Pat.fold fun p subs => p :: subs.flatten

def heldPart (s : KSort) (conds : List Pat) (base : Pat) (facts : List Pat) : Pat :=
  attach s conds ((facts.map (atSort s)).foldl (fun acc c => .bin .conj s acc c) base)

/-- A closed state with a term held under facts the theory leaves open
    is the union of the states that read the term as each value under
    its facts. Where no list of facts holds the state denotes nothing. -/
def heldParts (ctx : Context) (s : KSort) (q : Pat) : List Pat :=
  let parts := splitConditions q
  if ctx.groundMode || !q.closed then [q]
  else
    match (subterms parts.1).findSome? fun g => (heldValues g).map fun alts => (g, alts) with
    | some (g, alts) =>
      match ctx.sig.result? g with
      | some r =>
        let typed := fun t a => ctx.sig.result? a == some t && a.every (P1.nodeOK ctx.sig [])
        let out := alts.map fun alt => heldPart s parts.2 (swap g alt.1 parts.1) alt.2
        if typed r g && g.closed && typed r (.bot r) && dead (swap g (.bot r) parts.1) &&
            alts.all (fun alt => typed r alt.1 && alt.1.closed && typed s (swap g alt.1 parts.1) &&
              alt.2.all fun c => typed s (atSort s c)) && out.all (typed s) then
          out.filter fun a => !isBot a
        else [q]
      | none => [q]
    | none => [q]

def stateParts (ctx : Context) (s : KSort) (q : Pat) : List Pat :=
  (ctx.caseParts s q).flatMap (ctx.heldParts s)

def expandPart (ctx : Context) (s : KSort) (rules : List Ranked) (q : Pat) : Except End Expansion :=
  let parts := splitConditions q
  match ctx.expandBase s rules parts.1 with
  | .error err => .error err
  | .ok raw =>
    .ok (Arrange.finals s (Arrange.verdicts s (ctx.prune s (Guards.finish s parts.2 raw))))

def combine (results : List Expansion) : Expansion :=
  ⟨(results.flatMap Expansion.finals).eraseDups,
    (results.flatMap Expansion.successors).eraseDups⟩

/-- An empty schedule certifies finality at this sort. Equations can still
    reduce the source even when other sorts have rewrite rules, but internal
    evaluation cuts report `unsupported:search-bound` instead of silent finals. -/
def rulelessFinals? (ctx : Context) (s : KSort) (p : Pat) : Except End (List Pat) :=
  if !p.finalForm then .error (.unsupported "unsupported:fixpoint")
  else if p.closed then
    match ctx.normalizeChecked p with
    | none => .error (.unsupported "unsupported:search-bound")
    | some norm =>
      let qs := branches norm
      .ok (if qs.all (fun q => q.finalForm && ctx.lawTyped s q) then qs else [p])
  else .ok [p]

def expand (ctx : Context) (s : KSort) (rules : List Ranked) (p : Pat) : Except End Expansion :=
  if !p.finalForm then .error (.unsupported "unsupported:fixpoint")
  else if rules.isEmpty then (ctx.rulelessFinals? s p).map fun qs => ⟨qs, []⟩
  else
    match ctx.stateParts s (ctx.sourceForm p) with
    | [q] => ctx.expandPart s rules q
    | qs =>
      match qs.mapM (ctx.expandPart s rules) with
      | .error err => .error err
      | .ok results => .ok (combine results)

def noEdges (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f =>
    match f.body with
    | .un .neg t (.un .next u (.var x)) =>
      t == s && u == s && x.ty == s && !x.isSet && f.params.isEmpty && factAxiom ctx.sig f
    | _ => false

/-- A written intersection with a single-valued state forces its value
    into the domain. Instantiate formula parameters at the request sort. -/
def writtenOverlap (ctx : Context) (s : KSort) (lhs p : Pat) : Bool :=
  ctx.atMostOne p && ctx.sig.axioms.any fun f =>
    match f.body with
    | .cmp .mem _ (.var _) a b =>
      let vs := Schemas.keys a ++ Schemas.keys b
      Schemas.ground vs (fun _ => s) b == p &&
        Schemas.ground vs (fun _ => s) a == key lhs && factAxiom ctx.sig f
    | _ => false

/-- Instantiate a subsort schema at the common result of two cast paths. -/
def edgeAt (sig : Signature) (s a b : KSort) : Bool :=
  sig.axioms.any fun f => f.conventions.any fun attr =>
    match attr with
    | .app ⟨"subsort", [u, v]⟩ [] =>
      u.subst (fun _ => s) == a && v.subst (fun _ => s) == b
    | _ => false

/-- Compare c → b → s with c → a → s by factoring through c → s.
    The second path supplies the witness for the variable of sort a. -/
def castDomain (sig : Signature) (s : KSort) (lhs p : Pat) : Bool :=
  match lhs, p with
  | .app ⟨"inj", [a,t]⟩ [.var x],
    .app ⟨"inj", [b,u]⟩ [.app ⟨"inj", [c,d]⟩ [q]] =>
    t == s && u == s && d == b && x.ty == a && !x.isSet &&
    c != b && b != s && c != s && c != a && a != s &&
    sig.result? q == some c && q.every (P1.nodeOK sig []) &&
    sig.profile? (injection c a).head == some ([c],a) &&
    sig.sortOK [] c && sig.sortOK [] a &&
    edgeAt sig s c b && edgeAt sig s b s && edgeAt sig s c a && edgeAt sig s a s &&
    uniqueInjection sig
  | _, _ => false

/-- An application needs an argument even when its head is partial.
    In a singleton sort a pattern apart from an inhabited term is empty. -/
def impossibleArg (ctx : Context) : Pat → Bool
  | .app _ [q] => ctx.sig.declarations.any fun d =>
    let a := Pat.app ⟨d.name, []⟩ []
    ctx.listedOne q a && ctx.apart q a
  | _ => false

def disjointRegions (ctx : Context) (lhs p : Pat) : Bool :=
  ((lhs.closed || p.closed) && ctx.apart lhs p) || ctx.impossibleArg p

/-- Every value has an applicable rule. This excludes finality even
    when the blocking reading allows the rule to have an empty image. -/
def alwaysBlocked (ctx : Context) (rules : List Ranked) (p : Pat) : Bool :=
  rules.any fun i =>
    let r := i.row
    (selected ctx.readings Point.blocking == some "applied-blocks" || ctx.inhabited r.blocker) &&
      (r.lhs == p || ctx.openInstance r.lhs p ||
        (let lhs := ctx.normalize r.lhs
         let view := ctx.matchView lhs (ctx.normalize p)
         lhs == view || ctx.openInstance lhs view) ||
        ctx.onlyValue? r.sort == some r.lhs ||
        ctx.writtenOverlap r.sort r.lhs p || castDomain ctx.sig r.sort r.lhs p)

/-- Every value reached is either in the source or in a rule image.
    A rule disjoint from both cannot contribute a step. -/
def trapped (ctx : Context) (s : KSort) (rules : List Ranked) (p : Pat) : Bool :=
  ctx.alwaysBlocked rules p &&
    (ctx.noEdges s ||
      (rules.all (fun i => Schemas.determines i.rule || Schemas.sole ctx.sig s || Schemas.bound i.rule) &&
       rules.all fun i => ctx.alwaysBlocked rules i.row.rhs || ctx.impossibleArg i.row.rhs ||
         (ctx.disjointRegions i.row.lhs p && rules.all fun j => ctx.disjointRegions i.row.lhs j.row.rhs)))

/-- Images and terminal restrictions distribute over union. A written,
    completely recognized nullary cover lets us split top even if distinct
    generators overlap. Without that evidence retain the symbolic source. -/
def expandOrdinary (ctx : Context) (s : KSort) (rules : List Ranked) (p : Pat) :
    Except End Expansion :=
  if isTop p && !rules.isEmpty then
    match ctx.enumerate? s with
    | none => ctx.expand s rules p
    | some sources =>
      match sources.mapM (ctx.expand s rules) with
      | .error err => .error err
      | .ok results => .ok (combine results)
  else ctx.expand s rules p

def forbidsLoops (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f =>
    f.params.isEmpty && (f.body == .un .neg s (.un .next s (.un .next s (.top s))) ||
      f.body == .un .neg s (.un .next s (.un .next s (.bin .conj s (.top s) (.top s))))) &&
      factAxiom ctx.sig f

/-- Check convergence without assigning a number to an unranked rule.
    Each possible winner must lead to the same final. -/
def converges (ctx : Context) (rules : List Ranked) (loopsForbidden : Bool) (goal : Pat) :
    Nat → Pat → Bool
  | 0, _ => false
  | n + 1, p =>
    p.closed && ctx.inhabited p &&
      (if p == goal then ctx.atMostOne p && rules.all fun i => ctx.apart i.row.lhs p
       else ctx.alwaysBlocked rules p && rules.all fun i =>
         ctx.apart i.row.lhs p ||
           (if i.row.rhs == p then loopsForbidden && ctx.atMostOne p
            else ctx.converges rules loopsForbidden goal n i.row.rhs))

def commonFinal (ctx : Context) (s : KSort) (rules : List Ranked) (p : Pat) : Option Pat :=
  if rules.all (fun i => Schemas.determines i.rule || Schemas.sole ctx.sig s || Schemas.bound i.rule) then
    let noLoop := ctx.forbidsLoops s
    (rules.map (fun i => i.row.rhs)).find? fun goal =>
      ctx.converges rules noLoop goal 3 p
  else none

/-- With a common domain and rank, an inhabited sibling settles blocking
    for the group. Keep partial images as patterns, including empty ones. -/
def peerCover (ctx : Context) (rules : List Ranked) (p : Pat) : Bool :=
  (selected ctx.readings Point.blocking).isNone && ctx.inhabited p &&
    rules.any (fun j => ctx.inhabited j.row.rhs) && rules.all fun i =>
      some i.rank == rules.head?.map (·.rank) && i.row.lhs == p && i.row.blocker == i.row.rhs &&
      i.row.rhs.closed && ctx.atMostOne i.row.rhs && Schemas.determines i.rule

/-- Bound the optional invariant check on large symbolic residuals.
    If no invariant is recognized, retain the ordinary sweep or require
    a common outcome for all unresolved priority choices. -/
def expandCovered (ctx : Context) (s : KSort) (rules : List Ranked) (p : Pat) :
    Except End Expansion :=
  if p.fits 256 && rules.length * rules.length ≤ 256 && ctx.trapped s rules p then .ok ⟨[], []⟩
  else if Schedule.comparable ctx.readings rules then
    if ctx.peerCover rules p then .ok ⟨[], rules.map (·.row.rhs)⟩
    else ctx.expandOrdinary s rules p
  else match ctx.commonFinal s rules p with
    | some q => .ok ⟨[q], []⟩
    | none => .error (.unsupported "unsupported:prio-pair")

end Context
end KoreLean.Exec
