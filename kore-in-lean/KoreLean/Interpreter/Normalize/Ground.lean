import KoreLean.Interpreter.Normalize.Logic

namespace KoreLean.Exec.Context

mutual
  /-- A successful match is uniform on all elements of the source. Injectivity
      justifies decomposition, and a replacement for an element must be singleton. -/
  def bindTree (ctx : Context) (env : Bindings) : Pat → Pat → Option Bindings
    | .var x, value => do
      guard (!x.isSet && ctx.singleton value)
      match env.lookup x with
      | some old => if old == value then return env else none
      | none => return (x,value) :: env
    | .app h xs, .app g ys => do
      guard (h == g)
      if xs == ys then return env
      guard (ctx.injective h)
      ctx.bindArgs env xs ys
    | .bin .conj _ p q, value => do
      let mid ← ctx.bindTree env p value
      ctx.bindTree mid q value
    | .top _, _ => some env
    | p, q => if p == q then some env else none

  def bindArgs (ctx : Context) (env : Bindings) : List Pat → List Pat → Option Bindings
    | [], [] => some env
    | p :: ps, q :: qs => do
      let env' ← ctx.bindTree env p q
      ctx.bindArgs env' ps qs
    | _, _ => none
end

open Builtin.Collections.Meet (Goal Solution)

def sortRef (ctx : Context) (s : KSort) (name : String) : Option Head :=
  (Builtin.Collections.attributes? ctx.sig s).bind fun attrs =>
    Builtin.Collections.reference? attrs name

/-- Ask the host for the meet of a collection pattern with a closed
    collection. The first call shows that the unit operand leaves the closed
    side alone. Both replies must have exactly the expected form. -/
def meet? (ctx : Context) (s : KSort) (p q : Pat) : Option (List Solution) := do
  let unit ← ctx.sortRef s "unit"
  let concat ← ctx.sortRef s "concat"
  let probe ← Builtin.call? ctx.sig concat [.app unit [], q]
  let query ← Builtin.call? ctx.sig concat [.app unit [], .bin .conj s p q]
  match ctx.host ctx.sig ctx.readings probe, ctx.host ctx.sig ctx.readings query with
  | .singleton same, .value answer =>
    if same = q then Builtin.Collections.Meet.decode s q answer else none
  | _, _ => none

def goalOK (ctx : Context) (g : Goal) : Bool :=
  ctx.sig.result? g.2.1 == some g.1 && g.2.1.every (P1.nodeOK ctx.sig []) &&
    ctx.sig.result? g.2.2 == some g.1 && g.2.2.every (P1.nodeOK ctx.sig []) && g.2.2.closed

def argGoals : List KSort → List Pat → List Pat → Option (List Goal)
  | [], [], [] => some []
  | t :: ts, p :: ps, q :: qs => (argGoals ts ps qs).map fun rest => (t, p, q) :: rest
  | _, _, _ => none

def gather {α : Type} (f : α → Option (List Bindings)) : List α → Option (List Bindings)
  | [] => some []
  | x :: xs => do
    let here ← f x
    let rest ← gather f xs
    return here ++ rest

/-- One goal, with the remaining ones left to the continuation. -/
def solveStep (ctx : Context) (recur : Bindings → List Goal → Option (List Bindings))
    (env : Bindings) (s : KSort) (p q : Pat) (rest : List Goal) : Option (List Bindings) :=
  match ctx.bindTree env p q with
  | some out => recur out rest
  | none =>
    match p, q with
    | .var x, _ =>
      match env.lookup x with
      | some old => recur env ((s, old, q) :: rest)
      | none => none
    | .bin .conj _ a b, _ => recur env ((s, a, q) :: (s, b, q) :: rest)
    | .app h ps, .app g qs =>
      if h == g && ctx.injective h then
        match ctx.sig.profile? h with
        | some (ts, _) =>
          match argGoals ts ps qs with
          | some goals => recur env (goals ++ rest)
          | none => none
        | none => none
      else
        match ctx.meet? s p q with
        | some sols =>
          if sols.all (fun σ => σ.all ctx.goalOK) then
            gather (fun σ => recur env (σ ++ rest)) sols
          else none
        | none => if ctx.apart p q then some [] else none
    | _, _ => if ctx.apart p q then some [] else none

/-- Every binding under which each goal can hold appears in the answer.
    No answer leaves the question open, and an empty one excludes a match. -/
def solve (ctx : Context) : Nat → Bindings → List Goal → Option (List Bindings)
  | _, env, [] => some [env]
  | 0, _, _ :: _ => none
  | fuel + 1, env, g :: rest => ctx.solveStep (ctx.solve fuel) env g.1 g.2.1 g.2.2 rest


def preview (ctx : Context) (pattern value : Pat) : Pat :=
  match pattern, value with
  | .app h [.app k [_,_],_], .app g [x,y] =>
    if h == k && h == g && (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "LIST.concat" then
      match y with
      | .app j [z,rest] => if j == h then .app h [.app h [x,z],rest] else value
      | _ => match (ctx.sig.result? value).bind (Builtin.Collections.roles? ctx.sig .list) with
        | some r => .app h [value, .app r.unit []]
        | none => value
    else value
  | .app h [_,_], .app g [_] =>
    if (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "LIST.concat" &&
       (ctx.info.plain[g.name]?).bind (Builtin.hookName? ·.attrs) == some "LIST.element" then
      match (ctx.sig.result? value).bind (Builtin.Collections.roles? ctx.sig .list) with
      | some r => .app h [value, .app r.unit []]
      | none => value
    else value
  | .app ⟨"inj",[b,c]⟩ [_], .app ⟨"inj",[a,_]⟩ [v] =>
    if a != b && ctx.info.direct.contains (a,b) then
      .app (injection b c).head [.app (injection a b).head [v]]
    else value
  | _,_ => value

mutual
  def guess (ctx : Context) (env : Bindings) : Pat → Pat → Option Bindings
    | .var x, v =>
      match env.lookup x with
      | some old => if old == v then some env else none
      | none => some ((x,v) :: env)
    | p@(.app h xs), v => do
      let .app g ys := ctx.preview p v | none
      guard (h == g)
      ctx.guessArgs env xs ys
    | .bin .conj _ a b, v => do ctx.guess (← ctx.guess env a v) b v
    | p, q => if p == q then some env else none
  termination_by structural p => p
  def guessArgs (ctx : Context) (env : Bindings) : List Pat → List Pat → Option Bindings
    | [], [] => some env
    | p :: ps, v :: vs => do ctx.guessArgs (← ctx.guess env p v) ps vs
    | _, _ => none
  termination_by structural ps => ps
end

def guessPremise (ctx : Context) (env : Bindings) : Pat → Option Bindings
  | .bin .conj _ p q => do ctx.guessPremise (← ctx.guessPremise env p) q
  | .cmp .mem _ _ (.var x) p => do ctx.guess env p (← env.lookup x)
  | _ => some env

/-- A parent passes the checked argument values down to its premise and
    right side. A hit reuses exactly the same closed singleton. -/
def readyValue (ctx : Context) (p : Pat) : Bool :=
  p.closed && ctx.singleton p && p.every (P1.nodeOK ctx.sig [])

def storedChild (ctx : Context) (v : Pat) : Pat → Bool
  | .app h ps => ps.contains v && (Builtin.call? ctx.sig h ps).isNone
  | _ => false

def appChild (v : Pat) : Pat → Bool
  | .app _ ps => ps.contains v
  | _ => false

def checkedValueWith (ctx : Context) (reuseHooks : Bool) (known : List Pat) (p : Pat) : Bool :=
  known.contains p || known.any (ctx.storedChild p) ||
    if reuseHooks && known.any (appChild p) then ctx.singleton p
    else match p with
    | .app h ps =>
      if ctx.functional h && P1.nodeOK ctx.sig [] p then
        if (Builtin.call? ctx.sig h ps).isNone then
          ps.all (ctx.checkedValueWith reuseHooks known)
        else
          (reuseHooks && ps.any known.contains && ps.all (ctx.checkedValueWith reuseHooks known)) ||
            ctx.readyValue p
      else ctx.readyValue p
    | _ => ctx.readyValue p

def checkedValue (ctx : Context) (known : List Pat) (p : Pat) : Bool :=
  ctx.checkedValueWith false known p

def checkedGroundValue (ctx : Context) (known : List Pat) (p : Pat) : Bool :=
  ctx.checkedValueWith true known p

def groundAll (check : Pat → Pat) : Pat → Bool
  | .bin .conj _ p q => isTop (check p) && groundAll check q
  | p => isTop (check p)

def groundPremise (check : Pat → Pat) (cache : List SizeTree) (cap : Nat) (env : Bindings) : Option Pat → Bool
  | none => true
  | some p =>
    let q := p.subst KSort.var (fun x => env.lookup x)
    fitsTemplate cache cap env p && (p.freeVars.all fun x => (env.lookup x).isSome) && groundAll check q

structure GroundFrame where
  values : List Pat := []
  sizes : List SizeTree := []

def expose (ctx : Context) (prior : GroundFrame) : Pat → GroundFrame
  | p@(.app h ps) =>
    let sizes := match SizeTree.lookup prior.sizes p with
      | some t => t.children ++ prior.sizes
      | none => prior.sizes
    let values :=
      if prior.values.contains p && (Builtin.call? ctx.sig h ps).isNone then ps ++ prior.values
      else prior.values
    ⟨values, sizes⟩
  | _ => prior

/-- Follow only the destructuring paths in the matched pattern. A variable
    can stand for an arbitrarily large tail and ends the walk. -/
def unpack (ctx : Context) (prior : GroundFrame) : List Pat → List Pat → GroundFrame
  | .app _ pats :: rest, p@(.app _ ps) :: args =>
    let deeper := ctx.unpack (ctx.expose prior p) pats ps
    ctx.unpack deeper rest args
  | _ :: rest, _ :: args => ctx.unpack prior rest args
  | _, _ => prior
termination_by pats => sizeOf pats

def GroundFrame.bind (prior : GroundFrame) (values : List Pat) (cap : Nat) : GroundFrame :=
  let cache := SizeTree.Lookup.ofList prior.sizes
  ⟨values, values.filterMap fun p => match p with
    | .app .. => (SizeTree.measureWith cache p cap).map Subtype.val
    | _ => none⟩

def groundCall (ctx : Context) (known : GroundFrame) (check : GroundFrame → Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) (eqn : Equation) : Option (GroundFrame × Pat) := do
  guard (h == eqn.head)
  let initial ← ctx.guessArgs [] eqn.args args
  guard (ctx.directed h eqn)
  let env ← eqn.premise.elim (some initial) (ctx.guessPremise initial)
  let inst := fun p : Pat => p.subst KSort.var (fun x => env.lookup x)
  guard (inst (.app eqn.head eqn.args) == .app h args)
  let opened := ctx.unpack known eqn.args args
  guard (env.all fun b => !b.1.isSet && ctx.sig.result? b.2 == some b.1.ty &&
    ctx.checkedGroundValue opened.values b.2)
  let done := opened.bind (env.map Prod.snd) cap
  -- An owise premise can repeat a large argument in every alternative.
  -- Bound this expansion separately from the right side.
  guard (groundPremise (check done) done.sizes (cap * 8) env eqn.premise)
  let rhs := inst eqn.rhs
  guard (fitsTemplate done.sizes cap env eqn.rhs &&
    eqn.rhs.freeVars.all fun x => (env.lookup x).isSome)
  return (done,rhs)

/-- Prefer the certified hook result. A host can return a symbolic
    condition which itself has a simpler logical form. -/
def groundHost (ctx : Context) (p : Pat) : Pat :=
  let q := ctx.fuse (ctx.simplifyRoot p)
  if q matches .bin .. then ctx.simplify q else q

def groundRoot (ctx : Context) (known : GroundFrame) (recur : GroundFrame → Pat → Pat) (cap : Nat) : Pat → Pat
  | raw@(.app h args) =>
    let out := ctx.groundHost raw
    if out != raw then out else
      match ctx.info.equations[h.name]? with
      | some eqns =>
        match Equation.uniqueMatch (ctx.respell ∘ Prod.snd) Equation.rank eqns
            (ctx.groundCall known recur cap h args) with
        | .Unique (done,rhs) => recur done (ctx.respell rhs)
        | _ => raw
      | none => raw
  | raw@(.cmp .mem a s p q) =>
    if p == q && (known.values.contains p || ctx.inhabited p) then .top s
    else if (ctx.sortRef a "unit").isSome && (q matches .app ..) && ctx.hostEmpty q p then .bot s
    else ctx.simplifyRoot raw
  | p => ctx.simplifyRoot p

def descend (f : Pat → Pat) : Pat → Pat
  | .app h ps => .app h (ps.map f)
  | .bind b s x a => .bind b s x (f a)
  | .un o s a => .un o s (f a)
  | .bin o s a b =>
    let x := f a
    let skip := (o == .conj && isBot x) || (o == .disj && isTop x)
    .bin o s x (if skip then b else f b)
  | .test o t s a => .test o t s (f a)
  | .cmp o t s a b => .cmp o t s (f a) (f b)
  | a => a

def castView (ctx : Context) (p q : Pat) : Pat :=
  let targets := castTargets p
  if targets.isEmpty then q else q.bottomUp (ctx.through targets)

def memberships (ctx : Context) : Pat → List Builtin.Collections.Meet.Goal
  | .bin .conj _ a b => ctx.memberships a ++ ctx.memberships b
  | .cmp .mem s _ q p => [(s,p,ctx.castView p q)]
  | _ => []

/-- A counterexample must in particular satisfy those argument
    memberships which bind names appearing in the guard. -/
def relevant (ctx : Context) (cond rest : Pat) :=
  let wanted := cond.freeVars
  (ctx.memberships rest).filter fun g => g.2.1.freeVars.any wanted.contains

def excluded (ctx : Context) (check : List Pat → Pat → Pat) (cap : Nat) (cond rest : Pat) : Bool :=
  if cond.closed then false else
  let goals := ctx.relevant cond rest
  !goals.isEmpty && goals.all ctx.goalOK &&
    (ctx.solve 512 [] goals).any fun outs => outs.all fun env =>
      let c := cond.subst KSort.var (fun x => env.lookup x)
      c.fits cap && c.closed && isBot (check (cond.freeVars.filterMap (fun x => env.lookup x)) c)

def denyCase (ctx : Context) (check : List Pat → Pat → Pat) (cap : Nat) : Pat → Option KSort
  | .bin .conj s a b => if ctx.excluded check cap a b then some s else none
  | _ => none

/-- The outcome of trying a conditional at its condition. A residual
    conditional keeps the condition as evaluated and both branches as written. -/
inductive BranchAttempt where
  | ordinary
  | selected (q : Pat)
  | residual (q : Pat)
  deriving Inhabited, Repr, BEq

/-- Try the condition before expanding either branch. The host must
    still establish the discarded branch's inhabitation. -/
def chooseBranch (ctx : Context) (f : Pat → Pat) : Pat → BranchAttempt
  | .app h [a,b,c] =>
    if (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "KEQUAL.ite" then
      let tested := Pat.app h [f a,b,c]
      let q := ctx.simplifyRoot tested
      if q == tested then .residual tested else .selected q
    else .ordinary
  | _ => .ordinary

def spineHead (ctx : Context) : Pat → Option Head
  | .app h [_,_] =>
    match (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) with
    | some "LIST.concat" | some "MAP.concat" | some "SET.concat" => some h
    | _ => none
  | _ => none

abbrev GroundFn := Option Head → GroundFrame → Pat → Pat

/-- A residual conditional goes to its root step with the condition
    already evaluated. Neither branch is evaluated before one is selected. -/
def groundBranch (ctx : Context) (cap : Nat) (recur : GroundFn) (deferRoot : Bool)
    (parent : Option Head) (done : GroundFrame) (p : Pat) : BranchAttempt → Pat
  | .selected q => recur none done q
  | .residual q => if deferRoot then q else ctx.groundRoot done (recur none) cap q
  | .ordinary =>
    let spine := ctx.spineHead p
    let q := descend (recur spine done) p
    if deferRoot || (spine.isSome && spine == parent) then q
    else ctx.groundRoot done (recur none) cap q

def groundStep (ctx : Context) (cap : Nat) (recur : GroundFn) (deferRoot : Bool)
    (parent : Option Head) (done : GroundFrame) (p : Pat) : Pat :=
  if done.values.contains p then p
  else match ctx.denyCase (fun vs => recur none {done with values := vs ++ done.values}) cap p with
  | some s => .bot s
  | none =>
    ctx.groundBranch cap recur deferRoot parent done p (ctx.chooseBranch (recur none done) p)

def groundEval (ctx : Context) (cap : Nat) : Nat → GroundFn
  | 0 => fun _ _ p => p
  | n + 1 => ctx.groundStep cap (ctx.groundEval cap n) false

/-- Resume bounded CBV reductions on the residual term. A single nullary
    entry can expand into an arbitrarily long computation. Keep stack depth
    bounded per pass and stop immediately at a fixed point. -/
def groundRounds (ctx : Context) (cap depth : Nat) : Nat → Pat → Pat
  | 0, p => p
  | n+1, p =>
    let q := ctx.groundEval cap depth none {} p
    if q == p then p else ctx.groundRounds cap depth n q

abbrev GroundRecur := GroundFrame → Pat → GroundM Pat

def groundAllM (check : Pat → GroundM Pat) : Pat → GroundM Bool
  | .bin .conj _ p q => do
    if isTop (← probe (check p)) then groundAllM check q else return false
  | p => do return isTop (← probe (check p))

def groundPremiseCachedM (check : Pat → GroundM Pat) (cache : SizeTree.Lookup) (cap : Nat) (env : Bindings) :
    Option Pat → GroundM Bool
  | none => pure true
  | some p => do
    chargeTerm cap p
    unless fitsTemplateCached cache cap env p do throw .output
    if p.freeVars.all fun x => (env.lookup x).isSome then
      groundAllM check (p.subst KSort.var (fun x => env.lookup x))
    else return false

def groundPremiseM (check : Pat → GroundM Pat) (cache : List SizeTree) (cap : Nat) (env : Bindings)
    (p : Option Pat) : GroundM Bool :=
  groundPremiseCachedM check (SizeTree.Lookup.ofList cache) cap env p

theorem groundPremiseCachedM_eq (check : Pat → GroundM Pat) (cache : List SizeTree)
    (cap : Nat) (env : Bindings) (p : Option Pat) :
    groundPremiseCachedM check (SizeTree.Lookup.ofList cache) cap env p =
      groundPremiseM check cache cap env p := rfl

def groundCallM (ctx : Context) (known : GroundFrame) (check : GroundRecur) (cap : Nat)
    (h : Head) (args : List Pat) (eqn : Equation) : GroundM (Option (GroundFrame × Pat)) := do
  if !(h == eqn.head) then return none
  let some initial := ctx.guessArgs [] eqn.args args | return none
  if !ctx.directed h eqn then return none
  let some env := eqn.premise.elim (some initial) (ctx.guessPremise initial) | return none
  let inst := fun p : Pat => p.subst KSort.var (fun x => env.lookup x)
  let lhs := Pat.app eqn.head eqn.args
  chargeTerm cap lhs
  let opened := ctx.unpack known eqn.args args
  let done := opened.bind (env.map Prod.snd) cap
  let sizes := SizeTree.Lookup.ofList done.sizes
  unless fitsTemplateCached sizes cap env lhs do throw .output
  if !(inst lhs == .app h args) then return none
  if !(env.all fun b => !b.1.isSet && ctx.sig.result? b.2 == some b.1.ty &&
      ctx.checkedGroundValue opened.values b.2) then return none
  if !(← groundPremiseCachedM (check done) sizes (cap * 8) env eqn.premise) then return none
  chargeTerm cap eqn.rhs
  unless fitsTemplateCached sizes cap env eqn.rhs do throw .output
  if eqn.rhs.freeVars.all fun x => (env.lookup x).isSome then
    return some (done, inst eqn.rhs)
  else return none

def groundRootM (ctx : Context) (known : GroundFrame) (recur : GroundRecur) (cap : Nat) :
    Pat → GroundM Pat
  | raw@(.app h args) => do
    let out := ctx.groundHost raw
    if out != raw then emitGround out else
    match ctx.info.equations[h.name]? with
    | none => return raw
    | some eqns =>
      match ← uniqueMatchM (ctx.respell ∘ Prod.snd) Equation.rank eqns
          (ctx.groundCallM known recur cap h args) with
      | .Unique (done, rhs) => recur done (ctx.respell rhs)
      | .NoMatch => return raw
      | .Conflict => throw .conflict
  | p => emitGround (ctx.groundRoot known (fun _ => id) cap p)

def descendM (f : Pat → GroundM Pat) :
    Pat → GroundM Pat
  | .app h ps => do
    let qs ← ps.mapM f
    spendOutput 1
    return .app h qs
  | .bind b s x a => do
    let q ← f a
    spendOutput 1
    return .bind b s x q
  | .un o s a => do
    let q ← f a
    spendOutput 1
    return .un o s q
  | .bin o s a b => do
    let x ← f a
    let skip := (o == .conj && isBot x) ||
                (o == .disj && isTop x)
    let y ← if skip then pure b else f b
    spendOutput 1
    return .bin o s x y
  | .test o t s a => do
    let q ← f a
    spendOutput 1
    return .test o t s q
  | .cmp o t s a b => do
    let x ← f a
    let y ← f b
    spendOutput 1
    return .cmp o t s x y
  | p => do
    spendOutput 1
    return p

def allExcludedM (check : List Pat → Pat → GroundM Pat) (cap : Nat) (cond : Pat) :
    List Bindings → GroundM Bool
  | [] => pure true
  | env :: rest => do
    spendWork 1
    let c ← instantiateChecked cap env cond
    if c.fits cap && c.closed then
      let q ← probe (check (cond.freeVars.filterMap (fun x => env.lookup x)) c)
      if isBot q then allExcludedM check cap cond rest else return false
    else return false

def excludedM (ctx : Context) (check : List Pat → Pat → GroundM Pat) (cap : Nat) (cond rest : Pat) :
    GroundM Bool :=
  if cond.closed then pure false else
  let goals := ctx.relevant cond rest
  if !goals.isEmpty && goals.all ctx.goalOK then
    match ctx.solve 512 [] goals with
    | some outs => allExcludedM check cap cond outs
    | none => pure false
  else pure false

def denyCaseM (ctx : Context) (check : List Pat → Pat → GroundM Pat) (cap : Nat) : Pat → GroundM (Option KSort)
  | .bin .conj s a b => do
    return if ← ctx.excludedM check cap a b then some s else none
  | _ => pure none

def chooseBranchM (ctx : Context) (f : Pat → GroundM Pat) : Pat → GroundM BranchAttempt
  | .app h [a,b,c] => do
    if (ctx.info.plain[h.name]?).bind (Builtin.hookName? ·.attrs) == some "KEQUAL.ite" then
      let tested := Pat.app h [← probe (f a),b,c]
      spendOutput 1
      let q := ctx.simplifyRoot tested
      if q == tested then return .residual tested
      spendOutput 1
      return .selected q
    else return .ordinary
  | _ => pure .ordinary

def groundBranchM (ctx : Context) (cap : Nat)
    (eval : Option Head → GroundFrame → Pat → GroundM Pat)
    (parent : Option Head) (done : GroundFrame) (p : Pat) : BranchAttempt → GroundM Pat
  | .selected q => eval none done q
  | .residual q => deferProbe q (ctx.groundRootM done (eval none) cap q)
  | .ordinary => do
    let spine := ctx.spineHead p
    let q ← descendM (eval spine done) p
    if spine.isSome && spine == parent then
      return q
    deferProbe q (ctx.groundRootM done (eval none) cap q)

def groundEvalM (ctx : Context) (cap : Nat) :
    Nat → Option Head → GroundFrame → Pat → GroundM Pat
  | 0, _, _, p => do
    spendWork 1
    modify fun a => { a with truncated := true }
    return p

  | n + 1, parent, done, p => do
    spendWork 1
    if done.values.contains p then return p
    deferProbe p do
      let denied ← ctx.denyCaseM
        (fun vs => ctx.groundEvalM cap n none {done with values := vs ++ done.values})
        cap p

      match denied with
      | some s =>
        spendOutput 1
        return .bot s
      | none =>
        let branch ← ctx.chooseBranchM
          (ctx.groundEvalM cap n none done) p
        ctx.groundBranchM cap (ctx.groundEvalM cap n) parent done p branch

def groundRoundsM (ctx : Context) (cap depth : Nat) :
    Nat → Pat → GroundM Pat
  | 0, _ => throw .rounds
  | n + 1, p => do
    modify fun a => { a with truncated := false }
    let q ← ctx.groundEvalM cap depth none {} p
    unless q.fits cap do
      throw .output
    if q == p then
      if (← get).truncated then
        throw .depth
      return p
    ctx.groundRoundsM cap depth n q

def groundChecked (ctx : Context) (p : Pat) : Option Pat :=
  let l := groundLimits p
  let initial : GroundAllowance :=
    { work := l.work, output := l.output }
  match (ctx.groundRoundsM l.cap l.depth l.rounds p).run initial with
  | .ok (q, _) => some q
  | .error _ => none

/-- How a ground normalization ended. Equations of one rank that give
    different results are kept apart from an allowance that ended. -/
inductive GroundOutcome where
  | stable (p : Pat)
  | conflict
  | exhausted (cut : GroundCut)
  deriving Inhabited, Repr

def groundOutcome (ctx : Context) (p : Pat) : GroundOutcome :=
  let l := groundLimits p
  let initial : GroundAllowance :=
    { work := l.work, output := l.output }
  match (ctx.groundRoundsM l.cap l.depth l.rounds p).run initial with
  | .ok (q, _) => .stable q
  | .error .conflict => .conflict
  | .error cut => .exhausted cut

end KoreLean.Exec.Context
