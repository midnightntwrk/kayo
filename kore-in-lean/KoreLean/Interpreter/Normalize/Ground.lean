import KoreLean.Interpreter.Normalize.Logic
import KoreLean.Interpreter.Normalize.Certified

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

private def relevantGoals (ctx : Context) (wanted : List Var) :
    Pat → List Builtin.Collections.Meet.Goal
  | .bin .conj _ a b => ctx.relevantGoals wanted a ++ ctx.relevantGoals wanted b
  | .cmp .mem s _ q p =>
    if p.freeVars.any wanted.contains then [(s,p,ctx.castView p q)] else []
  | _ => []

private theorem relevantGoals_eq (ctx : Context) (wanted : List Var) (p : Pat) :
    ctx.relevantGoals wanted p =
      (ctx.memberships p).filter fun g => g.2.1.freeVars.any wanted.contains := by
  rw [relevantGoals.eq_def, memberships.eq_def]
  split
  · rw [List.filter_append, relevantGoals_eq, relevantGoals_eq]
  · simp [List.filter_cons]
  · rfl
termination_by sizeOf p

private def relevantFast (ctx : Context) (cond rest : Pat) :=
  ctx.relevantGoals cond.freeVars rest

@[csimp] private theorem relevant_eq_fast : @relevant = @relevantFast := by
  funext ctx cond rest
  exact (relevantGoals_eq ctx cond.freeVars rest).symm

private def hasMembership : Pat → Bool
  | .bin .conj _ a b => hasMembership a || hasMembership b
  | .cmp .mem .. => true
  | _ => false

private theorem noGoals (ctx : Context) (p : Pat) (h : hasMembership p = false) :
    ctx.memberships p = [] := by
  rw [hasMembership.eq_def] at h
  rw [memberships.eq_def]
  split at h
  · obtain ⟨l,r⟩ := Bool.or_eq_false_iff.mp h
    rw [noGoals ctx _ l, noGoals ctx _ r]; rfl
  · contradiction
  · rfl
termination_by sizeOf p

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

def GuardPlan.stream (check : Pat → GroundM Pat) (θ : Var → Option Pat) : Pat → GroundM Bool
  | .bin .conj _ p q => do
    if isTop (← probe (check (instantiate θ p))) then stream check θ q else return false
  | p => groundAllM check (instantiate θ p)

theorem GuardPlan.stream_eq (check : Pat → GroundM Pat) (θ : Var → Option Pat) (p : Pat) :
    stream check θ p = groundAllM check (p.subst KSort.var θ) := by
  rw [stream.eq_def]
  split
  · next _ _ r =>
      rw [Pat.subst, groundAllM]
      simp only [instantiate_eq, stream_eq check θ r]
  · rw [instantiate_eq]
termination_by sizeOf p

def groundPremisePlan (check : Pat → GroundM Pat) (cache : SizeTree.Lookup) (cap : Nat)
    (env : Bindings) (premise : Option Pat) (plan : Option GuardPlan.Plan) : GroundM Bool :=
  match premise, plan with
  | some p, some g => do
    chargeNodes cap g.nodes
    unless GuardPlan.fits cache cap env p g do throw .output
    if g.vars.all fun x => (env.lookup x).isSome then
      GuardPlan.stream check (fun x => env.lookup x) p
    else return false
  | _, _ => groundPremiseCachedM check cache cap env premise

theorem groundPremisePlan_eq (check : Pat → GroundM Pat) (cache : SizeTree.Lookup) (cap : Nat)
    (env : Bindings) (premise : Option Pat) :
    groundPremisePlan check cache cap env premise (premise.map GuardPlan.compile) =
      groundPremiseCachedM check cache cap env premise := by
  cases premise with
  | none => rfl
  | some p =>
    simp only [groundPremisePlan, Option.map_some, GuardPlan.fits_eq, GuardPlan.stream_eq,
      groundPremiseCachedM]
    rw [show (GuardPlan.compile p).nodes = p.nodeCount from rfl, chargeNodes_eq]
    rfl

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

/-- Only values can short-circuit evaluation. The original size forest
    exists solely for exact erasure to the metered specification. -/
structure CertifiedFrame (ctx : Context) where
  values : List Pat
  cache : List (ValueTree ctx)
  original : Erased (List SizeTree)

namespace CertifiedFrame

variable {ctx : Context}

noncomputable def erase (ds : CertifiedFrame ctx) : GroundFrame :=
  ⟨ds.values, ds.original.out⟩

def start (ctx : Context) (ds : GroundFrame) : CertifiedFrame ctx :=
  ⟨ds.values, [], Erased.mk ds.sizes⟩

theorem start_eq (ctx : Context) (ds : GroundFrame) : (start ctx ds).erase = ds := by
  simp [start, erase, Erased.out_mk]

private theorem unpack_values (ctx : Context) (a b : GroundFrame) (ps vs : List Pat)
    (same : a.values = b.values) : (ctx.unpack a ps vs).values = (ctx.unpack b ps vs).values := by
  rw [unpack.eq_def, unpack.eq_def (prior := b)]
  split
  · apply unpack_values
    apply unpack_values
    simp [expose, same]
  · exact unpack_values _ _ _ _ _ same
  · exact same
termination_by sizeOf ps

def opened (ctx : Context) (ds : CertifiedFrame ctx) (ps vs : List Pat) : List Pat :=
  (ctx.unpack ⟨ds.values, []⟩ ps vs).values

theorem opened_eq (ctx : Context) (ds : CertifiedFrame ctx) (ps vs : List Pat) :
    opened ctx ds ps vs = (ctx.unpack ds.erase ps vs).values :=
  unpack_values ctx _ _ _ _ rfl

private def collectArgs (ctx : Context) (cache : List (ValueTree ctx)) (acc : Certificates ctx) :
    List Pat → List Pat → Certificates ctx
  | p@(.app ..) :: ps, v :: vs =>
    let next := match ValueTree.lookup cache v with
      | some t => ctx.guessCertified acc p t
      | none => acc
    collectArgs ctx cache next ps vs
  | _ :: ps, _ :: vs => collectArgs ctx cache acc ps vs
  | _, _ => acc

def bind (ctx : Context) (ds : CertifiedFrame ctx) (ps vs : List Pat)
    (env : Bindings) (hits : Certificates ctx) (cap : Nat) : CertifiedFrame ctx :=
  let hits := collectArgs ctx ds.cache hits ps vs
  let prior := hits.map CertifiedBinding.tree ++ ds.cache
  let cache := env.filterMap fun (x,p) =>
    match hits.find? (fun b => b.variableName == x && b.tree.term == p) with
    | some b => some b.tree
    | none => match p with
      | .app .. => ValueTree.certify ctx prior cap p
      | _ => none
  ⟨env.map Prod.snd, cache.map ValueTree.memoize,
    Erased.mk ((ctx.unpack ds.erase ps vs).bind (env.map Prod.snd) cap).sizes⟩

theorem bind_eq (ctx : Context) (ds : CertifiedFrame ctx) (ps vs : List Pat)
    (env : Bindings) (hits : Certificates ctx) (cap : Nat) :
    (bind ctx ds ps vs env hits cap).erase =
    (ctx.unpack ds.erase ps vs).bind (env.map Prod.snd) cap := by
  simp only [bind, erase, Erased.out_mk]
  rfl

noncomputable def result (r : CertifiedFrame ctx × Pat) := (r.1.erase, r.2)

end CertifiedFrame

abbrev CertifiedRecur (ctx : Context) := CertifiedFrame ctx → Pat → GroundM Pat

private theorem premise_sizes (check : Pat → GroundM Pat) (xs ys : List SizeTree)
    (cap : Nat) (env : Bindings) (p : Option Pat) :
    groundPremiseCachedM check (SizeTree.Lookup.ofList xs) cap env p =
    groundPremiseCachedM check (SizeTree.Lookup.ofList ys) cap env p := by
  cases p <;> simp only [groundPremiseCachedM, fitsTemplateCached_eq, fitsTemplate, substCost_eq]

def groundCallPlanned (ctx : Context) (known : CertifiedFrame ctx) (check : CertifiedRecur ctx)
    (cap : Nat) (h : Head) (args : List Pat) (eqn : Equation) (plan : Thunk (Option GuardPlan.Plan)) :
    GroundM (Option (CertifiedFrame ctx × Pat)) := do
  if !(h == eqn.head) then return none
  let some initial := ctx.guessArgs [] eqn.args args | return none
  if !ctx.directed h eqn then return none
  let some (env,hits) := ctx.guessPremiseCertified known.cache cap initial eqn.premise | return none
  let inst := fun p : Pat => p.substTerms (fun x => env.lookup x)
  let lhs := Pat.app eqn.head eqn.args
  chargeTerm cap lhs
  let opened := CertifiedFrame.opened ctx known eqn.args args
  let done := CertifiedFrame.bind ctx known eqn.args args env hits cap
  let sizes := SizeTree.Lookup.ofList (ValueTree.sizes done.cache)
  unless fitsTemplateCached sizes cap env lhs do throw .output
  if !(inst lhs == .app h args) then return none
  if !(env.all fun b => !b.1.isSet && ctx.sig.result? b.2 == some b.1.ty &&
      ValueTree.check ctx done.cache opened b.2) then return none
  if !(← groundPremisePlan (check done) sizes (cap * 8) env eqn.premise plan.get) then return none
  chargeTerm cap eqn.rhs
  unless fitsTemplateCached sizes cap env eqn.rhs do throw .output
  if eqn.rhs.freeVars.all fun x => (env.lookup x).isSome then
    return some (done, inst eqn.rhs)
  else return none

def groundCallCertified (ctx : Context) (known : CertifiedFrame ctx) (check : CertifiedRecur ctx)
    (cap : Nat) (h : Head) (args : List Pat) (eqn : Equation) :
    GroundM (Option (CertifiedFrame ctx × Pat)) :=
  ctx.groundCallPlanned known check cap h args eqn (Equation.prepare eqn).guardPlan

private theorem omitted (ctx : Context) (known : CertifiedFrame ctx) (check : CertifiedRecur ctx)
    (cap : Nat) (h : Head) (args : List Pat) (e : Equation.Prepared)
    (miss : e.tag.all (· == Dispatch.subject args) = false) :
    ctx.groundCallPlanned known check cap h args e.source e.guardPlan = pure none := by
  cases initial : ctx.guessArgs [] e.source.args args with
  | none => simp [groundCallPlanned, initial]
  | some a =>
    cases ok : e.source.premise.elim (some a) (ctx.guessPremise a) with
    | none => simp [groundCallPlanned, initial, guessPremiseCertified, ok]
    | some b => exact False.elim (Bool.false_ne_true (miss.symm.trans
        (dispatch_hit ctx e.source args a b initial ok)))

private theorem map_iteM {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : GroundM α) :
    f <$> (if c then a else b) = if c then f <$> a else f <$> b := by split <;> rfl

theorem groundCallCertified_eq (ctx : Context) (known : CertifiedFrame ctx)
    (check : CertifiedRecur ctx) (spec : GroundRecur) (same : ∀ ds, check ds = spec ds.erase)
    (cap : Nat) (h : Head) (args : List Pat) (eqn : Equation) :
    Option.map CertifiedFrame.result <$> ctx.groundCallCertified known check cap h args eqn =
      ctx.groundCallM known.erase spec cap h args eqn := by
  unfold groundCallCertified groundCallPlanned groundCallM guessPremiseCertified
  simp only [Equation.prepare, Thunk.get, groundPremisePlan_eq]
  cases h == eqn.head
  · rfl
  cases ctx.guessArgs [] eqn.args args with
  | none => rfl
  | some initial =>
    cases ctx.directed h eqn
    · rfl
    cases he : eqn.premise.elim (some initial) (ctx.guessPremise initial) with
    | none => simp only [he]; rfl
    | some env =>
      simp only [he, Option.map_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind,
        Pat.substTerms_eq, ValueTree.check_eq, CertifiedFrame.opened_eq, same, CertifiedFrame.bind_eq,
        fitsTemplateCached_eq, fitsTemplate, substCost_eq]
      simp only [premise_sizes _ _ []]
      simp only [map_iteM, map_bind, map_pure, Option.map_some, Option.map_none,
        CertifiedFrame.result, CertifiedFrame.bind_eq]

private def selectMap {α β : Type} (f : α → β) : Equation.Selection α → Equation.Selection β
  | .Unique x => .Unique (f x)
  | .Conflict => .Conflict
  | .NoMatch => .NoMatch

private def winningMap {α β : Type} (f : α → β) (w : Equation.Winning α) : Equation.Winning β :=
  w.map fun (x,r,c) => (f x,r,c)

private theorem select_map {α β γ : Type} (f : β → γ) (key : γ → Pat)
    (rank : α → Option Int) (xs : List α) (call : α → GroundM (Option β)) :
    selectMap f <$> uniqueMatchM (key ∘ f) rank xs call =
      uniqueMatchM key rank xs (fun x => Option.map f <$> call x) := by
  have aux (ys : List α) (acc : Equation.Winning β) :
      selectMap f <$> uniqueMatchM.go (key ∘ f) rank call ys acc =
        uniqueMatchM.go key rank (fun x => Option.map f <$> call x) ys (winningMap f acc) := by
    induction ys generalizing acc with
    | nil =>
      rw [uniqueMatchM.go, uniqueMatchM.go, map_pure]
      rcases acc with _|⟨_,_,(_|_)⟩ <;> rfl
    | cons x ys ih =>
      rw [uniqueMatchM.go, uniqueMatchM.go, map_bind]
      congr 1
      funext u
      have eq : (winningMap f acc).any (fun a => rank x != a.2.1) =
          acc.any (fun a => rank x != a.2.1) := by cases acc <;> rfl
      rw [eq]
      split
      · exact ih _
      rw [map_bind, bind_map_left]
      congr 1
      funext v
      cases v with
      | none => exact ih _
      | some y =>
        dsimp only [Option.map]
        have eqHit : Equation.bottomHit? (key ∘ f) y = Equation.bottomHit? key (f y) := rfl
        rw [eqHit, map_iteM]
        cases Equation.bottomHit? key (f y)
        · rw [ih]
          cases acc <;> rfl
        · rw [map_pure]; rfl
  exact aux xs none

private theorem unique_prepared {β : Type} (key : β → Pat) (xs : List Equation)
    (f : Equation.Prepared → GroundM (Option β)) :
    uniqueMatchM key (fun e => e.source.rank) (xs.map Equation.prepare) f =
      uniqueMatchM key Equation.rank xs (fun e => f (Equation.prepare e)) := by
  unfold uniqueMatchM
  generalize (none : Equation.Winning β) = w
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, uniqueMatchM.go, ih]
    rfl

def dispatchCertified (ctx : Context) (known : CertifiedFrame ctx) (recur : CertifiedRecur ctx)
    (cap : Nat) (h : Head) (args : List Pat) (es : List Equation) :=
  let key := fun r : CertifiedFrame ctx × Pat => ctx.respell r.2
  let family := (ctx.info.dispatch.get[h.name]?).map Thunk.get
  match family with
  | some f =>
    if f.matches es then
      sparseMatchM key (fun e : Equation.Prepared => e.source.rank)
        (fun e => ctx.groundCallPlanned known recur cap h args e.source e.guardPlan)
        f.buckets.length (f.buckets.select (Dispatch.subject args)) none
    else uniqueMatchM key Equation.rank es (ctx.groundCallCertified known recur cap h args)
  | none => uniqueMatchM key Equation.rank es (ctx.groundCallCertified known recur cap h args)

theorem dispatchCertified_eq (ctx : Context) (known : CertifiedFrame ctx) (recur : CertifiedRecur ctx)
    (cap : Nat) (h : Head) (args : List Pat) (es : List Equation) :
    ctx.dispatchCertified known recur cap h args es =
      uniqueMatchM (ctx.respell ∘ Prod.snd) Equation.rank es
        (ctx.groundCallCertified known recur cap h args) := by
  unfold dispatchCertified
  dsimp only
  split
  · next f _ =>
      split
      · next hit =>
          rw [f.exactBuckets, sparseMatchM_eq _ _ _ _ _ (omitted ctx known recur cap h args),
            (f.matches_eq es).mp hit, unique_prepared]
          rfl
      · rfl
  · rfl

private def hostEmptyCached (ctx : Context) (ds : CertifiedFrame ctx) (p q : Pat) : Bool :=
  match ctx.sig.result? q with
  | some s => ValueTree.closed ds.cache q &&
      (ctx.hostMeet? s p q).any fun answer => isBot (ctx.meetAnswer answer)
  | none => false

private theorem hostEmptyCached_eq (ctx : Context) (ds : CertifiedFrame ctx) (p q : Pat) :
    ctx.hostEmptyCached ds p q = ctx.hostEmpty p q := by
  simp only [hostEmptyCached, ValueTree.closed_eq, hostEmpty]
  cases ctx.sig.result? q <;> rfl

private def memberRoot (ctx : Context) (ds : CertifiedFrame ctx) (a s : KSort) (p q : Pat) : Pat :=
  if p == q && (ds.values.contains p || ValueTree.inhabited ctx ds.cache p) then .top s
  else if (ctx.sortRef a "unit").isSome && (q matches .app ..) && ctx.hostEmptyCached ds q p then .bot s
  else
    let r := ctx.both a p q
    if isBot r then .bot s
    else if ValueTree.inhabited ctx ds.cache r then .top s else .test .ceil a s r

private def memberFast (ctx : Context) (ds : CertifiedFrame ctx) (a s : KSort) (p q : Pat) : Pat :=
  match p, q with
  | .dv .., .dv .. =>
    if p != q && ctx.apart p q then .bot s else ctx.memberRoot ds a s p q
  | _, _ => ctx.memberRoot ds a s p q

private theorem memberFast_eq (ctx : Context) (ds : CertifiedFrame ctx) (a s : KSort) (p q : Pat) :
    ctx.memberFast ds a s p q = ctx.memberRoot ds a s p q := by
  unfold memberFast
  split
  · split
    next h =>
      obtain ⟨ne,apart⟩ := Bool.and_eq_true_iff.mp h
      simp only [bne_iff_ne] at ne
      simp only [memberRoot, beq_eq_false_iff_ne.mpr ne, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Bool.and_false, both, apart, Bool.true_or, isBot]
    · rfl
  · rfl

private def logicalRoot (ctx : Context) (ds : CertifiedFrame ctx) : Pat → Pat
  | .test .ceil a s p =>
    if isBot p then .bot s
    else if ValueTree.inhabited ctx ds.cache p then .top s else .test .ceil a s p
  | .cmp .mem a s p q => ctx.memberFast ds a s p q
  | .cmp .eq a s p q =>
    if p == q then .top s
    else if (ctx.apart p q || ctx.apart q p) &&
        (ValueTree.inhabited ctx ds.cache p || ValueTree.inhabited ctx ds.cache q) then .bot s
    else
      match ctx.equalTokens? p q with
      | some true => .top s
      | some false => .bot s
      | none => .cmp .eq a s p q
  | p => ctx.simplifyRoot p

private theorem logicalRoot_eq (ctx : Context) (ds : CertifiedFrame ctx) (cap : Nat)
    (p : Pat) (h : ∀ g ps, p ≠ Pat.app g ps) :
    ctx.logicalRoot ds p = ctx.groundRoot ds.erase (fun _ => id) cap p := by
  cases p <;> try rfl
  case app => exact False.elim (h _ _ rfl)
  case test op _ _ _ =>
    cases op <;> try rfl
    rw [logicalRoot, ValueTree.inhabited_eq]; rfl
  case cmp op _ _ _ q =>
    cases op
    · simp only [logicalRoot, ValueTree.inhabited_eq]; rfl
    · simp only [logicalRoot, memberFast_eq, memberRoot, hostEmptyCached_eq, ValueTree.inhabited_eq]
      cases q <;> rfl

def groundRootCertified (ctx : Context) (known : CertifiedFrame ctx)
    (recur : CertifiedRecur ctx) (cap : Nat) : Pat → GroundM Pat
  | raw@(.app h args) => do
    let out := ctx.groundHost raw
    if out != raw then emitGround out else
    match ctx.info.equations[h.name]? with
    | none => return raw
    | some eqns =>
      match ← ctx.dispatchCertified known recur cap h args eqns with
      | .Unique (done, rhs) => recur done (ctx.respell rhs)
      | .NoMatch => return raw
      | .Conflict => throw .conflict
  | p => emitGround (ctx.logicalRoot known p)

theorem groundRootCertified_eq (ctx : Context) (known : CertifiedFrame ctx)
    (recur : CertifiedRecur ctx) (spec : GroundRecur) (same : ∀ ds, recur ds = spec ds.erase)
    (cap : Nat) (p : Pat) :
    ctx.groundRootCertified known recur cap p = ctx.groundRootM known.erase spec cap p := by
  cases p <;> try rfl
  case cmp | test =>
    rw [groundRootCertified, logicalRoot_eq ctx known cap] <;> first | rfl | simp
  case app h args =>
    rw [groundRootCertified, groundRootM]
    dsimp only
    split
    · rfl
    split
    · rfl
    next eqns he =>
      have matched := select_map (CertifiedFrame.result (ctx := ctx))
        (ctx.respell ∘ Prod.snd) Equation.rank eqns (ctx.groundCallCertified known recur cap h args)
      simp only [groundCallCertified_eq ctx known recur spec same] at matched
      rw [dispatchCertified_eq, ← matched, bind_map_left]
      change (uniqueMatchM _ _ _ _ >>= _) = _
      congr 1
      funext sel
      cases sel with
      | Unique pair => exact congrFun (same pair.1) _
      | _ => rfl

def groundBranchCertified (ctx : Context) (cap : Nat)
    (eval : Option Head → CertifiedRecur ctx)
    (parent : Option Head) (done : CertifiedFrame ctx) (p : Pat) : BranchAttempt → GroundM Pat
  | .selected q => eval none done q
  | .residual q => deferProbe q (ctx.groundRootCertified done (eval none) cap q)
  | .ordinary => do
    let spine := ctx.spineHead p
    let q ← descendM (eval spine done) p
    if spine.isSome && spine == parent then
      return q
    deferProbe q (ctx.groundRootCertified done (eval none) cap q)

theorem groundBranchCertified_eq (ctx : Context) (cap : Nat)
    (eval : Option Head → CertifiedRecur ctx) (spec : Option Head → GroundRecur)
    (same : ∀ parent ds, eval parent ds = spec parent ds.erase)
    (parent : Option Head) (done : CertifiedFrame ctx) (p : Pat) (attempt : BranchAttempt) :
    ctx.groundBranchCertified cap eval parent done p attempt =
      ctx.groundBranchM cap spec parent done.erase p attempt := by
  cases attempt <;> simp only [groundBranchCertified, groundBranchM, same,
    groundRootCertified_eq ctx done (eval none) (spec none) (same none)]

private def solveCached (ctx : Context) (cache : List (ValueTree ctx)) :
    Nat → Bindings → List Goal → Option (List Bindings)
  | _, env, [] => some [env]
  | 0, _, _ :: _ => none
  | fuel + 1, env, (s,p,q) :: rest =>
    let recur := ctx.solveCached cache fuel
    match p with
    | .var x =>
      let hit := do
        guard (!x.isSet && ValueTree.single ctx cache q)
        match env.lookup x with
        | some old => if old == q then pure env else none
        | none => pure ((x,q) :: env)
      match hit with
      | some out => recur out rest
      | none => match env.lookup x with
        | some old => recur env ((s,old,q) :: rest)
        | none => none
    | _ => ctx.solveStep recur env s p q rest

private theorem solveCached_eq (ctx : Context) (cache : List (ValueTree ctx)) (fuel : Nat) :
    ctx.solveCached cache fuel = ctx.solve fuel := by
  induction fuel with
  | zero =>
    funext env gs
    cases gs <;> rfl
  | succ n ih =>
    funext env gs
    cases gs with
    | nil => rfl
    | cons g gs =>
      rcases g with ⟨s,p,q⟩
      rw [solveCached.eq_def, solve]
      simp only [ih]
      cases p <;> try rfl
      unfold solveStep
      rw [bindTree]
      simp only [ValueTree.single_eq]
      rfl

private def denyCertified (ctx : Context) (cache : List (ValueTree ctx))
    (check : List Pat → Pat → GroundM Pat) (cap : Nat) : Pat → GroundM (Option KSort)
  | .bin .conj s a b => do
    if !hasMembership b || ValueTree.guardClosed cache a then return none
    let goals := ctx.relevant a b
    if !goals.isEmpty && goals.all ctx.goalOK then
      match ctx.solveCached cache 512 [] goals with
      | some outs => return if ← allExcludedM check cap a outs then some s else none
      | none => return none
    else return none
  | _ => pure none

private theorem denyCertified_eq (ctx : Context) (cache : List (ValueTree ctx))
    (check : List Pat → Pat → GroundM Pat) (cap : Nat) (p : Pat) :
    ctx.denyCertified cache check cap p = ctx.denyCaseM check cap p := by
  rw [denyCertified.eq_def, denyCaseM.eq_def]
  split
  · next s a b =>
      simp only [ValueTree.guardClosed_eq, solveCached_eq, excludedM]
      by_cases hm : hasMembership b = false
      · simp [hm, relevant, noGoals ctx b hm]
      · simp only [show hasMembership b = true by cases e : hasMembership b <;> simp_all, Bool.not_true, Bool.false_or]
        split
        · simp
        · split
          · split <;> simp
          · simp
  · rfl

def groundEvalCertified (ctx : Context) (cap : Nat) :
    Nat → Option Head → CertifiedRecur ctx
  | 0, _, _, p => do
    spendWork 1
    modify fun a => { a with truncated := true }
    return p
  | n + 1, parent, done, p => do
    spendWork 1
    if done.values.contains p then return p
    deferProbe p do
      let denied ← ctx.denyCertified done.cache
        (fun vs => ctx.groundEvalCertified cap n none {done with values := vs ++ done.values})
        cap p
      match denied with
      | some s =>
        spendOutput 1
        return .bot s
      | none =>
        let branch ← ctx.chooseBranchM (ctx.groundEvalCertified cap n none done) p
        ctx.groundBranchCertified cap (ctx.groundEvalCertified cap n) parent done p branch

theorem groundEvalCertified_eq (ctx : Context) (cap n : Nat) (parent : Option Head)
    (done : CertifiedFrame ctx) :
    ctx.groundEvalCertified cap n parent done = ctx.groundEvalM cap n parent done.erase := by
  induction n generalizing parent done with
  | zero => rfl
  | succ n ih =>
    funext p
    rw [groundEvalCertified, groundEvalM]
    simp only [ih, denyCertified_eq, groundBranchCertified_eq ctx cap _ _ ih]
    rfl

def groundEvalFast (ctx : Context) (cap n : Nat) (parent : Option Head) (done : GroundFrame) :=
  ctx.groundEvalCertified cap n parent (CertifiedFrame.start ctx done)

@[csimp] theorem groundEvalM_eq_fast : @groundEvalM = @groundEvalFast := by
  funext ctx cap n parent done
  rw [groundEvalFast, groundEvalCertified_eq, CertifiedFrame.start_eq]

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
