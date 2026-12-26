import KoreLean.Interpreter.Normalize.Values

namespace KoreLean.Exec.Context

/-- Large theories with thousands of compiled function equations benefit
    from evaluating individual ground calls before rebuilding their parents. -/
def groundMode (ctx : Context) : Bool :=
  match ctx.info.evalMode with
  | .auto => decide (ctx.info.equations.size > 256)
  | .cbv => true
  | .step => false

def matchView (ctx : Context) (lhs src : Pat) : Pat :=
  if ctx.groundMode then
    if ctx.apart lhs src then src else src.bottomUp (ctx.through (castTargets lhs))
  else if src.fits 256 then Pat.bottomUp (fun p => ctx.collapse (ctx.through (castTargets lhs) p)) src
  else src

def argumentHint : Pat → Pat
  | .bin .conj _ (.var x) _ | .bin .conj _ _ (.var x) => .var x
  | p => p

/-- A map membership may expose any entry and its complement, including
    an empty complement. These are candidate bindings only. The original
    membership and the equation guard must both hold after substitution. -/
def argumentViews (ctx : Context) (pattern value : Pat) : List Pat := Id.run do
  -- An equation hint should expose only casts with written one-value
  -- evidence. A bare order edge need not license deriving a new witness.
  let direct := if (castTargets pattern).all fun e =>
      ctx.info.functions.contains (injection e.1 e.2).head then
    let view := ctx.matchView pattern value
    if view == value then [value] else [value, view]
  else [value]
  let .app h [_,_] := pattern | return direct
  let some d := ctx.info.plain[h.name]? | return direct
  if Builtin.hookName? d.attrs != some "MAP.concat" then return direct
  let some roles := Builtin.Collections.roles? ctx.sig .map d.result | return direct
  let some rows := Builtin.Collections.read .map roles ctx.singleton value | return direct
  let write := Builtin.Collections.write .map roles
  return rows.zipIdx.map fun (entry,i) => .app h [write [entry], write (rows.eraseIdx i)]

/-- The whole pattern is tried before its bare alias variable. -/
def hintPatterns (pattern : Pat) : List Pat :=
  let short := argumentHint pattern
  if short == pattern then [pattern] else [pattern, short]

def tryHint (ctx : Context) (goal : Pat) (env : Bindings) (pattern value : Pat) :
    Option Bindings := do
  let out ← matchHint ctx.singleton env pattern value
  guard (!isBot (ctx.simplify (goal.subst KSort.var (fun x => out.lookup x))))
  return out

def hint (ctx : Context) (goal : Pat) (env : Bindings) (pattern value : Pat) :
    Option Bindings :=
  (ctx.argumentViews pattern value).findSome? fun view =>
    (hintPatterns pattern).findSome? fun written => ctx.tryHint goal env written view

/-- A premise may name a value that no argument binds. The written term
    under the bindings so far is a candidate for it. -/
def bindWitness (ctx : Context) (env : Bindings) (x : Var) (written : Pat) : Bindings :=
  let v := written.subst KSort.var (fun y => env.lookup y)
  if ctx.sig.result? v == some x.ty && v.every (P1.nodeOK ctx.sig []) then
    (matchEquation ctx.singleton env (.var x) v).getD env
  else env

/-- kompile often introduces fresh formal parameters Xᵢ and writes
    the actual left patterns as membership conjuncts in the premise.
    Infer bindings there. A variable bound by no argument takes the term
    a membership or an equality writes for it. Recheck the entire premise,
    including those conjuncts, after substitution. A failed hint leaves
    the bindings alone. -/
def inferArguments (ctx : Context) (goal : Pat) (env : Bindings) : Pat → Bindings
  | .bin _ _ p q => ctx.inferArguments goal (ctx.inferArguments goal env p) q
  | .cmp .mem _ _ (.var x) pattern =>
    match env.lookup x with
    | none => ctx.bindWitness env x pattern
    | some value => (ctx.hint goal env pattern value).getD env
  | .cmp .mem _ _ pattern (.var x) =>
    match env.lookup x with
    | none => env
    | some value => (ctx.hint goal env pattern value).getD env
  | .cmp .eq _ _ (.var x) value =>
    match env.lookup x with
    | none => ctx.bindWitness env x value
    | some _ => env
  | .cmp .eq _ _ value (.var x) =>
    match env.lookup x with
    | none => ctx.bindWitness env x value
    | some _ => env
  | _ => env

/-- A conjunct may name a value only after a later conjunct binds the
    variables it reads. Repeat the inference while it still adds bindings. -/
def inferRounds (ctx : Context) (goal : Pat) : Nat → Bindings → Bindings
  | 0, env => env
  | n + 1, env =>
    let out := ctx.inferArguments goal env goal
    if out.length == env.length then out else ctx.inferRounds goal n out

def premiseRounds : Nat := 4

def matchCall (ctx : Context) (eqn : Equation) (args : List Pat) : Option Bindings := do
  let env ← matchEquationArgs ctx.singleton [] eqn.args args
  let out := match eqn.premise with
    | none => env
    | some p => ctx.inferRounds p premiseRounds env
  guard (out.all fun pair =>
    ctx.sig.result? pair.2 == some pair.1.ty && pair.2.every (P1.nodeOK ctx.sig []))
  return out

/-- A premise variable that no argument binds is universally quantified,
    so any single value of its sort that satisfies the premise will do. -/
def loose (eqn : Equation) (env : Bindings) : List Var :=
  match eqn.premise with
  | none => []
  | some p => (p.freeVars.filter fun x => !x.isSet && (env.lookup x).isNone).eraseDups

def witnesses (ctx : Context) (args : List Pat) (x : Var) : List Pat :=
  let constants := ctx.sig.declarations.filterMap fun d =>
    if d.params.isEmpty && d.args.isEmpty then some (Pat.app ⟨d.name, []⟩ []) else none
  let parts := args.flatMap (Pat.fold fun p subs => p :: subs.flatten)
  (constants ++ parts).eraseDups.filter fun c =>
    c.closed && ctx.sig.result? c == some x.ty && c.every (P1.nodeOK ctx.sig []) && ctx.singleton c

def complete (ctx : Context) (args : List Pat) : List Var → Bindings → List Bindings
  | [], env => [env]
  | x :: xs, env =>
    if x.isSet || (env.lookup x).isSome then ctx.complete args xs env
    else (ctx.witnesses args x).flatMap fun c => ctx.complete args xs ((x, c) :: env)

def looseLimit : Nat := 2

def callBindings (ctx : Context) (eqn : Equation) (args : List Pat) : List Bindings :=
  match ctx.matchCall eqn args with
  | none => []
  | some env =>
    let xs := loose eqn env
    if xs.isEmpty || xs.length > looseLimit then [env] else ctx.complete args xs env

/-- A successful match gives candidates for substitution. A premise must
    actually reduce to top. Its checker may use fewer resources than the
    enclosing reduction. -/
def acceptPremise (check : Pat → Pat) (cap : Nat) (env : Bindings) : Option Pat → Bool
  | none => true
  | some p =>
    let q := p.subst KSort.var (fun x => env.lookup x)
    q.fits cap && q.closed && isTop (check q)

def reduceEquation? (ctx : Context) (check : Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) (eqn : Equation) : Option Pat := do
  guard (h == eqn.head)
  let env ← (ctx.callBindings eqn args).find? fun env => acceptPremise check cap env eqn.premise
  let rhs := eqn.rhs.subst KSort.var (fun x => env.lookup x)
  guard (rhs.fits cap && rhs.closed)
  return ctx.simplify rhs

def reduceOverload? (ctx : Context) (check : Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) : Option Pat := do
  let equations ← ctx.info.coercions[h.name]?
  let applicable := equations.filterMap fun pair =>
    (ctx.reduceEquation? check cap h args pair.2).map (fun rhs => (pair.1, rhs))
  let meet ← ctx.overloadMeet? (applicable.map Prod.fst)
  applicable.lookup meet

def termNode : Pat → Bool
  | .app .. | .var _ | .dv .. | .lit _ => true
  | _ => false

def tidy (ctx : Context) (eqn : Equation) : Equation :=
  if eqn.args.all (Pat.every termNode) then eqn
  else
    let args := eqn.args.map ctx.simplify
    if (Pat.app eqn.head args).every binderFree then { eqn with args := args } else eqn

def formalVar? : Pat → Option Var
  | .var x => some x
  | _ => none

/-- An equation without premise, whose arguments are distinct variables
    and whose right side is closed, holds at any arguments of the declared
    sorts, open ones included. An element variable takes a one-element
    argument, and a set variable takes any. -/
def constantCall? (ctx : Context) (h : Head) (args : List Pat) (eqn : Equation) : Option Pat := do
  let xs ← eqn.args.mapM formalVar?
  guard (h == eqn.head && eqn.premise.isNone && eqn.rhs.closed && xs.length == args.length &&
    decide xs.Nodup && (xs.zip args).all fun (x, a) =>
      (x.isSet || ctx.singleton a) && ctx.sig.result? a == some x.ty &&
        a.every (P1.nodeOK ctx.sig []))
  return eqn.rhs

def applyEquation? (ctx : Context) (check : Pat → Pat) (cap : Nat) (h : Head) (args : List Pat)
    (e : Equation) : Option Pat :=
  (ctx.reduceEquation? check cap h args (ctx.tidy e)).orElse fun _ => ctx.constantCall? h args e

/-- Two sorted closed application terms the written equalities make one. -/
def tied (ctx : Context) (p q : Pat) : Bool :=
  !ctx.info.ties.isEmpty && Tie.term p && Tie.term q &&
    (ctx.sig.result? p).isSome && p.every (P1.nodeOK ctx.sig []) &&
    (ctx.sig.result? q).isSome && q.every (P1.nodeOK ctx.sig []) &&
    Tie.normal ctx.sig ctx.info.ties (ctx.info.ties.length + 8) p ==
      Tie.normal ctx.sig ctx.info.ties (ctx.info.ties.length + 8) q

/-- A literal in the spelling its value reads back as. -/
def respell (ctx : Context) : Pat → Pat
  | raw@(.dv s t) =>
    match ctx.literal? s t with
    | some a => if ctx.literal? s a == some a then ctx.retain raw (.dv s a) else raw
    | none => raw
  | p => p

/-- Compare Float data by value while retaining the written tokens for
    output. In particular the comparison distinguishes decimal overflow from infinity. -/
def outputSpelling (ctx : Context) (p : Pat) : Pat :=
  if (match p with
      | .dv s _ => Builtin.domainName? ctx.sig s == some "FLOAT.Float"
      | _ => false) then p else ctx.respell p

/-- Two sorted terms that differ only in the spelling of literal values. -/
def respelled (ctx : Context) (p q : Pat) : Bool :=
  p != q && (ctx.sig.result? p).isSome && p.every (P1.nodeOK ctx.sig []) &&
    (ctx.sig.result? q).isSome && q.every (P1.nodeOK ctx.sig []) &&
    p.bottomUp ctx.respell == q.bottomUp ctx.respell

/-- An indexed equation gives `q` at the sorted call `p`. -/
def stepsTo (ctx : Context) (p q : Pat) : Bool :=
  match p with
  | .app h args =>
    (ctx.sig.result? p).isSome && p.every (P1.nodeOK ctx.sig []) &&
      match ctx.info.equations[h.name]? with
      | some eqns => eqns.any fun e =>
        ctx.applyEquation? ctx.simplify (p.nodeCount + q.nodeCount + 64) h args e == some q
      | none => false
  | _ => false

/-- Two indexed equations give `p` and `q` at one call of closed arguments,
    so both are that call's value, one of them is the other's value, or the
    written equalities make them one. -/
def sameValue (ctx : Context) (p q : Pat) : Bool :=
  let cap := p.nodeCount + q.nodeCount + 64
  ctx.tied p q || ctx.stepsTo p q || ctx.stepsTo q p || ctx.respelled p q ||
    ctx.info.equations.toList.any fun (n, eqns) =>
    eqns.any fun e0 =>
      e0.head.name == n && e0.args.all Pat.closed &&
        (ctx.sig.result? (.app e0.head e0.args)).isSome &&
        (Pat.app e0.head e0.args).every (P1.nodeOK ctx.sig []) &&
        eqns.any (fun e => ctx.applyEquation? ctx.simplify cap e0.head e0.args e == some p) &&
        eqns.any (fun e => ctx.applyEquation? ctx.simplify cap e0.head e0.args e == some q)

/-- Two values of one call share their element where the first has one. -/
def meetValues (ctx : Context) : Pat → Pat
  | raw@(.test .ceil a s (.bin .conj t p q)) =>
    if a == t && ctx.inhabited p && ctx.sameValue p q then .top s else raw
  | p => p

/-- A written equality of two closed terms of one head that is no function
    names neither as the value of the other. It is held by the closure of
    the written equalities and rewrites nothing. -/
def directed (ctx : Context) (h : Head) (e : Equation) : Bool :=
  -- A nullary definition that unconditionally embeds its own call can
  -- only unroll again. Keep the equation available as evidence.
  if e.args.isEmpty && e.premise.isNone &&
      !e.rhs.every (fun p => p != .app e.head []) then false
  else Equation.callable ctx.sig h || !((Tie.sides? e).isSome &&
    match e.rhs with
    | .app g _ => g == e.head
    | _ => false)

def formal? (env : Bindings) : Pat → Option Var
  | .var x => if !x.isSet && (env.lookup x).isNone then some x else none
  | _ => none

/-- Each formal variable takes its argument, and every other written
    argument is left to be met by its value. -/
def bindFormals : List Pat → List Pat → Bindings → Option (Bindings × List (Pat × Pat))
  | [], [], env => some (env, [])
  | p :: ps, v :: vs, env =>
    match formal? env p with
    | some x => bindFormals ps vs ((x, v) :: env)
    | none => (bindFormals ps vs env).map fun out => (out.1, (p, v) :: out.2)
  | _, _, _ => none

/-- Each value is an element of the written argument it stands at. -/
def meets (ctx : Context) (s : KSort) (θ : Var → Option Pat) : List (Pat × Pat) → Option (List Pat)
  | [] => some []
  | pair :: rest => do
    let q := pair.1.subst KSort.var θ
    let a ← ctx.sig.result? pair.2
    guard (ctx.sig.result? q == some a && ctx.atMostOne q && q.every (P1.nodeOK ctx.sig []))
    let tail ← ctx.meets s θ rest
    return .cmp .mem a s pair.2 q :: tail

/-- A pattern that holds only where the equation applies at the call,
    with the value the equation then gives. -/
def applicability? (ctx : Context) (s : KSort) (e : Equation) (vals : List Pat) :
    Option (Pat × Pat) := do
  guard (vals.all fun v => v.closed && ctx.singleton v && v.every (P1.nodeOK ctx.sig []))
  let found ← bindFormals e.args vals []
  guard (found.1.all fun pair => ctx.sig.result? pair.2 == some pair.1.ty)
  let θ := fun x => found.1.lookup x
  let rhs := e.rhs.subst KSort.var θ
  guard rhs.closed
  let tests ← ctx.meets s θ found.2
  let premise := (e.premise.map (·.subst KSort.var θ)).getD (.top s)
  guard (predicate premise && ctx.sig.result? premise == some s)
  let body := EquationOrder.conjAll s (tests ++ [premise])
  let test := EquationOrder.close s (EquationOrder.ordered body.freeVars.eraseDups body) body
  guard (ctx.sig.result? test == some s && test.every (P1.nodeOK ctx.sig []))
  return (test, rhs)

/-- The conditions known to hold and to fail on the way to a branch. -/
structure Known where
  yes : List Pat := []
  no : List Pat := []

inductive Discharge where
  | holds
  | fails
  | left (r : Pat)

def Known.holds (k : Known) (s : KSort) : Pat → Bool
  | .top t => t == s
  | .un .neg t p => (t == s && k.no.contains p) || k.yes.contains (.un .neg t p)
  | c => k.yes.contains c

def Known.fails (k : Known) : Pat → Bool
  | .bot _ => true
  | .un .neg t p => k.yes.contains p || k.no.contains (.un .neg t p)
  | c => k.no.contains c

def Known.deny (k : Known) (s : KSort) : Pat → Known
  | .un .neg t p =>
    if t == s then { k with yes := p :: k.yes } else { k with no := .un .neg t p :: k.no }
  | r => { k with no := r :: k.no }

/-- What the known conditions leave of a condition. Only a condition
    found to hold, or left in part, is relied on. -/
def discharge (s : KSort) (k : Known) (q : Pat) : Discharge :=
  let cs := EquationOrder.conjuncts q
  if cs.any k.fails then .fails
  else
    let rs := cs.filter (!k.holds s ·)
    if rs.isEmpty then .holds
    else if k.fails (EquationOrder.conjAll s rs) then .fails
    else .left (EquationOrder.conjAll s rs)

mutual
  /-- The term stands in the pattern under applications alone. -/
  def standsIn (q : Pat) : Pat → Bool
    | p@(.app _ ps) => p == q || standsInArgs q ps
    | p => p == q

  def standsInArgs (q : Pat) : List Pat → Bool
    | [] => false
    | p :: ps => standsIn q p || standsInArgs q ps
end

/-- A predicate of tests and comparisons read at another result sort. -/
def resort (s : KSort) : Pat → Pat
  | .top _ => .top s
  | .bot _ => .bot s
  | .test o a _ p => .test o a s p
  | .cmp o a _ p q => .cmp o a s p q
  | .un .neg _ p => .un .neg s (resort s p)
  | .bin .conj _ p q => .bin .conj s (resort s p) (resort s q)
  | p => p

def resortable : Pat → Bool
  | .top _ | .bot _ | .test .. | .cmp .. => true
  | .un .neg _ p => resortable p
  | .bin .conj _ p q => resortable p && resortable q
  | _ => false

/-- A meet of two patterns, with its sorts. -/
def termMeet? : Pat → Option (KSort × KSort × Pat × Pat)
  | .test .ceil u a (.bin .conj _ p v) => some (u,a,p,v)
  | _ => none

/-- The first meet among the conjuncts, with the conjuncts beside it. -/
def firstMeet : List Pat → Option (KSort × KSort × Pat × Pat × List Pat)
  | [] => none
  | c :: cs =>
    match termMeet? c with
    | some (u,a,p,v) => some (u,a,p,v,cs)
    | none => (firstMeet cs).map fun (u,a,p,v,rest) => (u,a,p,v,c :: rest)

/-- The definedness of a term standing in either side of the meet. -/
def absorbed (p v : Pat) : Pat → Bool
  | .test .ceil _ _ q => standsIn q p || standsIn q v
  | _ => false

/-- The first meet written at its own sort with the other conditions
    beside it. The definedness of a term standing in the meet is not
    written. -/
def meetBase (ctx : Context) (a : KSort) (φ : Pat) : Option (KSort × Pat) :=
  match firstMeet (EquationOrder.conjuncts φ) with
  | some (u,t,p,v,rest) =>
    if t == a && ctx.sig.sortOK [] a && ctx.lawTyped u p && ctx.lawTyped u v &&
        rest.all (fun c => resortable c && ctx.lawTyped a c) then
      some (u,.bin .conj u p (EquationOrder.conjAll u
        (v :: (rest.filter (!absorbed p v ·)).map (resort u))))
    else none
  | none => none

/-- W2 at an equation, under the binders of the condition. -/
def meetBody (ctx : Context) (a : KSort) : Pat → Option (KSort × Pat)
  | .bind .ex _ x φ => (meetBody ctx a φ).map fun (u,ψ) => (u,.bind .ex u x ψ)
  | φ => ctx.meetBase a φ

/-- The other of two patterns, one of which is the call. -/
def beside? (call a b : Pat) : Option Pat :=
  if a == call then some b else if b == call then some a else none

/-- A call at a bound variable that meets the same call at a closed
    argument and a second closed pattern. The call has at most one value,
    so the two closed patterns meet, and the closed argument is a witness. -/
def witnessCore (ctx : Context) (u : KSort) (x : Var) (a b : Pat) (k : KSort) (c d : Pat) :
    Option Pat :=
  match a, b with
  | .app h [.var y], .app g [w] =>
    match beside? (.app h [.var y]) c d with
    | some v =>
      if y == x && g == h && !x.isSet && k == u && (Pat.app g [w]).closed && v.closed &&
          ctx.atMostOne (.app h [.var y]) && ctx.lawTyped u (.app h [.var y]) &&
          ctx.lawTyped u (.app g [w]) && ctx.lawTyped x.ty w && ctx.lawTyped u v then
        some (.bin .conj u (.app g [w]) v)
      else none
    | none => none
  | _, _ => none

def witnessed (ctx : Context) (u : KSort) : Pat → Option Pat
  | .bind .ex _ x (.bin .conj _ a (.bin .conj _ b (.test .ceil _ k (.bin .conj _ c d)))) =>
    match ctx.witnessCore u x a b k c d with
    | some r => some r
    | none => ctx.witnessCore u x b a k c d
  | _ => none

/-- A condition an equation applies on is the meet of its first argument
    with the argument's pattern, at the argument's sort. -/
def writtenMeet (ctx : Context) (s : KSort) : Pat → Pat
  | raw@(.test .ceil a t body) =>
    match ctx.meetBody a body with
    | some (u,ψ) =>
      let r := Pat.test .ceil u t ((ctx.witnessed u ψ).getD ψ)
      if ctx.sig.result? r == some s && r.every (P1.nodeOK ctx.sig []) then r else raw
    | none => raw
  | p => p

/-- A condition quantified over its own variables, written as one test. -/
def wrap (ctx : Context) (s : KSort) : Pat → Pat
  | .bind .ex t x p =>
    if t == s && predicate p then ctx.writtenMeet s (.test .ceil s s (.bind .ex t x p))
    else .bind .ex t x p
  | p => p

def present (ctx : Context) (s : KSort) : Pat → Pat
  | .bin .conj t a b => .bin .conj t (present ctx s a) (present ctx s b)
  | .un .neg t a => .un .neg t (present ctx s a)
  | p => ctx.wrap s p

def branch (ctx : Context) (s : KSort) (rhs q : Pat) : Pat :=
  if isTop q then rhs else .bin .conj s rhs (ctx.present s q)

/-- The equations in their order. One that applies on a condition not yet
    decided gives its value under that condition, and the later ones are
    read where the condition fails. -/
def splitWalk (ctx : Context) (check : Pat → Pat) (s : KSort) (vals : List Pat) :
    List Equation → Known → List Pat → Option (List Pat)
  | [], _, _ => none
  | e :: es, known, acc =>
    match ctx.applicability? s e vals with
    | none => none
    | some (a, rhs) =>
      match discharge s known (check a) with
      | .fails => splitWalk ctx check s vals es known acc
      | .holds => some (acc ++ [ctx.branch s rhs (check a)])
      | .left r =>
        splitWalk ctx check s vals es (known.deny s r) (acc ++ [ctx.branch s rhs (check a)])

def disjAll (s : KSort) : List Pat → Pat
  | [] => .bot s
  | [p] => p
  | p :: ps => .bin .disj s p (disjAll s ps)

/-- A call none of whose equations applies outright is the union of the
    values its equations give, each under the condition it applies on,
    when those conditions leave no case out. -/
def splitCall (ctx : Context) (check : Pat → Pat) (h : Head) (args : List Pat)
    (eqns : List Equation) : Option Pat := do
  let s ← ctx.sig.result? (.app h args)
  guard (eqns.all fun e => e.head == h)
  let branches ← ctx.splitWalk check s args eqns {} []
  return disjAll s branches

/-- An equality with its lesser side first and a conjunction with its
    operands in order. -/
def arrange : Pat → Pat
  | .cmp .eq a t l r => if before r l == .lt then .cmp .eq a t r l else .cmp .eq a t l r
  | .un .neg t p => .un .neg t (arrange p)
  | .bin .conj t a b =>
    EquationOrder.conjAll t ((EquationOrder.conjuncts (.bin .conj t (arrange a) (arrange b))).mergeSort
      fun x y => before x y != .gt)
  | p => p

def arranged (ctx : Context) (s : KSort) (q : Pat) : Pat :=
  let r := arrange q
  if ctx.sig.result? r == some s && r.every (P1.nodeOK ctx.sig []) then r else q

def literalsApart (ctx : Context) : Pat → Pat → Bool
  | .dv s a, .dv t b => ctx.apart (.dv s a) (.dv t b)
  | _, _ => false

/-- Two equalities of one term with two literals that are apart. -/
def equatedApart (ctx : Context) : Pat → Pat → Bool
  | .cmp .eq _ _ a b, .cmp .eq _ _ c d =>
    (a == c && ctx.literalsApart b d) || (b == d && ctx.literalsApart a c) ||
      (a == d && ctx.literalsApart b c) || (b == c && ctx.literalsApart a d)
  | _, _ => false

def Known.failsWith (ctx : Context) (k : Known) : Pat → Bool
  | .bot _ => true
  | .un .neg t p => k.yes.contains p || k.no.contains (.un .neg t p)
  | c => k.no.contains c || k.yes.any (ctx.equatedApart · c)

def Known.accept (k : Known) (r : Pat) : Known :=
  { k with yes := EquationOrder.conjuncts r ++ k.yes }

/-- What the known conditions leave of a condition, where two equalities
    of one term with literals apart also count as failing. -/
def dischargeWith (ctx : Context) (s : KSort) (k : Known) (q : Pat) : Discharge :=
  let cs := EquationOrder.conjuncts q
  if cs.any (k.failsWith ctx) then .fails
  else
    let rs := cs.filter (!k.holds s ·)
    if rs.isEmpty then .holds
    else if k.failsWith ctx (EquationOrder.conjAll s rs) then .fails
    else .left (EquationOrder.conjAll s rs)

/-- The condition of a case with the conditions that hold beside it,
    each written once. -/
def beside (ctx : Context) (s : KSort) (c : Pat) (more : List Pat) : Pat :=
  let cs := EquationOrder.conjuncts c
  let extra := (more.filter (!cs.contains ·)).eraseDups
  let q := EquationOrder.conjAll s (extra ++ cs)
  if !extra.isEmpty && ctx.sig.result? q == some s && q.every (P1.nodeOK ctx.sig []) then q else c

/-- The condition an equation applies on at the call, read at the sort
    of the state and written in order. -/
def caseTest? (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (e : Equation) :
    Option (Pat × Pat) :=
  match ctx.applicability? a e vals with
  | none => none
  | some (test, rhs) =>
    let c := check test
    if resortable c && ctx.sig.result? (resort s c) == some s &&
        (resort s c).every (P1.nodeOK ctx.sig []) then
      some (ctx.writtenMeet s (ctx.arranged s (resort s c)), rhs)
    else none

/-- The conditions of the later equations whose values are apart from
    this one, where the known conditions leave them undecided: no element
    of the call is where both hold. -/
def exclusions (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (known : Known)
    (rhs : Pat) : List Equation → List Pat
  | [] => []
  | e :: es =>
    let rest := exclusions ctx check a s vals known rhs es
    match ctx.caseTest? check a s vals e with
    | some (c, other) =>
      if (ctx.apart rhs other || ctx.apart other rhs) && (ctx.inhabited rhs || ctx.inhabited other) then
        match ctx.dischargeWith s known c with
        | .left r => .un .neg s r :: rest
        | _ => rest
      else rest
    | none => rest

/-- A conjunction of equalities of closed terms. -/
def closedEqualities (q : Pat) : Bool :=
  (EquationOrder.conjuncts q).all fun
    | .cmp .eq _ _ l r => l.closed && r.closed
    | _ => false

/-- The conditions found to fail since the walk began, each written as
    failing. -/
def Known.path (k : Known) (s : KSort) (old : Nat) : List Pat :=
  ((k.no.take (k.no.length - old)).reverse).map (.un .neg s ·)

/-- The equations in their order. One that applies on a condition not yet
    decided gives its value under that condition, and the later ones are
    read where the condition fails. Where every condition left is an
    equality of closed terms, the call itself is kept where all fail. -/
def caseWalk (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (old : Known) :
    List Equation → Known → List (Pat × Pat) → Option (List (Pat × Pat) × Pat)
  | [], known, acc =>
    let path := known.path s old.no.length
    let rest := EquationOrder.conjAll s path
    if !acc.isEmpty && known.yes.length == old.yes.length &&
        (known.no.take (known.no.length - old.no.length)).all closedEqualities &&
        ctx.sig.result? rest == some s && rest.every (P1.nodeOK ctx.sig []) then
      some (acc, rest)
    else none
  | e :: es, known, acc =>
    match ctx.caseTest? check a s vals e with
    | none => none
    | some (c, rhs) =>
      match ctx.dischargeWith s known c with
      | .fails => caseWalk ctx check a s vals old es known acc
      | .holds => none
      | .left r =>
        caseWalk ctx check a s vals old es (known.deny s r)
          (acc ++ [(rhs, ctx.beside s c (known.path s old.no.length ++
            ctx.exclusions check a s vals (known.accept r) rhs es))])

/-- The equalities a premise is left to, when it is left to equalities of
    closed terms alone. -/
def premiseKey (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat) (e : Equation) :
    Option (List Pat) :=
  match ctx.caseTest? check a s vals e with
  | some (c, _) => if closedEqualities c then some (EquationOrder.conjuncts c) else none
  | none => none

def keyBefore : Option (List Pat) × Equation → Option (List Pat) × Equation → Bool
  | (some xs, _), (some ys, _) => befores xs ys != .gt
  | _, _ => true

/-- Equations whose premises are left to equalities of closed terms are
    read from the least premise, whatever order they were written in. -/
def caseOrder (ctx : Context) (check : Pat → Pat) (a s : KSort) (vals : List Pat)
    (eqns : List Equation) : List Equation :=
  ((eqns.map fun e => (ctx.premiseKey check a s vals e, e)).mergeSort keyBefore).map (·.2)

/-- The conditions a state is written under, as known to hold or fail. -/
def knownOf : List Pat → Known
  | [] => {}
  | .un .neg _ q :: cs => let k := knownOf cs; { k with no := q :: k.no }
  | c :: cs => let k := knownOf cs; { k with yes := c :: k.yes }

/-- The values the equations of a function give a call they leave to
    conditions, each with its condition at the sort of the state, and the
    condition the call is kept under. -/
def stuckCases? (ctx : Context) (check : Pat → Pat) (s : KSort) (conds : List Pat) :
    Pat → Option (List (Pat × Pat) × Pat)
  | .app h args =>
    match ctx.info.equations[h.name]?, ctx.sig.result? (.app h args) with
    | some eqns, some a =>
      let eqns := eqns.filter (ctx.directed h)
      if Equation.callable ctx.sig h && eqns.all (fun e => e.head == h) &&
          (Pat.app h args).closed && (Pat.app h args).every (P1.nodeOK ctx.sig []) then
        ctx.caseWalk check a s args (knownOf conds) (ctx.caseOrder check a s args eqns) (knownOf conds) []
      else none
    | _, _ => none
  | _ => none

/-- At a function symbol the equations apply in their order. Elsewhere every
    equation is a held written equality, and their values meet order-free. -/
def preserveGeneral (ctx : Context) (h : Head) :=
  ctx.marked h "constructor" && ctx.sig.axioms.any fun f => match f.body with
    | .bin .rewrites _ l _ => !l.every fun
      | .app ⟨"inj",[_,_]⟩ [.var _] => false
      | _ => true
    | _ => false

/-- Embedding through uninterpreted application contexts. A hook or a
    defined symbol can compute away the apparent increase in size. -/
private def embeds (ctx : Context) (arg : Pat) (p : Pat) : Bool :=
  p == arg || match p with
    | .app h ps => !ctx.info.equations.contains h.name && (Builtin.call? ctx.sig h ps).isNone &&
        ps.any (fun q => ctx.embeds arg q)
    | _ => false

private def growingCall (ctx : Context) (h : Head) (args : List Pat) (rhs : Pat)
    (accept : List Pat → Bool) : Bool :=
  !rhs.every fun
    | .app g ps => !(g == h && args != ps && args.length == ps.length &&
        (args.zip ps).all (fun (a,p) => ctx.embeds a p) && accept ps)
    | _ => true

/-- Without rewrite rules a larger spelling of the same set is optional.
    Keep the smaller term when the recursive call would itself expand again.
    Look ahead only after selection, retaining priority and conflict checks. -/
private def expanding (ctx : Context) (check : Pat → Pat) (cap : Nat)
    (h : Head) (args : List Pat) (es : List Equation) (rhs : Pat) : Bool :=
  ctx.growingCall h args rhs fun ps =>
    ctx.sig.rules.isEmpty && Equation.rewritten ctx.sig h &&
      match Equation.uniqueMatch ctx.respell Equation.rank es (ctx.applyEquation? check cap h ps) with
      | .Unique next => ctx.growingCall h ps next (fun _ => true)
      | .Conflict | .NoMatch => false

def equationRoot (ctx : Context) (check : Pat → Pat) (cap : Nat) : Pat → Pat
  | .app h args =>
    let raw := Pat.app h args
    match ctx.reduceOverload? check cap h args with
    | some narrow => if ctx.preserveGeneral h then raw else ctx.retain raw narrow
    | none =>
      match ctx.info.equations[h.name]? with
      | none => raw
      | some eqns =>
        let eqns := eqns.filter (ctx.directed h)
        let rewritten := Equation.rewritten ctx.sig h
        let found :=
          if rewritten then
            Equation.uniqueMatch ctx.respell Equation.rank eqns (ctx.applyEquation? check cap h args)
          else Equation.heldChoice ctx.sig (eqns.filterMap fun e =>
            (ctx.applyEquation? check cap h args e).map (Equation.heldKey ctx.sig e, ·))
        match found with
        | .Unique rhs => if ctx.expanding check cap h args eqns rhs then raw else ctx.respell (ctx.retain raw rhs)
        | .Conflict => raw
        | .NoMatch =>
          if rewritten && Equation.callable ctx.sig h then
            match ctx.splitCall check h args eqns with
            | some rhs => if ctx.expanding check cap h args eqns rhs then raw else ctx.retain raw rhs
            | none => raw
          else raw
  | q => q


end KoreLean.Exec.Context
