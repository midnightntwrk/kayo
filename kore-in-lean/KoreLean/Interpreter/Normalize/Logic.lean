import KoreLean.Interpreter.Normalize.Equations

namespace KoreLean.Exec.Context

/-- Strip a defined base from a same-sort existential test. -/
def projectGuard (ctx : Context) : Pat → Pat
  | raw@(.test .ceil a s (.bin .conj t p q)) =>
    if a == s && t == s && predicate q && ctx.inhabited p then ctx.retain raw q else raw
  | p => p

/-- A factorization through an intermediate sort witnesses membership
    in the existential image, even when the first leg is multivalued. -/
def factors (ctx : Context) (x : Var) : Pat → Pat → Bool
  | p@(.app ⟨"inj",[a,c]⟩ [d]), .app h [.var y] =>
    let v := Pat.app (injection a x.ty).head [d]
    let expanded := Pat.app h [v]
    y == x && !x.isSet && ctx.lawTyped x.ty v && ctx.lawTyped c expanded &&
      ctx.fuse expanded == p
  | .app f [p], .app g [q] => f == g && ctx.factors x p q
  | _,_ => false

def imageMeet (ctx : Context) : Pat → Pat
  | raw@(.bin .conj _ p (.bind .ex _ x q)) =>
    if ctx.factors x p q then ctx.retain raw p else raw
  | raw@(.bin .conj s p (.un .neg _ (.bind .ex _ x q))) =>
    if ctx.factors x p q then ctx.retain raw (.bot s) else raw
  | p => p

/-- An existential passes a condition that does not read its variable, and
    passes inside a definedness test. -/
def narrowScope (ctx : Context) : Pat → Pat
  | raw@(.bind .ex s x (.bin .conj t p q)) =>
    if t == s && !p.freeVars.contains x && (predicate p || (!p.closed && predicate q) || ctx.factors x p q) then
      ctx.retain raw (.bin .conj s p (.bind .ex s x q))
    else if t == s && !q.freeVars.contains x && predicate q then
      ctx.retain raw (.bin .conj s (.bind .ex s x p) q)
    else raw
  | raw@(.bind .ex s x (.test .ceil a t p)) =>
    if t == s then ctx.retain raw (.test .ceil a s (.bind .ex a x p)) else raw
  | p => p

/-- An existential over its own variable is the whole sort, and over a
    meet with it is the other operand. -/
def ownValue (ctx : Context) : Pat → Pat
  | raw@(.bind .ex s x (.var y)) => if y == x && !x.isSet then ctx.retain raw (.top s) else raw
  | raw@(.bind .ex _ x (.bin .conj _ (.var y) q)) =>
    if y == x && !x.isSet && !q.freeVars.contains x then ctx.retain raw q else raw
  | raw@(.bind .ex _ x (.bin .conj _ q (.var y))) =>
    if y == x && !x.isSet && !q.freeVars.contains x then ctx.retain raw q else raw
  | p => p

def literalsIn : Pat → List Pat := Pat.fold fun p children =>
  match p with
  | .dv .. => p :: children.flatten
  | _ => children.flatten

/-- The literals the indexed equations write, and the two a truth value
    is written with. -/
def literals (ctx : Context) (ty : KSort) : List Pat :=
  let written : List Pat := ctx.info.equations.toList.flatMap fun entry =>
    entry.2.flatMap fun (e : Equation) => (e.rhs :: e.args ++ e.premise.toList).flatMap literalsIn
  (written ++ [Pat.dv ty "true", Pat.dv ty "false"]).eraseDups

def nullary (ctx : Context) : List (Pat × KSort) :=
  ctx.sig.declarations.filterMap fun d =>
    if d.params.isEmpty && d.args.isEmpty then some (Pat.app ⟨d.name, []⟩ [], d.result) else none

/-- A symbol of one argument applied to each constant of its argument's
    sort. -/
def unaryOver (ctx : Context) (ty : KSort) : List Pat :=
  ((ctx.sig.declarations.filter fun d =>
    d.params.isEmpty && d.result == ty && d.args.length == 1).flatMap fun d =>
      ctx.nullary.filterMap fun c =>
        if d.args == [c.2] then some (Pat.app ⟨d.name, []⟩ [c.1]) else none).take 16

def constants (ctx : Context) (ty : KSort) : List Pat :=
  (ctx.nullary.map (·.1) ++ ctx.literals ty ++ ctx.unaryOver ty).filter
      fun c => ctx.sig.result? c == some ty && c.every (P1.nodeOK ctx.sig []) &&
        ctx.singleton c && c.closed

/-- A universal over a sort with an element holds nowhere when its body
    is empty. -/
def emptyAll (ctx : Context) : Pat → Pat
  | raw@(.bind .all s _ (.top _)) => ctx.retain raw (.top s)
  | raw@(.bind .all s x (.bot _)) =>
    if !(ctx.constants x.ty).isEmpty then ctx.retain raw (.bot s) else raw
  | p => p

/-- An existential holds wherever its body holds at one constant. -/
def constantWitness (ctx : Context) (cap : Nat) : Pat → Pat
  | raw@(.bind .ex s x p) =>
    if !x.isSet && (ctx.constants x.ty).any (fun c =>
        let body := p.subst KSort.var (Witness.assign x c)
        body.fits cap && isTop (ctx.simplify body)) then ctx.retain raw (.top s)
    else raw
  | p => p

def pairOpen? (x : Var) (p q : Pat) : Option Pat :=
  if p == .var x && !q.freeVars.contains x then some q
  else if q == .var x && !p.freeVars.contains x then some p
  else none

/-- A term a conjunct places the variable in, and whether the conjunct
    is an equality. -/
def forcedOpen? (x : Var) : Pat → Option (Pat × Bool)
  | .cmp .eq _ _ p q => (pairOpen? x p q).map (·, true)
  | .cmp .mem _ _ p q => (pairOpen? x p q).map (·, false)
  | .test .ceil _ _ (.bin .conj _ p q) => (pairOpen? x p q).map (·, false)
  | .bin .conj _ p q =>
    match forcedOpen? x p with
    | none => forcedOpen? x q
    | some v => some v
  | _ => none

/-- An equality needs a term with exactly one value, and a membership
    one with at most one. -/
def oneValue (ctx : Context) (strict : Bool) (v : Pat) : Bool :=
  if strict then ctx.singleton v else ctx.atMostOne v

/-- A body without binders is read at the one value a conjunct gives its
    variable, even when that value has variables of its own. -/
def openWitness (ctx : Context) (cap : Nat) : Pat → Pat
  | raw@(.bind .ex _ x p) =>
    if x.isSet || !p.every binderFree then raw else
    match forcedOpen? x p with
    | none => raw
    | some (v, strict) =>
      if ctx.oneValue strict v && ctx.sig.result? v == some x.ty && v.every (P1.nodeOK ctx.sig []) &&
          v.every binderFree then
        let body := p.subst KSort.var (Witness.assign x v)
        if body.fits cap then ctx.retain raw (ctx.simplify body) else raw
      else raw
  | p => p

def equates (x : Var) (t : Pat) : Pat → Bool
  | .cmp .eq _ _ (.var y) u => (y == x && u == t)
  | .cmp .eq _ _ u (.var y) => (y == x && u == t)
  | .bin .conj _ a b => equates x t a || equates x t b
  | _ => false

def memberOfVar? : Pat → Option (Var × Pat)
  | .test .ceil _ _ (.bin .conj _ (.var x) t) => some (x, t)
  | .test .ceil _ _ (.bin .conj _ t (.var x)) => some (x, t)
  | .cmp .mem _ _ (.var x) t => some (x, t)
  | _ => none

/-- A variable equal to a pattern is one of its elements. -/
def absorb (ctx : Context) : Pat → Pat
  | raw@(.bin .conj _ a b) =>
    if (memberOfVar? a).any (fun (x, t) => !x.isSet && equates x t b) then ctx.retain raw b
    else if (memberOfVar? b).any (fun (x, t) => !x.isSet && equates x t a) then ctx.retain raw a
    else raw
  | p => p

/-- The host's reading of the meet of a collection pattern with a closed
    collection, when it also shows the unit operand leaves that collection
    alone. -/
def hostMeet? (ctx : Context) (s : KSort) (p q : Pat) : Option Pat := do
  let attrs ← Builtin.Collections.attributes? ctx.sig s
  let unit ← Builtin.Collections.reference? attrs "unit"
  let concat ← Builtin.Collections.reference? attrs "concat"
  let probe ← Builtin.call? ctx.sig concat [.app unit [], q]
  let query ← Builtin.call? ctx.sig concat [.app unit [], .bin .conj s p q]
  match ctx.host ctx.sig ctx.readings probe, ctx.host ctx.sig ctx.readings query with
  | .singleton same, .value answer =>
    if same == q && ctx.sig.result? answer == some s && answer.every (P1.nodeOK ctx.sig []) then
      some answer
    else none
  | _, _ => none

def simplifyMeet (ctx : Context) : Pat → Pat
  | .bin o s p q => ctx.simplifyRoot (.bin o s (ctx.simplifyMeet p) (ctx.simplifyMeet q))
  | .test o a s p => ctx.simplifyRoot (.test o a s (ctx.simplifyMeet p))
  | p => p

def meetAnswer (ctx : Context) := if ctx.groundMode then ctx.simplifyMeet else ctx.simplify

/-- The host finds no element of the collection in the pattern. -/
def hostEmpty (ctx : Context) (p q : Pat) : Bool :=
  match ctx.sig.result? q with
  | some s => q.closed && (ctx.hostMeet? s p q).any fun answer => isBot (ctx.meetAnswer answer)
  | none => false

mutual
  /-- Two terms with no common element, by the host's meet of collections
      under the same injective heads. -/
  def clash (ctx : Context) : Pat → Pat → Bool
    | .app h ps, .app g qs =>
      (h == g && ctx.injective h && ctx.clashArgs ps qs) ||
        ctx.hostEmpty (.app h ps) (.app g qs) || ctx.hostEmpty (.app g qs) (.app h ps)
    | _, _ => false

  def clashArgs (ctx : Context) : List Pat → List Pat → Bool
    | p :: ps, q :: qs => ctx.clash p q || ctx.clashArgs ps qs
    | _, _ => false
end

/-- A meet of two terms the host shows to share no element is empty. -/
def meetEmpty (ctx : Context) : Pat → Pat
  | raw@(.bin .conj s p q) => if ctx.clash p q then ctx.retain raw (.bot s) else raw
  | p => p

/-- A term written under one definedness test, with the test taken off. -/
def liftArg? (ctx : Context) : Pat → Option (Pat × KSort × Pat)
  | .bin .conj t a (.test .ceil u v m) =>
    if t == v && ctx.sig.result? a == some t then some (a, u, m) else none
  | _ => none

/-- The first argument written under a definedness test, with the test
    taken off it. -/
def liftArgs (ctx : Context) : List Pat → Option (List Pat × KSort × Pat)
  | [] => none
  | p :: ps =>
    match ctx.liftArg? p with
    | some (a, u, m) => some (a :: ps, u, m)
    | none => (ctx.liftArgs ps).map fun out => (p :: out.1, out.2)

/-- A definedness test on an argument is a test on the whole call. -/
def liftTest (ctx : Context) : Pat → Pat
  | raw@(.app h ps) =>
    match ctx.liftArgs ps, ctx.sig.result? (.app h ps) with
    | some (qs, u, m), some s => ctx.retain raw (.bin .conj s (.app h qs) (.test .ceil u s m))
    | _, _ => raw
  | p => p

def holeVar (a : KSort) : Var := ⟨"%hole", a, false⟩

mutual
  /-- The call with the term read through a variable. -/
  def abstract (t : Pat) (x : Var) : Pat → Pat
    | .app h ps => if Pat.app h ps == t then .var x else .app h (abstractArgs t x ps)
    | p => p

  def abstractArgs (t : Pat) (x : Var) : List Pat → List Pat
    | [] => []
    | p :: ps => abstract t x p :: abstractArgs t x ps
end

mutual
  /-- The variable stands under applications alone. -/
  def strictAt (x : Var) : Pat → Bool
    | .var y => y == x
    | .app _ ps => strictArgs x ps
    | _ => false

  def strictArgs (x : Var) : List Pat → Bool
    | [] => false
    | p :: ps => strictAt x p || strictArgs x ps
end

/-- Compute singleton evidence and partial arguments in one traversal.
    Descend through applications only. A partial call with singleton
    arguments is itself the candidate, in left-to-right order. -/
def partialsArgs (ctx : Context) (ps : List Pat) : List Pat :=
  let visit : Pat → List (Bool × List Pat) → Bool × List Pat := fun p xs =>
    match p with
    | .app h args =>
      if xs.all Prod.fst then
        if ctx.functional h || ctx.hostSingleton h args then (true, [])
        else (false, if ctx.atMostOne p then [p] else [])
      else (false, xs.flatMap Prod.snd)
    | .var .. | .dv .. => (ctx.singleton p, [])
    | _ => (false, [])
  ps.flatMap fun p => (p.fold visit).2

/-- Only a small call is tried, since every attempt reads the whole call. -/
def dropLimit : Nat := 48

/-- The value of the call where it does not depend on the term, under
    the test that the term has a value. -/
def dropAt? (ctx : Context) (cap : Nat) (s : KSort) (raw t : Pat) : Option Pat :=
  match ctx.sig.result? t with
  | none => none
  | some a =>
    let x := holeVar a
    let read := abstract t x raw
    if !raw.freeVars.contains x && read.fits cap && read.every binderFree && strictAt x read &&
        read.subst KSort.var (Witness.assign x t) == raw &&
        ctx.sig.result? read == some s && read.every (P1.nodeOK ctx.sig []) &&
        t.every (P1.nodeOK ctx.sig []) && ctx.atMostOne t &&
        !(ctx.simplify read).freeVars.contains x then
      some (.bin .conj s (ctx.simplify read) (.test .ceil a s t))
    else none

/-- A call whose value does not depend on an argument term with at most
    one value is that value where the term has one. -/
def dropArgument (ctx : Context) (cap : Nat) : Pat → Pat
  | raw@(.app _ ps) =>
    match (if raw.fits dropLimit then ctx.sig.result? raw else none) with
    | none => raw
    | some s =>
      match (ctx.partialsArgs ps).findSome? (ctx.dropAt? cap s raw) with
      | some out => ctx.retain raw out
      | none => raw
  | p => p

/-- A call takes the constructor value its written equalities give it, a
    meet of two equal terms is either of them, and a term outside an equal
    one is empty. -/
def tieRoot (ctx : Context) : Pat → Pat
  | raw@(.bin .conj s p (.un .neg _ q)) => if ctx.tied p q then ctx.retain raw (.bot s) else raw
  | raw@(.bin .conj _ p q) => if p != q && ctx.tied p q then ctx.retain raw p else raw
  | raw@(.app h _) =>
    if !ctx.info.ties.isEmpty && Equation.callable ctx.sig h && Tie.term raw then
      let value := Tie.normal ctx.sig ctx.info.ties (ctx.info.ties.length + 8) raw
      if Equation.ctorOnly ctx.sig value then ctx.retain raw value else raw
    else raw
  | p => p

/-- The variable a premise places in a pattern, written bare or between
    the two `\top` operands the compiler adds. -/
def memberOf? : Pat → Option (Var × Pat)
  | .cmp .mem _ _ (.var x) g => some (x, g)
  | .bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var x) g) (.top _)) => some (x, g)
  | _ => none

def emptySide : Pat → Bool
  | .bot _ => true
  | .bin .conj _ (.bot _) _ => true
  | _ => false

/-- The equation leaves a call of `h` empty at every element the
    generator `c` of the sort `d` produces. -/
def emptyAt (ctx : Context) (h : Head) (d : KSort) (c : Head) (e : Equation) : Bool :=
  e.head == h && emptySide e.rhs &&
    match e.args, e.premise.bind memberOf? with
    | [.var x], some (y, .app g []) =>
      x == y && !x.isSet && x.ty == d && g == c && ctx.sig.profile? c == some ([], d)
    | [.var x], some (y, .app g [.var z]) =>
      x == y && !x.isSet && x.ty == d && g == c && z != x && !z.isSet &&
        ctx.sig.profile? c == some ([z.ty], d)
    | _, _ => false

def generatorList (ctx : Context) (s : KSort) :=
  (ctx.sig.declarations.filter fun d => Presentation.generator d && d.result == s).map
    fun d => Head.mk d.name []

def generatedCover (ctx : Context) (s : KSort) :=
  selected ctx.readings Point.constructorMeaning == some "constructors-unless-equated" &&
  selected ctx.readings Point.finiteTerms == some "generated" &&
  Presentation.active ctx.sig && Presentation.covered ctx.sig s &&
  ctx.sig.declarations.all fun d => !Presentation.generator d ||
    (d.params.isEmpty && ctx.sig.profile? ⟨d.name,[]⟩ == some (d.args,d.result))

def coversAt (ctx : Context) (s : KSort) :=
  if ctx.generatedCover s then (s,ctx.generatorList s) :: ctx.info.covers else ctx.info.covers

/-- A call whose equations leave it empty at every generator of a sort
    with a written cover is empty at every argument of that sort. -/
def emptyCall (ctx : Context) : Pat → Pat
  | raw@(.app h [a]) =>
    match ctx.sig.profile? h, ctx.info.equations[h.name]? with
    | some ([d], out), some eqns =>
      if ctx.sig.result? a == some d && a.every (P1.nodeOK ctx.sig []) &&
          (ctx.coversAt d).any (fun cover => cover.1 == d &&
            cover.2.all fun c => eqns.any (ctx.emptyAt h d c)) then ctx.retain raw (.bot out)
      else raw
    | _, _ => raw
  | p => p

/-- The closed pattern a premise places a variable in, or in the variable. -/
def placed? : Pat → Option Pat
  | .cmp .mem _ _ (.var _) g => some g
  | .cmp .mem _ _ g (.var _) => some g
  | .bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var _) g) (.top _)) => some g
  | .bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ g (.var _)) (.top _)) => some g
  | _ => none

/-- The calls at the closed argument `c` the premises of the indexed
    equations name. -/
def namedCalls (ctx : Context) (c : Pat) : List Pat :=
  if c.closed then
    ctx.info.equations.toList.flatMap fun entry => entry.2.filterMap fun e =>
      match e.args, e.premise.bind placed? with
      | [.var _], some g => if g == c then some (.app e.head [c]) else none
      | _, _ => none
  else []

/-- One or two indexed equations give `q` from a named call that has an
    element. -/
def valueOf (ctx : Context) (c q : Pat) : Bool :=
  (ctx.namedCalls c).any fun p =>
    ctx.inhabited p && p.every (P1.nodeOK ctx.sig []) &&
      (ctx.stepsTo p q || (ctx.namedCalls c).any fun r => ctx.stepsTo p r && ctx.stepsTo r q)

/-- A term has a value only where each term under its applications has
    one. -/
def ownDefined (ctx : Context) : Pat → Pat
  | raw@(.bin .conj _ p (.test .ceil _ _ q)) => if standsIn q p then ctx.retain raw p else raw
  | p => p

/-- The value of a call with an element has that element. -/
def definedValue (ctx : Context) : Pat → Pat
  | raw@(.test .ceil _ s (.app h [c])) =>
    if ctx.valueOf c (.app h [c]) then ctx.retain raw (.top s) else raw
  | p => p

/-- An equivalence of one side with itself is the whole sort, and with
    the empty set it is the complement of the other side. A universal
    test of the whole sort holds, and one of a complement of a side with
    an element fails. -/
def topSingleton (ctx : Context) (a : KSort) (p q : Pat) : Bool :=
  p == .top a && ctx.singleton q &&
    (ctx.sig.boolSort a || Builtin.domainName? ctx.sig a == some "STRING.String")

def logicRoot (ctx : Context) : Pat → Pat
  | raw@(.cmp .eq a s p q) =>
    if ctx.topSingleton a p q || ctx.topSingleton a q p then ctx.retain raw (.bot s) else raw
  | raw@(.un .neg s p) =>
    if let some t := Plain.boolFlip? ctx.sig.boolSort s p then ctx.retain raw (.dv s t) else raw
  | raw@(.bin .conj _ p q) =>
    if Plain.absorbs .disj p q then ctx.retain raw p
    else if Plain.absorbs .disj q p then ctx.retain raw q else raw
  | raw@(.bin .disj _ p q) =>
    if Plain.absorbs .conj p q then ctx.retain raw p
    else if Plain.absorbs .conj q p then ctx.retain raw q else raw
  | raw@(.bin .iff s p q) =>
    if p == q then ctx.retain raw (.top s)
    else if isBot p then ctx.retain raw (.un .neg s q)
    else if isBot q then ctx.retain raw (.un .neg s p)
    else if p == .top s then ctx.retain raw q
    else if q == .top s then ctx.retain raw p
    else raw
  | raw@(.test .floor a s (.top t)) => if t == a then ctx.retain raw (.top s) else raw
  | raw@(.test .floor a s (.un .neg t p)) =>
    if t == a && ctx.inhabited p then ctx.retain raw (.bot s) else raw
  | raw@(.bind .all s _ (.top t)) => if t == s then ctx.retain raw (.top s) else raw
  | p => p

def elementVar : Pat → Bool
  | .var x => !x.isSet
  | _ => false

/-- Two applications of one injective total head share an element exactly
    where their arguments share one. Only a variable argument is read this
    way, since it is then given its value. -/
def meetArgument (ctx : Context) : Pat → Pat
  | raw@(.test .ceil _ s (.bin .conj _ (.app h [p]) (.app g [q]))) =>
    match (if h == g && (elementVar p || elementVar q) && ctx.injective h && ctx.total h then
        ctx.sig.result? p else none) with
    | some u => ctx.retain raw (.test .ceil u s (.bin .conj u p q))
    | none => raw
  | p => p

/-- An application of a total head has a value exactly where its argument
    has one. -/
def definedArgument (ctx : Context) : Pat → Pat
  | raw@(.test .ceil _ s (.app h [p])) =>
    match (if ctx.total h then ctx.sig.result? p else none) with
    | some u => ctx.retain raw (.test .ceil u s p)
    | none => raw
  | p => p

/-- A negative equality about all arguments also excludes each
    singleton instance. This requires no functionality of the head. -/
def excludedValue (ctx : Context) : Pat → Pat
  | raw@(.cmp .eq a s (.var x) (.app h [p])) =>
    if !x.isSet && x.ty == a && ctx.singleton p &&
        ctx.sig.axioms.any (fun f => match f.body with
          | .un .neg _ (.cmp .eq _ _ (.var u) (.app _ [.var y])) =>
            !u.isSet && !y.isSet && u != y && u.ty == a && ctx.lawTyped y.ty p &&
            ctx.statedAt a (.un .neg a (.cmp .eq a a (.var u) (.app h [.var y])))
          | _ => false) then ctx.retain raw (.bot s) else raw
  | p => p

/-- A closed membership conjunct is unconditional if the premise has a
    witness. Two singleton operands then have the same value. -/
def memberFact (ctx : Context) (p : Pat) (s : KSort) (f : Formula) : Option Pat :=
  match f.body with
  | .bin .imp _ (.cmp .mem _ _ (.var x) a)
      (.bin .conj _ l (.cmp .mem _ _ t q)) =>
    if t == p && !x.isSet && x.ty == s && a.closed && q.closed &&
        ctx.lawTyped s a && ctx.inhabited a && ctx.lawTyped s q && ctx.singleton q &&
        before q p == .lt &&
        ctx.statedAt s (.bin .imp s (.cmp .mem s s (.var x) a)
          (.bin .conj s (l.instantiate fun _ => s) (.cmp .mem s s p q))) then some q else none
  | _ => none

def closedMember (ctx : Context) : Pat → Pat
  | p@(.app h (_::_)) =>
    if ctx.isFunction h && p.closed && ctx.singleton p then
      match ctx.sig.result? p with
      | some s =>
        match ctx.sig.axioms.findSome? (ctx.memberFact p s) with
        | some q => ctx.retain p q
        | none => p
      | none => p
    else p
  | p => p

/-- A hook application equated to a call can supply that call's value.
    Require an actual evaluation to a literal before going backwards. -/
def hookValue (ctx : Context) : Pat → Pat
  | p@(.app h [a@(.dv ..)]) =>
    if ctx.marked h "function" && ctx.info.plain.size ≤ 64 then
      let calls := ctx.info.equations.toList.flatMap fun (_,es) =>
        es.map fun e => Pat.app e.head [a]
      match calls.find? (fun c => ctx.stepsTo c p &&
          match ctx.simplify c with | .dv .. => true | _ => false) with
      | some c => ctx.retain p (ctx.simplify c)
      | none => p
    else p
  | p => p

def atMostTwo (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bind .all _ x (.bind .all _ y (.bind .all _ z _)) =>
      let pair := fun i j => Pat.cmp .eq s s (.var i) (.var j)
      let bound := fun mid => Pat.bind .all s x (.bind .all s y (.bind .all s z
        (.bin .disj s (pair x y) (.bin .disj s mid (pair x z)))))
      x.ty == s && y.ty == s && z.ty == s && !x.isSet && !y.isSet && !z.isSet &&
      x != y && x != z && y != z &&
      (ctx.statedAt s (bound (pair y z)) || ctx.statedAt s (bound (pair z y)))
    | _ => false

def atMostOneSort (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => match f.body with
    | .bind .all _ x (.bind .all _ y (.cmp .eq ..)) =>
      x.ty == s && y.ty == s && !x.isSet && !y.isSet && x != y &&
        ctx.statedAt s (.bind .all s x (.bind .all s y (.cmp .eq s s (.var x) (.var y))))
    | _ => false

def throughBound (ctx : Context) (s : KSort) (p q : Pat) (d : SymbolDecl) :=
  let h := Head.mk d.name (if d.params.isEmpty then [] else [s])
  let t := d.result
  ctx.sig.profile? h == some ([s],t) && ctx.injective h &&
    h.sorts.all (ctx.sig.sortOK []) && ctx.atMostOneSort t &&
    ctx.inhabited (.app h [p]) && ctx.inhabited (.app h [q]) &&
    ctx.lawTyped t (.app h [p]) && ctx.lawTyped t (.app h [q])

def coincide (ctx : Context) (s : KSort) (p q : Pat) :=
  (ctx.atMostTwo s && ctx.nullary.any fun (a,_) =>
    ctx.apart p a && ctx.apart a q && ctx.lawTyped s a && ctx.inhabited a) ||
  ctx.sig.declarations.any (ctx.throughBound s p q)

def quantified (sig : Signature) := sig.sentences.any fun
  | .ax ⟨_,.bind .all ..,_⟩ => true | _ => false

def boundedConstant (ctx : Context) : Pat → Pat
  | p@(.app _ []) =>
    if quantified ctx.sig && ctx.singleton p then
      match ctx.sig.result? p with
      | some s =>
        match ctx.nullary.find? (fun (q,t) => t == s && before q p == .lt &&
          !ctx.apart p q && ctx.singleton q && ctx.lawTyped s q && ctx.coincide s p q) with
        | some (q,_) => ctx.retain p q
        | none => p
      | none => p
    else p
  | p => p

/-- A written sentence equating each element of the sort to one closed
    pattern. -/
def collapseSeed (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq _ _ (.var x) c =>
      x.ty == s && !x.isSet && c.closed && ctx.lawTyped s c &&
        ctx.statedAt s (.cmp .eq s s (.var x) c)
    | _ => false

/-- A written sentence equating two element variables of the sort. -/
def equalSeed (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | .cmp .eq _ _ (.var x) (.var y) =>
      x != y && x.ty == s && y.ty == s && !x.isSet && !y.isSet &&
        ctx.statedAt s (.cmp .eq s s (.var x) (.var y))
    | _ => false

/-- A written sentence that is one application with at most one value:
    it holds only where that value is the whole carrier. -/
def wholeCall (ctx : Context) (s : KSort) : Bool :=
  ctx.sig.axioms.any fun f => match f.body with
    | p@(.app _ ps) =>
      (simpleVars? ps).isSome && ctx.lawTyped s p && ctx.atMostOne p && ctx.statedAt s p
    | _ => false

/-- The unary heads from the sort, an injection along a written edge
    included, each with its result sort. -/
def unaryFrom (ctx : Context) (s : KSort) : List (Head × KSort) :=
  (ctx.sig.declarations.filterMap fun d =>
    if d.params.isEmpty && d.args == [s] then some (Head.mk d.name [], d.result) else none) ++
  (ctx.info.subsorts.filterMap fun e =>
    if e.1 == s then some ((injection e.1 e.2).head, e.2) else none)

/-- The carrier of the sort has at most one element: a sentence bounds
    it, or a one-to-one head with a value at each argument takes it into
    a sort that has at most one. -/
def oneSort (ctx : Context) : Nat → KSort → Bool
  | 0, _ => false
  | n + 1, s =>
    ctx.equalSeed s || ctx.collapseSeed s || ctx.info.oneSorts.contains s || ctx.atMostOneSort s ||
    (ctx.onlyValue? s).any ctx.singleton || ctx.wholeCall s ||
    (ctx.unaryFrom s).any fun (h,t) =>
      ctx.sig.profile? h == some ([s],t) && h.sorts.all (ctx.sig.sortOK []) &&
        ctx.lawTyped t (.app h [.var (holeVar s)]) &&
        ctx.injective h && ctx.total h && ctx.oneSort n t

def collapseFuel : Nat := 4

/-- Some application under the pattern has a value the host computes
    and no term the host can write for it. -/
def unwritten (ctx : Context) : Pat → Bool := Pat.fold fun p xs =>
  xs.any id || match p with
    | .app h ps => ctx.hostSingleton h ps
    | _ => false

/-- A term with exactly one value in a sort of at most one element is
    the element a constant of that sort names. Only a term over a value
    the host cannot write is named anew; a host call keeps its form. -/
def sortValue (ctx : Context) : Pat → Pat
  | p@(.app _ args) =>
    if ctx.info.collapsible then
      match ctx.sig.result? p with
      | some s =>
        if args.any ctx.unwritten && ctx.oneSort collapseFuel s && ctx.singleton p then
          match ctx.nullary.find? (fun (q,t) => t == s && (!args.isEmpty || before q p == .lt) &&
            !ctx.apart p q && !ctx.apart q p && ctx.singleton q && ctx.lawTyped s q) with
          | some (q,_) => ctx.retain p q
          | none => p
        else p
      | none => p
    else p
  | p => p

/-- The sorts the heads of a pattern are applied at. -/
def headSorts : Pat → List KSort := Pat.fold fun p xs =>
  match p with
  | .app h _ => h.sorts ++ xs.flatten
  | _ => xs.flatten

/-- Two instances of one written equality share one side, and their
    other sides are the two patterns. -/
def twins (ctx : Context) (l r : Pat) : Bool :=
  ctx.info.twinned && ctx.sig.axioms.any fun f =>
    match f.body with
    | .cmp .eq .. =>
      (headSorts l).any fun s => (headSorts r).any fun t =>
        match f.body.instantiate (fun _ => s), f.body.instantiate (fun _ => t) with
        | .cmp .eq a j x u, .cmp .eq c k y v =>
          ((x == y && u == l && v == r) || (u == v && x == l && y == r)) &&
            ctx.statedAt s (.cmp .eq a j x u) && ctx.statedAt t (.cmp .eq c k y v)
        | _, _ => false
    | _ => false

/-- Two patterns one written equality equates with one pattern are equal. -/
def twinEquality (ctx : Context) : Pat → Pat
  | raw@(.cmp .eq _ s l r) => if ctx.twins l r then ctx.retain raw (.top s) else raw
  | p => p

/-- The head's application over a value the host cannot write is the
    constant a sentence equates every application of the head with. -/
def fixedCall (ctx : Context) : Pat → Pat
  | p@(.app h [a]) =>
    if ctx.info.collapsible && ctx.unwritten a && ctx.inhabited a then
      match ctx.constantHead? h with
      | some (l,u) => if ctx.sig.result? a == some u then ctx.retain p l else p
      | none => p
    else p
  | p => p

def counterexample (ctx : Context) : Pat → Pat
  | raw@(.test .floor a s p) =>
    if ctx.nullary.any (fun (q,_) => ctx.lawTyped a q && ctx.inhabited q && ctx.apart p q)
    then ctx.retain raw (.bot s) else raw
  | p => p

/-- Accumulate identities in declaration order. A composition of known
    identities requires two lookups, independent of its expansion size. -/
def identityStep (ctx : Context) (s : KSort) (known : Std.HashSet Head) :
    Sentence → Std.HashSet Head
  | .aliasDecl _ (.app h _) _ =>
    if (ctx.info.equations[h.name]?).any fun es => es.any fun e =>
      e.head == h && e.premise.isNone && match e.args with
        | [.var x] => !x.isSet && x.ty == s &&
          (e.rhs == .var x || match e.rhs with
            | .app f [.app g [.var y]] => y == x && known.contains f && known.contains g
            | _ => false)
        | _ => false
    then known.insert h else known
  | _ => known

def contractIdentity (ctx : Context) : Pat → Pat
  | raw@(.app h [p]) =>
    if ctx.info.equations.contains h.name && ctx.sig.sentences.any (fun sent => match sent with
        | .aliasDecl d .. => d.name == h.name | _ => false) then
      match ctx.sig.result? p with
      | some s =>
        if (ctx.sig.sentences.foldl (ctx.identityStep s) {}).contains h && ctx.lawTyped s p
        then ctx.retain raw p else raw
      | none => raw
    else raw
  | p => p

/-- A nonempty result of a strict application certifies its argument.
    No particular element of that argument has to be named. -/
def liveArgument (ctx : Context) (p : Pat) :=
  ctx.info.equations.toList.any fun (_,es) => es.any fun e =>
    e.args == [p] && e.premise.isNone && ctx.inhabited e.rhs

def constantImage (ctx : Context) : Pat → Pat
  | raw@(.app h [p@(.app _ [])]) =>
    match ctx.info.equations[h.name]? with
    | some es =>
      match es.find? (fun e => e.head == h && e.rhs.closed && match e.args, e.premise with
        | [.var x], some (.top _) => !x.isSet && ctx.lawTyped x.ty p &&
          !ctx.singleton p && ctx.liveArgument p
        | _,_ => false) with
      | some e => ctx.retain raw e.rhs
      | none => raw
    | none => raw
  | p => p

end KoreLean.Exec.Context

namespace KoreLean.Exec.Context.GuardPlan

/-- Keep the original probe even for a literal blocker. The sort and
    the readings can make distinct spellings denote the same token. -/
def instantiate (θ : Var → Option Pat) : Pat → Pat
  | .un .neg s (.cmp .mem a t (.var x) (.dv b text)) =>
    .un .neg (s.subst KSort.var) (.cmp .mem (a.subst KSort.var) (t.subst KSort.var)
      ((θ x).getD (.var (x.subst KSort.var))) (.dv (b.subst KSort.var) text))
  | .cmp .mem a t (.var x) (.dv b text) =>
    .cmp .mem (a.subst KSort.var) (t.subst KSort.var)
      ((θ x).getD (.var (x.subst KSort.var))) (.dv (b.subst KSort.var) text)
  | p => p.substTerms θ

theorem instantiate_eq (θ : Var → Option Pat) (p : Pat) :
    instantiate θ p = p.subst KSort.var θ := by
  rw [instantiate.eq_def]
  split <;> first | rfl | exact Pat.substTerms_eq _ _

end KoreLean.Exec.Context.GuardPlan
