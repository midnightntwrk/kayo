import KoreLean.Interpreter.Dispatch
import KoreLean.Interpreter.Normalize.GuardPlan
import KoreLean.Rewriting
import KoreLean.Interpreter.Exclusion

namespace KoreLean.Pat

/-- Rewrite each root once, after processing its children. A replacement
    is never traversed again during this pass. -/
def bottomUp (step : Pat → Pat) : Pat → Pat := fold fun p xs =>
  step (match p, xs with
    | .app h _, args => .app h args
    | .un o s _, [q] => .un o s q
    | .bin o s _ _, [q,r] => .bin o s q r
    | .test o t s _, [q] => .test o t s q
    | .cmp o t s _ _, [q,r] => .cmp o t s q r
    | .bind b s x _, [q] => .bind b s x q
    | _, _ => p)

end KoreLean.Pat

namespace KoreLean.Exec

/-- A substitution into a positive equality, with an optional antecedent.
    The result sort variable in a schematic predicate is instantiated at
    the operand sort. No partial function is completed by this index. -/
structure Equation where
  head : Head
  args : List Pat
  rhs : Pat
  premise : Option Pat
  rank : Option Int := none
  deriving Inhabited, Repr

namespace Equation

open Context.GuardPlan

structure Prepared where
  source : Equation
  guardPlan : Thunk (Option Plan)
  exactPlan : guardPlan.get = source.premise.map compile

def prepare (e : Equation) : Prepared :=
  ⟨e, .mk fun _ => e.premise.map compile, rfl⟩

def Prepared.tag (e : Prepared) : Option Dispatch.Key :=
  Dispatch.discriminator e.source.args e.source.premise

structure Family where
  source : List Equation
  buckets : Dispatch.Buckets Prepared
  exactBuckets : buckets = Dispatch.build Prepared.tag (source.map prepare)

def family (es : List Equation) : Family :=
  ⟨es, Dispatch.build Prepared.tag (es.map prepare), rfl⟩

private local instance : DecidableEq Equation := by
  intro a b
  cases a
  cases b
  simp only [mk.injEq]
  infer_instance

def Family.matches (f : Family) (es : List Equation) : Bool :=
  withPtrEq f.source es (fun _ => decide (f.source = es)) (fun h => decide_eq_true h)

theorem Family.matches_eq (f : Family) (es : List Equation) :
    f.matches es = true ↔ f.source = es := decide_eq_true_iff

def headOf? : Pat → Option Head
  | .cmp .eq _ _ (.app h _) _ => some h
  | .bin .imp _ _ (.cmp .eq _ _ (.app h _) _) => some h
  | _ => none

def fromConclusion? (premise : Option Pat) (conclusion : Pat)
    (rank : Option Int := none) : Option Equation := do
  let .cmp .eq a _ (.app h args) rhs := conclusion | none
  guard a.ground
  let σ := fun (_ : String) => a
  let instPat := fun p : Pat => p.instantiate σ
  return ⟨h.subst σ, args.map instPat, instPat rhs, premise.map instPat, rank⟩

/-- The rank is resolved by the consultation the equation order uses, so
    an indexed equation keeps the rank of its preparation. -/
def equation? (q : Priority.Consult) (f : Formula) : Option Equation := do
  guard (asserted f)
  let rank := Priority.resolve q .equation f.attrs
  match f.body with
  | .bin .imp _ cond rhs => fromConclusion? (some cond) rhs rank
  | _ => fromConclusion? none f.body rank

def candidate? (q : Priority.Consult) : Sentence → Option Equation
  | .ax f => equation? q f
  | .aliasDecl d (.app h args) rhs =>
    if d.params.isEmpty then some ⟨h, args, rhs, none, none⟩ else none
  | _ => none

def callable (sig : Signature) (h : Head) : Bool :=
  sig.declarations.any fun d => d.name == h.name && bare d.attrs "function"

def indexedCallable (sig : Signature) (h : Head) : Bool :=
  (sig.named h.name).any fun d => bare d.attrs "function"

@[csimp] theorem callable_eq_indexed : @callable = @indexedCallable := by
  funext sig h
  exact (sig.any_named h.name _).symm

def rewritten (sig : Signature) (h : Head) : Bool :=
  callable sig h || sig.declarations.any fun d => d.name == h.name && hasAttr d.attrs "anywhere"

private def rewrittenFast (sig : Signature) (h : Head) : Bool :=
  (sig.named h.name).any fun d => bare d.attrs "function" || hasAttr d.attrs "anywhere"

@[csimp] theorem rewritten_eq_fast : @rewritten = @rewrittenFast := by
  funext sig h
  rw [rewritten, ← sig.any_named, callable_eq_indexed, indexedCallable, rewrittenFast]
  generalize sig.named h.name = ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.any_cons, ← ih]
    ac_rfl

/-- An equality written with its only call on the right. -/
def reversed (sig : Signature) : Pat → Bool
  | .cmp .eq _ _ (.dv ..) (.app ..) => true
  | .cmp .eq _ _ (.app h _) (.app g _) => !rewritten sig h && rewritten sig g
  | .bin .imp _ _ q => reversed sig q
  | _ => false

/-- Equality is symmetric, so a reversed one is read with its call first. -/
def orient (sig : Signature) (a t : KSort) (l r : Pat) : Pat :=
  if reversed sig (.cmp .eq a t l r) then .cmp .eq a t r l else .cmp .eq a t l r

def marked (sig : Signature) (h : Head) (attr : String) : Bool :=
  sig.declarations.any fun d => d.name == h.name && hasAttr d.attrs attr

private def markedFast (sig : Signature) (h : Head) (attr : String) : Bool :=
  (sig.named h.name).any fun d => hasAttr d.attrs attr

@[csimp] theorem marked_eq_fast : @marked = @markedFast := by
  funext sig h attr
  exact (sig.any_named h.name _).symm

private def plainNode (sig : Signature) : Pat → Bool
  | .app h _ => !rewritten sig h
  | .var x => !x.isSet
  | .dv .. => true
  | _ => false

/-- A term of non-function symbols, element variables and domain values. -/
def plainTerm (sig : Signature) : Pat → Bool := Pat.fold fun p xs => xs.all id && plainNode sig p

private def ctorNode (sig : Signature) : Pat → Bool
  | .app h ps => marked sig h "constructor" || (marked sig h "sortInjection" && ps.length == 1)
  | .var _ => true
  | .dv .. => true
  | _ => false

/-- Built only from constructors, injections and domain values. -/
def ctorOnly (sig : Signature) : Pat → Bool := Pat.fold fun p xs => xs.all id && ctorNode sig p

private def plainTermFast (sig : Signature) : Pat → Bool := Pat.every (plainNode sig)
private def ctorOnlyFast (sig : Signature) : Pat → Bool := Pat.every (ctorNode sig)

@[csimp] theorem plainTerm_eq_fast : @plainTerm = @plainTermFast := by
  funext sig
  simp only [plainTerm, plainTermFast, Pat.every, Bool.and_comm (plainNode sig _)]

@[csimp] theorem ctorOnly_eq_fast : @ctorOnly = @ctorOnlyFast := by
  funext sig
  simp only [ctorOnly, ctorOnlyFast, Pat.every, Bool.and_comm (ctorNode sig _)]

def sideNodes : Pat → Nat := Pat.fold fun _ ns => ns.sum + 1

/-- Constructor-built before other, then fewer nodes; a tie holds neither.
    `some true` takes the left side as the value. -/
def representBy (cl cr : Bool) (m n : Nat) : Option Bool :=
  if !cl && cr then some false
  else if cl && !cr then some true
  else if n < m then some false
  else if m < n then some true
  else none

/-- The side a written equality of plain terms is held toward. A value
    must not write a variable its match leaves unbound. -/
def represent (sig : Signature) (l r : Pat) : Option Bool :=
  let vl := l.freeVars
  let vr := r.freeVars
  let written := vr.all vl.contains
  let mirror := vl.all vr.contains
  if written && mirror then representBy (ctorOnly sig l) (ctorOnly sig r) (sideNodes l) (sideNodes r)
  else if written then some false
  else if mirror then some true
  else none

def sides? : Pat → Option (Pat × Pat)
  | .cmp .eq _ _ l@(.app ..) r@(.app ..) => some (l, r)
  | .bin .imp _ _ (.cmp .eq _ _ l@(.app ..) r@(.app ..)) => some (l, r)
  | _ => none

/-- The variable a premise `X = C` gives one value, C not naming X. -/
def premiseVar? : Pat → Option Var
  | .cmp .eq _ _ (.var x) c => if !x.isSet && !c.freeVars.contains x then some x else none
  | .cmp .eq _ _ c (.var x) => if !x.isSet && !c.freeVars.contains x then some x else none
  | _ => none

def bindsArgument (x : Var) : Pat → Bool
  | .app _ ps => ps.contains (.var x)
  | _ => false

/-- Under a premise the equality is held at the side whose arguments the
    premise binds, by the representative where both do. -/
def representation (sig : Signature) (p : Pat) : Option (Option Bool) := do
  let (l, r) ← sides? p
  guard (plainTerm sig l && plainTerm sig r)
  match p with
  | .bin .imp _ (.top _) _ | .cmp .. => return represent sig l r
  | .bin .imp _ c _ =>
    let x ← premiseVar? c
    match bindsArgument x l, bindsArgument x r with
    | true, false => return some false
    | false, true => return some true
    | true, true => return represent sig l r
    | false, false => none
  | _ => none

/-- Held from the right side instead. -/
def flipped (sig : Signature) (p : Pat) : Bool :=
  match p with
  | .cmp .eq _ _ l@(.app _ (_::_)) r@(.app _ []) =>
    if plainTerm sig l && plainTerm sig r && l.closed && sig.rules.any (·.lhs == l)
    then true else representation sig p == some (some true)
  | _ => representation sig p == some (some true)

def sameHead : Option (Pat × Pat) → Bool
  | some (.app h _, .app g _) => h == g
  | _ => false

/-- Held by neither side. A tie under one head, a permutation law, stays
    as written. -/
def unheld (sig : Signature) (p : Pat) : Bool :=
  representation sig p == some none && !sameHead (sides? p)

def swapEq : Pat → Pat
  | .cmp .eq a t l r => .cmp .eq a t r l
  | .bin .imp s c q => .bin .imp s c (swapEq q)
  | p => p

/-- A side of a ground sort, typed without sort variables. -/
def sideOK (sig : Signature) (s : KSort) (p : Pat) : Bool :=
  s.ground && sig.result? p == some s && P1.patternOK sig [] p

/-- A side under `\implies(\top, _)`, met with `\top` or joined with `\bottom`
    denotes the side itself in a sorted model. -/
def peel (sig : Signature) : Pat → Pat
  | .bin .imp s (.top t) p => if t == s && sideOK sig s p then peel sig p else .bin .imp s (.top t) p
  | .bin .conj s p (.top t) => if t == s && sideOK sig s p then peel sig p else .bin .conj s p (.top t)
  | .bin .conj s (.top t) p => if t == s && sideOK sig s p then peel sig p else .bin .conj s (.top t) p
  | .bin .disj _ p (.bot _) => peel sig p
  | .bin .disj _ (.bot _) p => peel sig p
  | p => p

/-- `\bottom`, or a union of such. -/
def emptyUnion : Pat → Bool
  | .bot _ => true
  | .bin .disj _ a b => emptyUnion a && emptyUnion b
  | _ => false

/-- Consequences of a sentence at each valuation. A universal element
    binder of a fixed sort is read at the variable's own value, a
    conjunction yields each operand, and nested premises are joined. -/
def readings (sig : Signature) : Pat → List Pat
  | .bind .all _ x p =>
    if !x.isSet && x.ty.ground && sig.sortOK [] x.ty then readings sig p else []
  | .bin .conj _ a b => readings sig a ++ readings sig b
  | .bin .disj _ a b =>
    if emptyUnion b then readings sig a else if emptyUnion a then readings sig b else []
  | .bin .imp s c q =>
    match representation sig (.bin .imp s c q) with
    | some (some true) => [swapEq (.bin .imp s c q)]
    | some (some false) => [.bin .imp s c q]
    | some none => []
    | none => (readings sig q).map fun r =>
      match r with
      | .bin .imp _ d e => .bin .imp s (.bin .conj s c d) e
      | e => .bin .imp s c e
  | .cmp .eq a t l r => [orient sig a t (peel sig l) (peel sig r)]
  | _ => []

/-- A sentence that is no equation as written can still entail one. Each
    reading is checked as a sentence of the same parameters and result. -/
def derivedBodies (sig : Signature) (q : Priority.Consult) (f : Formula) : List Pat :=
  if !asserted f then []
  else if flipped sig f.body then [swapEq f.body]
  else if (equation? q f).isSome && !reversed sig f.body then []
  else readings sig f.body

private def eqShape : Pat → Bool
  | .cmp .eq a _ (.app ..) _ => a.ground
  | _ => false

private theorem shape_iff (p : Option Pat) (c : Pat) (r : Option Int) :
    (fromConclusion? p c r).isSome = eqShape c := by
  unfold fromConclusion?
  split
  · rename_i a t h ps rhs
    cases hg : a.ground <;> simp [guard, eqShape, hg]
  · unfold eqShape
    split <;> grind

private def present : Pat → Bool
  | .bin .imp _ _ q => eqShape q
  | b => eqShape b

private theorem isSome_eq (q : Priority.Consult) (f : Formula) :
    (equation? q f).isSome = (asserted f && present f.body) := by
  unfold equation? present
  cases a : asserted f <;> simp [guard]
  split <;> simp only [shape_iff] <;> split <;> grind

private def bodiesFast (sig : Signature) (_q : Priority.Consult) (f : Formula) : List Pat :=
  if !asserted f then []
  else if flipped sig f.body then [swapEq f.body]
  else if present f.body && !reversed sig f.body then []
  else readings sig f.body

@[csimp] theorem bodies_eq : @derivedBodies = @bodiesFast := by
  funext sig q f
  cases h : asserted f <;> simp [derivedBodies, bodiesFast, isSome_eq, h]

/-- A held equation's key, read from its own right side: variables covered
    by the left side first, then built only from constructors, then fewer
    nodes. -/
def heldKey (sig : Signature) (e : Equation) : Nat × Nat × Nat :=
  let vl := (Pat.app e.head e.args).freeVars
  (if e.rhs.freeVars.all vl.contains then 0 else 1, if ctorOnly sig e.rhs then 0 else 1,
    sideNodes e.rhs)

def keyLe (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

/-- The value `v` is the representative over `w`. -/
def better (sig : Signature) (v w : Pat) : Bool :=
  (ctorOnly sig v && !ctorOnly sig w) ||
    (ctorOnly sig v == ctorOnly sig w && sideNodes v < sideNodes w)

inductive Selection (α : Type) where
  | NoMatch
  | Unique (value : α)
  | Conflict
  deriving Inhabited, Repr, BEq, DecidableEq

abbrev Winning (β : Type) := Option (β × Option Int × Bool)

def bottomHit? {β : Type} (key : β → Pat) (v : β) : Bool :=
  key v matches .bot _

def finish {β : Type} : Winning β → Selection β
  | none => .NoMatch
  | some (v, _, conflict) => if conflict then .Conflict else .Unique v

def record {β : Type} (key : β → Pat) (rank : Option Int) (v : β) : Winning β → Winning β
  | none => some (v, rank, false)
  | some (prev, r, conflict) => some (prev, r, conflict || key v != key prev)

def uniqueMatch {α β : Type} (key : β → Pat) (rankOf : α → Option Int)
    (xs : List α) (f : α → Option β) : Selection β :=
  go xs none
where
  go : List α → Winning β → Selection β
    | [], acc => finish acc
    | x :: rest, acc =>
      if acc.any (fun a => rankOf x != a.2.1) then go rest acc
      else match f x with
        | none => go rest acc
        | some v => if bottomHit? key v then .Unique v
          else go rest (record key (rankOf x) v acc)

def heldChoice (sig : Signature) (hits : List ((Nat × Nat × Nat) × Pat)) : Selection Pat :=
  match hits.head? with
  | none => .NoMatch
  | some first =>
    let best := hits.foldl (fun m h => if keyLe h.1 m then h.1 else m) first.1
    let vals := ((hits.filter fun h => h.1 == best).map Prod.snd).eraseDups
    match vals.find? (fun v => vals.all fun w => w == v || better sig v w) with
    | some v => .Unique v
    | none => .Conflict

def derived (sig : Signature) (q : Priority.Consult) (f : Formula) : List Equation :=
  (derivedBodies sig q f).filterMap fun b =>
    if sig.result? b == sig.result? f.body && P1.patternOK sig f.params b then
      equation? q ⟨f.params, b, f.attrs⟩
    else none

/-- The same readings with each equality stated from its other side. -/
def mirrored (sig : Signature) (q : Priority.Consult) (f : Formula) : List Equation :=
  if !asserted f then []
  else (f.body :: readings sig f.body).filterMap fun b =>
    let b := swapEq b
    if sig.result? b == sig.result? f.body && P1.patternOK sig f.params b then
      equation? q ⟨f.params, b, f.attrs⟩
    else none

/-- These heads have their own dispatch conditions. Ordered equations
    are handled separately by the family check below. -/
private def excluded? : Sentence → Option String
  | .ax f => do
    guard (hasOverload f.conventions || hasAttr f.attrs "anywhere")
    return (← headOf? f.body).name
  | _ => none

abbrev Index := Std.HashMap String (List Equation)

def insertEquation (skip : Std.HashSet String) (eqn : Equation) (m : Index) : Index :=
  let key := eqn.head.name
  if skip.contains key then m else m.insert key (eqn :: m.getD key [])

def indexStep (q : Priority.Consult) (skip : Std.HashSet String) (sentence : Sentence)
    (m : Index) : Index :=
  match candidate? q sentence with
  | none => m
  | some eqn =>
    let key := eqn.head.name
    if skip.contains key then m else m.insert key (eqn :: m.getD key [])

/-- Derived equations come after every written one of the same head. -/
def derivedStep (sig : Signature) (rs : Readings) (groups : EquationOrder.Families)
    (skip : Std.HashSet String) (sentence : Sentence) (m : Index) : Index :=
  match sentence with
  | .ax f =>
    if EquationOrder.usable rs groups sentence &&
        !hasOverload f.conventions then
      (derived sig (selected rs) f).foldr (insertEquation skip) m
    else m
  | _ => m

def buildIndex (sig : Signature) (rs : Readings) (groups : EquationOrder.Families) : Index :=
  let skip := (sig.sentences.filterMap excluded?).foldl
    (fun (set : Std.HashSet String) n => set.insert n) {}
  (sig.sentences.filterMap (EquationOrder.prepare? sig rs groups)).foldr
    (indexStep (selected rs) skip) {}

def index (sig : Signature) (rs : Readings) : Index :=
  buildIndex sig rs (EquationOrder.families sig)

end Equation

namespace Tie

/-- A closed term built from applications alone. -/
def term (p : Pat) : Bool := p.every fun
  | .app .. => true
  | _ => false

/-- No condition, or the whole sort. -/
def plain : Option Pat → Bool
  | none => true
  | some (.top _) => true
  | _ => false

/-- A written equality of two such terms, under no condition. -/
def sides? (e : Equation) : Option (Pat × Pat) :=
  if plain e.premise && term (.app e.head e.args) && term e.rhs then
    some (.app e.head e.args, e.rhs)
  else none

/-- A replacement is kept where it has the sort of the original and no
    variable of its own. -/
def keep (sig : Signature) (original replacement : Pat) : Pat :=
  if sig.result? replacement == sig.result? original &&
      replacement.every (P1.nodeOK sig []) &&
      replacement.freeVars.all original.freeVars.contains then replacement
  else original

def root (sig : Signature) (rules : List (Pat × Pat)) (p : Pat) : Pat :=
  match rules.find? (fun e => e.1 == p) with
  | some e => keep sig p e.2
  | none => p

/-- Rewrite by the rules until a pass changes nothing. -/
def normal (sig : Signature) (rules : List (Pat × Pat)) : Nat → Pat → Pat
  | 0, p => p
  | n + 1, p =>
    let q := p.bottomUp (root sig rules)
    if q == p then p else normal sig rules n q

/-- Symbols other than constructors and injections, then all nodes. -/
def weight (sig : Signature) (p : Pat) : Nat × Nat :=
  (p.fold (fun q ns => ns.sum + match q with
    | .app h _ =>
      if Equation.marked sig h "constructor" || Equation.marked sig h "sortInjection" then 0 else 1
    | _ => 1), Equation.sideNodes p)

/-- The value of an equality is its lighter side. Sides of one weight are
    told apart by their printed form. -/
def lighter (sig : Signature) (a b : Pat) : Bool :=
  let wa := weight sig a
  let wb := weight sig b
  wa.1 < wb.1 || (wa.1 == wb.1 &&
    (wa.2 < wb.2 || (wa.2 == wb.2 && decide (reprStr a < reprStr b))))

def orient (sig : Signature) (e : Pat × Pat) : Pat × Pat :=
  if lighter sig e.1 e.2 then (e.2, e.1) else e

/-- Both sides are first rewritten by the rules already taken. -/
def insert (sig : Signature) (acc : List (Pat × Pat)) (e : Pat × Pat) : List (Pat × Pat) :=
  let next := orient sig (normal sig acc (acc.length + 8) e.1, normal sig acc (acc.length + 8) e.2)
  if next.1 == next.2 || acc.contains next then acc else acc ++ [next]

/-- Smaller left sides enter first, so a larger one is rewritten inside. -/
def round (sig : Signature) (rules : List (Pat × Pat)) : List (Pat × Pat) :=
  (rules.mergeSort fun a b => Equation.sideNodes a.1 ≤ Equation.sideNodes b.1).foldl (insert sig) []

def complete (sig : Signature) : Nat → List (Pat × Pat) → List (Pat × Pat)
  | 0, rules => rules
  | n + 1, rules =>
    let next := round sig rules
    if next == rules then rules else complete sig n next

end Tie

abbrev Bindings := List (Var × Pat)

mutual
  /-- Match the written application syntactically. Even a non-injective head
      is congruent on identical arguments. A variable may stand for a singleton
      only, and each repeated occurrence must have exactly the same syntax. -/
  def matchEquation (one : Pat → Bool) (env : Bindings) : Pat → Pat → Option Bindings
    | .var x, v => do
      guard (!x.isSet && one v && v.closed)
      match env.lookup x with
      | some old => if old == v then some env else none
      | none => some ((x,v) :: env)
    | .app f xs, .app g ys =>
      if f == g then matchEquationArgs one env xs ys else none
    | p, q => if p == q && p.closed then some env else none

  def matchEquationArgs (one : Pat → Bool) (env : Bindings) : List Pat → List Pat → Option Bindings
    | [], [] => some env
    | p :: ps, q :: qs => do
      let env' ← matchEquation one env p q
      matchEquationArgs one env' ps qs
    | _, _ => none
end

mutual
  /-- A premise hint may write a conjunction where the left side of an
      equation cannot. Both conjuncts must match the same value. The
      result only proposes bindings, and the premise is checked afterwards. -/
  def matchHint (one : Pat → Bool) (env : Bindings) : Pat → Pat → Option Bindings
    | .bin .conj _ p q, v => do
      let env' ← matchHint one env p v
      matchHint one env' q v
    | .app f xs, .app g ys =>
      if f == g then matchHintArgs one env xs ys else none
    | p, q => matchEquation one env p q

  def matchHintArgs (one : Pat → Bool) (env : Bindings) : List Pat → List Pat → Option Bindings
    | [], [] => some env
    | p :: ps, q :: qs => do
      let env' ← matchHint one env p q
      matchHintArgs one env' ps qs
    | _, _ => none
end

end KoreLean.Exec
