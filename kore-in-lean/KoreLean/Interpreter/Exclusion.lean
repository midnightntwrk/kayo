import KoreLean.Interpreter.EquationOrder
import KoreLean.Schemas.Slots

/-! Materialize a sufficient t12 guard in the object language. An earlier
    equation may choose its own witnesses. Only element variables at a
    common argument position are known to have the same value. Ignoring
    constraints on other positions can only make exclusion harder. -/

namespace KoreLean.EquationOrder

def shared (x : Var) : List Pat → List Pat → Bool
  | p :: ps, q :: qs =>
    (p == .var x && q == .var x) || shared x ps qs
  | _, _ => false

/-- A transposition preserves sort and kind, including under a binder
    that shadows a sibling variable. -/
def exchange (x : Var) (name : String) (y : Var) : Var :=
  { y with name := if y == x then name else if y == { x with name } then x.name else y.name }

mutual
  def exchangePat (x : Var) (name : String) : Pat → Pat
    | .var y => .var (exchange x name y)
    | .bind op s y p => .bind op s (exchange x name y) (exchangePat x name p)
    | .app h ps => .app h (exchangeArgs x name ps)
    | .un op s p => .un op s (exchangePat x name p)
    | .test op a s p => .test op a s (exchangePat x name p)
    | .bin op s p q => .bin op s (exchangePat x name p) (exchangePat x name q)
    | .cmp op a s p q => .cmp op a s (exchangePat x name p) (exchangePat x name q)
    | p => p

  def exchangeArgs (x : Var) (name : String) : List Pat → List Pat
    | [] => []
    | p :: ps => exchangePat x name p :: exchangeArgs x name ps
end

def freshen (sibling : Lhs) (changes : List (Var × String)) : Lhs :=
  changes.foldl (fun l (x, name) => { l with
    premise := exchangePat x name l.premise
    args := exchangeArgs x name l.args }) sibling

/-- Reserve a namespace outside both complete sentences, including unused
    binders and variables occurring only on a right side. -/
def freshStem (keys : List Var) : String :=
  let stem := "VExcl"
  if keys.any (fun x => x.name.startsWith stem) then
    stem ++ String.ofList (List.replicate (keys.foldl (fun n x => max n x.name.length) 0) 'X')
  else stem

def changes (stem : String) (target : List Var) (lhs sibling : Lhs) : List (Var × String) :=
  let read := (sibling.args.flatMap Pat.freeVars ++ sibling.premise.freeVars).eraseDups
  let clashes := read.filter fun x => !shared x lhs.args sibling.args &&
    (target.any (·.name == x.name) || read.any (fun y => y != x && y.name == x.name))
  clashes.zipIdx.map fun (x, i) => (x, stem ++ toString i)

/-- The two predicate sorts will be equal after substitution. All other
    local sorts must be fixed independently of the sort substitution. -/
def independent (t : KSort) (p : Pat) : Bool :=
  p.localSorts.all fun u => u == t || u.ground

def close (t : KSort) (vs : List Var) (p : Pat) : Pat :=
  vs.foldr (fun x body => .bind .ex t x body) p

def locals (lhs sibling : Lhs) : List Var :=
  (sibling.premise.freeVars.filter fun x => !shared x lhs.args sibling.args).eraseDups

/-- Pairs a sibling element variable with the left side's element
    variable written at the same argument position. -/
def aligned : List Pat → List Pat → List (Var × Var)
  | .var u :: ps, .var v :: qs =>
    if v != u && v.ty == u.ty && !u.isSet && !v.isSet then (v, u) :: aligned ps qs
    else aligned ps qs
  | _ :: ps, _ :: qs => aligned ps qs
  | _, _ => []

/-- A link names a premise variable of the sibling. Its left-side
    variable must not be read by the premise nor bound as a local. -/
def links (lhs sibling : Lhs) : List (Var × Var) :=
  let raw := aligned lhs.args sibling.args
  raw.filter fun pair => sibling.premise.freeVars.contains pair.1 &&
    !sibling.premise.freeVars.contains pair.2 && !raw.any (·.1 == pair.2)

def linked (t : KSort) (pairs : List (Var × Var)) (premise : Pat) : Pat :=
  pairs.foldr
    (fun pair body => .bin .conj t (.cmp .eq pair.1.ty t (.var pair.1) (.var pair.2)) body)
    premise

/-- A premise variable aligned with a left-side variable that no direct
    link can name, because the premise reads that name itself. -/
def crossed (lhs sibling : Lhs) : List (Var × Var) :=
  (aligned lhs.args sibling.args).filter fun pair =>
    sibling.premise.freeVars.contains pair.1 && !(links lhs sibling).contains pair

def relayVar (stem : String) (i : Nat) (u : Var) : Var :=
  ⟨stem ++ "Relay" ++ toString i, u.ty, false⟩

/-- Each crossed pair goes through a fresh variable bound outside the
    sibling's locals, so neither name is captured. -/
def relayFrom (stem : String) : Nat → List (Var × Var) → List (Var × Var × Var)
  | _, [] => []
  | i, (v, u) :: rest => (v, relayVar stem i u, u) :: relayFrom stem (i + 1) rest

def relayFresh (lhs sibling : Lhs) (rs : List (Var × Var × Var)) : Bool :=
  decide (rs.map (·.2.1)).Nodup && rs.all fun r =>
    !sibling.premise.freeVars.contains r.2.1 &&
      !(aligned lhs.args sibling.args).any (·.2 == r.2.1)

def relays (stem : String) (lhs sibling : Lhs) : List (Var × Var × Var) :=
  let rs := relayFrom stem 0 (crossed lhs sibling)
  if relayFresh lhs sibling rs then rs else []

def linkedBlocker? (sig : Signature) (stem : String) (params : List String)
    (lhs sibling : Lhs) : Option Pat := do
  guard (sibling.predicate == lhs.predicate)
  guard (sibling.premise.every (independent lhs.predicate))
  guard (sibling.premise.every (P1.nodeOK sig params))
  guard (sibling.premise.freeVars.all fun x => !x.isSet && sig.sortOK [] x.ty)
  let t := lhs.predicate
  let rs := relays stem lhs sibling
  return close t (rs.map (·.2.1)) (linked t (rs.map fun r => (r.2.1, r.2.2))
    (close t (locals lhs sibling) (linked t (links lhs sibling)
      (linked t (rs.map fun r => (r.1, r.2.1)) sibling.premise))))

def conjuncts : Pat → List Pat
  | .bin .conj _ a b => conjuncts a ++ conjuncts b
  | p => [p]

/-- Conjuncts read through the unit operands the compiler writes. -/
def loosely : Pat → List Pat
  | .bin .conj _ a b => loosely a ++ loosely b
  | .bin .disj _ a (.bot _) => loosely a
  | .bin .disj _ (.bot _) a => loosely a
  | p => [p]

def conjAll (t : KSort) : List Pat → Pat
  | [] => .top t
  | [p] => p
  | p :: ps => .bin .conj t p (conjAll t ps)

/-- The term a conjunct gives as the value of the variable. -/
def determiner? (x : Var) : Pat → Option Pat
  | .cmp _ _ _ (.var y) t => if y == x && !t.freeVars.contains x then some t else none
  | .test .ceil _ _ (.bin .conj _ (.var y) t) =>
    if y == x && !t.freeVars.contains x then some t else none
  | _ => none

def reads (vars : List Var) (cs : List Pat) (x : Var) : List Var :=
  match cs.findSome? (determiner? x) with
  | some t => t.freeVars.filter vars.contains
  | none => []

def orderFrom (vars : List Var) (cs : List Pat) : Nat → List Var → List Var → List Var
  | 0, _, acc => acc
  | _, [], acc => acc
  | n + 1, pending, acc =>
    let ready := pending.filter fun x => (reads vars cs x).all fun d => acc.contains d || d == x
    let ready := if ready.isEmpty then pending.take 1 else ready
    orderFrom vars cs n (pending.filter (!ready.contains ·)) (acc ++ ready)

/-- A variable whose value a conjunct gives is bound inside the variables
    that value reads. Any order of the same variables denotes the same. -/
def ordered (vars : List Var) (body : Pat) : List Var :=
  let out := orderFrom vars (loosely body) vars.length vars []
  if vars.all out.contains && out.all vars.contains then out else vars

private def orderLocals (vars : List Var) (body : Pat) : List Var :=
  match vars with
  | [] => []
  | _ =>
    let out := orderFrom vars (loosely body) vars.length vars []
    if vars.all out.contains && out.all vars.contains then out else vars

@[csimp] private theorem ordered_eq_locals : @ordered = @orderLocals := by
  funext vars body
  cases vars <;> rfl

def isVar : Pat → Bool
  | .var _ => true
  | _ => false

/-- The left argument shares a value with the sibling argument at every
    position where the two are not one variable. -/
def memberships (sig : Signature) (t : KSort) : List Pat → List Pat → Option (List Pat)
  | p :: ps, q :: qs => do
    let tests ← memberships sig t ps qs
    if p == q && isVar p then return tests
    else
      let a ← sig.result? q
      guard (a.ground && sig.result? p == some a)
      return .cmp .mem a t p q :: tests
  | [], [] => some []
  | _, _ => none

def wellBound : Pat → Bool
  | .bind b _ x _ => x.isSet == b.fixed
  | _ => true

/-- The sibling applies exactly where its argument patterns meet the left
    arguments and its premise holds, at some values of its own variables. -/
def sharpBlocker? (sig : Signature) (params : List String)
    (lhs sibling : Lhs) : Option Pat := do
  guard (sibling.predicate == lhs.predicate)
  guard (sibling.premise.every (independent lhs.predicate))
  guard (sibling.premise.every (P1.nodeOK sig params))
  guard (sibling.args.all fun q =>
    q.every (independent lhs.predicate) && q.every (P1.nodeOK sig params))
  guard (lhs.args.all (·.every wellBound))
  let t := lhs.predicate
  let tests ← memberships sig t lhs.args sibling.args
  let read := sibling.args.flatMap Pat.freeVars ++ sibling.premise.freeVars
  guard (read.all fun x => !x.isSet && sig.sortOK [] x.ty)
  let vars := (read.filter fun x => !shared x lhs.args sibling.args).eraseDups
  guard ((lhs.args.flatMap Pat.freeVars).all fun x => !vars.contains x)
  let body := conjAll t (tests ++ [sibling.premise])
  return close t (ordered vars body) body

def blocker? (sig : Signature) (f : Formula) (lhs : Lhs) (g : Formula) : Option Pat := do
  let sibling ← lhs? g.body
  let target := Schemas.keys f.body
  let stem := freshStem (target ++ Schemas.keys g.body)
  let other := freshen sibling (changes stem target lhs sibling)
  match sharpBlocker? sig g.params lhs other with
  | some test => some test
  | none => linkedBlocker? sig stem g.params lhs other

/-- Include every potentially earlier sibling, even if its equality
    cannot be indexed or it has a non-executable attribute in order. -/
def exclusions? (sig : Signature) (rs : Readings) (f : Formula) (lhs : Lhs) :
    List Formula → Option Pat
  | [] => some (.top lhs.predicate)
  | g :: gs =>
    let rest := exclusions? sig rs f lhs gs
    if noEarlier rs f g then rest else do
      let test ← blocker? sig f lhs g
      let tail ← rest
      return .bin .conj lhs.predicate (.un .neg lhs.predicate test) tail

private structure Target where
  keys : List Var
  reserved : Bool
  width : Thunk Nat
  wellBound : Thunk Bool
  free : Thunk (List Var)

private def prepareTarget (f : Formula) (lhs : Lhs) : Target :=
  let keys := Schemas.keys f.body
  ⟨keys, keys.any (·.name.startsWith "VExcl"),
    .mk fun _ => keys.foldl (fun n x => max n x.name.length) 0,
    .mk fun _ => lhs.args.all (·.every wellBound),
    .mk fun _ => lhs.args.flatMap Pat.freeVars⟩

private def Target.stem (t : Target) (keys : List Var) : String :=
  if t.reserved || keys.any (·.name.startsWith "VExcl") then
    let width := keys.foldl (fun n x => max n x.name.length) t.width.get
    "VExcl" ++ String.ofList (List.replicate width 'X')
  else "VExcl"

private theorem stem_eq (f : Formula) (lhs : Lhs) (keys : List Var) :
    (prepareTarget f lhs).stem keys = freshStem (Schemas.keys f.body ++ keys) := by
  simp only [List.any_append, Thunk.get, Target.stem, prepareTarget, freshStem, List.foldl_append]
  rfl

private def sharpPrepared? (sig : Signature) (params : List String)
    (target : Target) (lhs sibling : Lhs) : Option Pat := do
  guard (sibling.predicate == lhs.predicate)
  guard (sibling.premise.every (independent lhs.predicate))
  guard (sibling.premise.every (P1.nodeOK sig params))
  guard (sibling.args.all fun q =>
    q.every (independent lhs.predicate) && q.every (P1.nodeOK sig params))
  guard target.wellBound.get
  let t := lhs.predicate
  let tests ← memberships sig t lhs.args sibling.args
  let read := sibling.args.flatMap Pat.freeVars ++ sibling.premise.freeVars
  guard (read.all fun x => !x.isSet && sig.sortOK [] x.ty)
  let vars := (read.filter fun x => !shared x lhs.args sibling.args).eraseDups
  guard (target.free.get.all fun x => !vars.contains x)
  let body := conjAll t (tests ++ [sibling.premise])
  return close t (ordered vars body) body

private def linkedPrepared? (sig : Signature) (stem : String) (params : List String)
    (lhs sibling : Lhs) : Option Pat := do
  guard (sibling.predicate == lhs.predicate)
  guard (sibling.premise.every (independent lhs.predicate))
  guard (sibling.premise.every (P1.nodeOK sig params))
  let vars := sibling.premise.freeVars
  guard (vars.all fun x => !x.isSet && sig.sortOK [] x.ty)
  let t := lhs.predicate
  let pairs := aligned lhs.args sibling.args
  let direct := pairs.filter fun pair => vars.contains pair.1 &&
    !vars.contains pair.2 && !pairs.any (·.1 == pair.2)
  let cross := pairs.filter fun pair => vars.contains pair.1 && !direct.contains pair
  let raw := relayFrom stem 0 cross
  let fresh := decide (raw.map (fun r : Var × Var × Var => r.2.1)).Nodup && raw.all fun r =>
    !vars.contains r.2.1 && !pairs.any (·.2 == r.2.1)
  let rs := if fresh then raw else []
  let localVars := (vars.filter fun x => !shared x lhs.args sibling.args).eraseDups
  return close t (rs.map (·.2.1)) (linked t (rs.map fun r => (r.2.1, r.2.2))
    (close t localVars (linked t direct
      (linked t (rs.map fun r => (r.1, r.2.1)) sibling.premise))))

@[csimp] private theorem linked_eq : @linkedBlocker? = @linkedPrepared? := rfl

private def blockerPrepared? (sig : Signature) (target : Target) (lhs : Lhs)
    (g : Formula) : Option Pat := do
  let sibling ← lhs? g.body
  let stem := target.stem (Schemas.keys g.body)
  let other := freshen sibling (changes stem target.keys lhs sibling)
  match sharpPrepared? sig g.params target lhs other with
  | some test => some test
  | none => linkedBlocker? sig stem g.params lhs other

private theorem blockerPrepared_eq (sig : Signature) (f : Formula) (lhs : Lhs) (g : Formula) :
    blockerPrepared? sig (prepareTarget f lhs) lhs g = blocker? sig f lhs g := by
  simp only [blockerPrepared?, blocker?, stem_eq]
  rfl

private def collectExclusions (sig : Signature) (lhs : Lhs) (skip : Formula → Bool)
    (target : Thunk Target) : List Formula → Option Pat
  | [] => some (.top lhs.predicate)
  | g :: gs =>
    let rest := collectExclusions sig lhs skip target gs
    if skip g then rest else do
      let test ← blockerPrepared? sig target.get lhs g
      let tail ← rest
      return .bin .conj lhs.predicate (.un .neg lhs.predicate test) tail

private def exclusionsFast (sig : Signature) (rs : Readings) (f : Formula) (lhs : Lhs) :=
  collectExclusions sig lhs (noEarlierAt rs f (number? rs f)) (.mk fun _ => prepareTarget f lhs)

@[csimp] theorem exclusions_eq : @exclusions? = @exclusionsFast := by
  funext sig rs f lhs gs
  unfold exclusionsFast
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [exclusions?, collectExclusions, ih]
    simp only [Thunk.get, blockerPrepared_eq]
    rfl

/-- Recheck scope and P1 on the entire strengthened sentence, before
    specializing the result sort. Only the original sentence is ranked.
    The synthetic one is an ordinary logical consequence. -/
def restrictBody? (sig : Signature) (rs : Readings) (groups : Families)
    (params : List String) (attrs : Attrs) : Pat → Option Formula
  | body@(.bin .imp t p q) => do
    let lhs ← lhs? body
    let f : Formula := ⟨params, body, attrs⟩
    let tests ← exclusions? sig rs f lhs (groups.getD lhs.head.name .empty |>.members)
    let out := Pat.bin .imp t (.bin .conj t p tests) q
    guard (P1.patternOK sig params out)
    return ⟨params, out, attrs⟩
  | _ => none

def restrict? (sig : Signature) (rs : Readings) (groups : Families) (f : Formula) :=
  restrictBody? sig rs groups f.params f.attrs f.body

def prepare? (sig : Signature) (rs : Readings) (groups : Families) (s : Sentence) :
    Option Sentence :=
  if usable rs groups s then some s
  else match s with
    | .ax f => (restrict? sig rs groups f).map Sentence.ax
    | _ => none

end KoreLean.EquationOrder
