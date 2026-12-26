import KoreLean.Builtins.Default
import KoreLean.Rulings.Carrier
import KoreLean.Interpreter.Consistency
import KoreLean.Interpreter.Alternatives
import KoreLean.Rulings.Citations

/-! Whole-text negative P3 evidence beside t840: a clash of values at one
    application, or a written fact with an instance that holds nowhere.
    The citation names are computed apart from the contradiction. -/

namespace KoreLean.Exec

abbrev HostCompiler := Request → Builtin.Host

def contextFor (compile : HostCompiler) (x : Request) : Context :=
  Context.make x (compile x)

namespace Refute

open Rulings (Entry)

structure Finding where
  query : Pat
  why : Conflict.Witness
  deriving Inhabited, Repr, DecidableEq

structure Bounds where
  nodes : Nat := 1024
  schemas : Nat := 48
  terms : Nat := 24
  instances : Nat := 96
  wideTerms : Nat := 48
  wideInstances : Nat := 512
  perLaw : Nat := 32
  lapses : Nat := 96

/-- Every closed application the text writes, whether or not a run reaches it.
    Each enumeration below is all or nothing. A text past a bound gets
    none, so the answer never depends on where a cut falls. -/
def written (x : Request) (b : Bounds := {}) : List Pat :=
  let plan := CellErratum.plan x.signature
  let raw := Conflict.applications x.start ++ (x.signature.axioms.filter plan.retained).flatMap fun f =>
    Conflict.applications f.body
  if (raw.map Pat.nodeCount).sum ≤ b.nodes then
    (Conflict.applications x.start ++ (raw.drop (Conflict.applications x.start).length).filter
      Pat.closed).eraseDups
  else []

private def writtenAxioms (plan : CellErratum.Plan) (fs : List Formula)
    (fuel : Nat) (acc : List Pat) : Option (List Pat) :=
  match fs with
  | [] => some acc.reverse
  | f :: rest =>
    if plan.retained f then
      match Conflict.applicationsWithin f.body fuel with
      | some (left, apps) => writtenAxioms plan rest left (apps.reverseAux acc)
      | none => none
    else writtenAxioms plan rest fuel acc

private theorem fits_subtract {a b fuel : Nat} (first : a ≤ fuel) :
    b ≤ fuel - a ↔ a + b ≤ fuel := by omega

private theorem writtenAxioms_spec (plan : CellErratum.Plan) (fs : List Formula)
    (fuel : Nat) (acc : List Pat) :
    writtenAxioms plan fs fuel acc =
      let apps := (fs.filter plan.retained).flatMap fun f => Conflict.applications f.body
      if (apps.map Pat.nodeCount).sum ≤ fuel then some (acc.reverse ++ apps) else none := by
  induction fs generalizing fuel acc with
  | nil => simp [writtenAxioms]
  | cons f fs ih =>
    by_cases keep : plan.retained f = true
    · simp only [writtenAxioms, keep, ite_true, List.filter_cons_of_pos keep, List.flatMap_cons,
        List.map_append, List.sum_append, Conflict.applicationsWithin_spec]
      by_cases first : ((Conflict.applications f.body).map Pat.nodeCount).sum ≤ fuel
      · simp [first, ih, fits_subtract first, List.reverseAux_eq, List.reverse_append,
          List.append_assoc]
      · simp [first, show ¬ _ + _ ≤ fuel from fun total =>
          first (Nat.le_trans (Nat.le_add_right _ _) total)]
    · simp [writtenAxioms, keep, ih]

private def writtenFast (x : Request) (b : Bounds) : List Pat :=
  match Conflict.applicationsWithin x.start b.nodes with
  | none => []
  | some (left, start) =>
    let sig := x.signature
    match writtenAxioms (CellErratum.plan sig) sig.axioms left [] with
    | none => []
    | some axioms => (start ++ axioms.filter Pat.closed).eraseDups

@[csimp] private theorem written_eq_fast : @written = @writtenFast := by
  funext x b
  simp only [written, writtenFast, Conflict.applicationsWithin_spec, writtenAxioms_spec,
    List.map_append, List.sum_append, List.drop_left, List.reverse_nil, List.nil_append]
  by_cases first : ((Conflict.applications x.start).map Pat.nodeCount).sum ≤ b.nodes
  · simp only [first, ite_true, fits_subtract first]
    split <;> rfl
  · simp [first, show ¬ _ + _ ≤ b.nodes from fun total =>
      first (Nat.le_trans (Nat.le_add_right _ _) total)]

private def queryHash : Pat → UInt64 := Pat.fold fun p children =>
  let seed := match p with
    | .app h _ => hash h
    | .var v => hash v.name
    | .dv s t => mixHash (hash s) (hash t)
    | _ => hash p.ctorIdx
  children.foldl mixHash seed

local instance : Hashable Pat := ⟨queryHash⟩

private def distinctAux : List Pat → Std.HashSet Pat → List Pat → List Pat
  | [], _, acc => acc.reverse
  | p :: ps, seen, acc =>
    let hit := seen.containsThenInsert p
    distinctAux ps hit.2 (if hit.1 then acc else p :: acc)

private theorem distinctAux_eq (ps : List Pat) (seen : Std.HashSet Pat) (acc : List Pat)
    (members : ∀ p, seen.contains p = acc.contains p) :
    distinctAux ps seen acc = List.eraseDupsBy.loop (· == ·) ps acc := by
  induction ps generalizing seen acc with
  | nil => rfl
  | cons p ps ih =>
    simp only [distinctAux, List.eraseDupsBy.loop, List.any_beq,
      Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd, members]
    cases h : acc.contains p with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      apply ih
      intro q
      rw [Std.HashSet.contains_insert, members, BEq.comm, List.contains_cons]
    | true =>
      simp only [ite_true]
      apply ih
      intro q
      rw [Std.HashSet.contains_insert, members, BEq.comm]
      by_cases e : p = q
      · subst q; rw [h]; simp
      · simp [Ne.symm e]

private def distinctQueries (ps : List Pat) := ps.eraseDups

private def distinctQueriesFast (ps : List Pat) :=
  if ps.length ≤ 48 then ps.eraseDups else distinctAux ps {} []

@[csimp] private theorem distinctQueries_eq : @distinctQueries = @distinctQueriesFast := by
  funext ps
  unfold distinctQueriesFast
  split
  · rfl
  · exact (distinctAux_eq ps _ [] (fun _ => by simp)).symm

/-- The applications that assertions write with element variables. -/
def schematic (sig : Signature) : List Pat :=
  let plan := CellErratum.plan sig
  let raw := sig.axioms.flatMap fun f =>
    if asserted f && plan.retained f then
      (Conflict.applications f.body).filter fun p =>
        !p.closed && p.freeVars.all fun v => !v.isSet && v.ty.ground
    else []
  distinctQueries raw

private def assignmentsAux (pool : KSort → List Pat) : List Var → List (List (Var × Pat))
  | [] => [[]]
  | v :: vs =>
    match pool v.ty with
    | [] => []
    | ts =>
      let rest := assignmentsAux pool vs
      ts.flatMap fun t => rest.map fun r => (v, t) :: r

def assignments (pool : KSort → List Pat) (vs : List Var) : List (List (Var × Pat)) :=
  if vs.any fun v => (pool v.ty).isEmpty then []
  else assignmentsAux pool vs

def instances (pool : KSort → List Pat) (p : Pat) : List Pat :=
  (assignments pool p.freeVars.eraseDups).map fun chosen =>
    p.subst KSort.var fun v => (chosen.find? fun pair => pair.1 == v).map Prod.snd

def demand (pool : KSort → List Pat) (p : Pat) : Nat :=
  (p.freeVars.eraseDups.map fun v => (pool v.ty).length).foldl (· * ·) 1

def constants (sig : Signature) : List Pat :=
  sig.declarations.filterMap fun d =>
    if d.args.isEmpty && d.params.isEmpty then some (Pat.app ⟨d.name, []⟩ []) else none

def tokensOf : Pat → List Pat := Pat.fold fun p children =>
  match p with
  | .dv .. => [p]
  | _ => children.flatten

/-- Tokens of the hooked sorts whose carrier the hook fixes. -/
def samples (sig : Signature) : List Pat :=
  sig.sentences.flatMap fun
    | .sortDecl d =>
      if d.params.isEmpty then
        let s := KSort.app d.name []
        if Builtin.hookStrings d.attrs == ["BOOL.Bool"] then [.dv s "true", .dv s "false"]
        else if Builtin.hookStrings d.attrs == ["STRING.String"] then [.dv s ""]
        else if Builtin.hookStrings d.attrs == ["INT.Int"] then
          ["-2", "-1", "0", "1", "2", "3"].map (Pat.dv s)
        else []
      else []
    | _ => []

def tokens (x : Request) : List Pat :=
  (tokensOf x.start ++ (x.signature.axioms.flatMap fun f => tokensOf f.body) ++
    samples x.signature).eraseDups

def expand (sig : Signature) (open_ terms : List Pat) (most room : Nat) : Option (List Pat) :=
  if terms.length ≤ most then
    let pool := fun s => terms.filter fun p => sig.result? p == some s
    if (open_.map (demand pool)).sum ≤ room then
      some ((open_.filter fun p => demand pool p != 0).flatMap (instances pool))
    else none
  else none

/-- Ground instances of the written laws at the text's own closed terms
    and tokens, or at its closed terms alone where the tokens are too many.
    A schema with a variable no term fits has no instance and is not expanded. -/
def instantiateQueries (x : Request) (closed open_ : List Pat) (b : Bounds) : List Pat :=
  if !open_.isEmpty && open_.length ≤ b.schemas then
    let sig := x.signature
    let terms := (closed ++ constants sig).eraseDups
    match expand sig open_ (terms ++ tokens x).eraseDups b.wideTerms b.wideInstances with
    | some found => found
    | none => (expand sig open_ terms b.terms b.instances).getD []
  else []

def instantiated (x : Request) (closed : List Pat) (b : Bounds := {}) : List Pat :=
  instantiateQueries x closed (schematic x.signature) b

def queries (x : Request) : List Pat :=
  let closed := written x
  let open_ := schematic x.signature
  if closed.isEmpty && open_.length > ({} : Bounds).schemas then open_ else
    distinctQueries (closed ++ instantiateQueries x closed open_ {} ++ open_)

private structure QueryPlan where
  sig : Signature
  facts : CellErratum.Plan
  hasFacts : Thunk Bool
  closed : Thunk (List Pat)
  openTerms : Thunk (List Pat)
  instances : Thunk (List Pat)
  atoms : Thunk (List Pat)

private def queryPlan (x : Request) : QueryPlan :=
  let sig := x.signature
  let facts := CellErratum.plan sig
  let closed := Thunk.mk fun _ => written x
  let openTerms := Thunk.mk fun _ => schematic sig
  ⟨sig, facts, .mk fun _ => sig.axioms.any facts.fact, closed, openTerms,
    .mk fun _ => instantiateQueries x closed.get openTerms.get {},
    .mk fun _ => constants sig⟩

private def QueryPlan.queries (q : QueryPlan) : List Pat :=
  let closed := q.closed.get
  let open_ := q.openTerms.get
  if closed.isEmpty && open_.length > ({} : Bounds).schemas then open_ else
    distinctQueries (closed ++ q.instances.get ++ open_)

private theorem queries_eq (x : Request) : queries x = (queryPlan x).queries := rfl

def findings (ctx : Context) (qs : List Pat) : List Finding :=
  qs.filterMap fun p => (Conflict.inspect ctx p).map (Finding.mk p)

/-- A clash at an argument also empties every application around it. -/
def innermost (fs : List Finding) : List Finding :=
  fs.filter fun f => ((Conflict.applications f.query).drop 1).all fun q =>
    !fs.any fun g => g.query == q

def nothing : Pat → Bool
  | .bot _ => true
  | _ => false

def token : Pat → Bool
  | .dv .. => true
  | _ => false

def owiseTie (sig : Signature) (h : Head) : Bool :=
  2 ≤ (sig.axioms.filter fun f => Entry.owise f &&
    (Equation.equation? (fun _ => none) f).any fun e => e.head.name == h.name).length

def hooked (ctx : Context) (h : Head) : Bool :=
  (ctx.info.plain[h.name]?).any fun d => hookForm d.attrs

/-- The entries that state the no model on one route. The names carry
    no proof obligation beyond the entries' own tests. -/
def route (ctx : Context) : Conflict.Witness → List Entry
  | .multiple _ p =>
    if (Conflict.parts p).length > 2 then [.oneResult] else [.writtenFacts]
  | .incompatible call a b =>
    match call with
    | .app h _ =>
      let tie := if owiseTie ctx.sig h then [.severalOwise, .writtenFacts] else [.writtenFacts]
      if nothing a || nothing b then
        let other := if nothing a then b else a
        if other == call then
          if ctx.paired h then
            (if ctx.info.functions.contains h then [.totalFunction, .writtenFacts]
              else [.totalFunction])
          else [.writtenFacts]
        else tie
      else if hooked ctx h && token a && token b then [.hookValues]
      else tie
    | _ => [.writtenFacts]

/-- A written fact at one sort for its parameters and one closed
    one-element term for each of its variables, read at every element
    or at the elements of one more term of its sort. -/
structure Instance where
  law : Formula
  sort : KSort
  chosen : List (Var × Pat)
  meet : Option (KSort × Pat) := none
  deriving Inhabited, Repr, DecidableEq

/-- A sentence quantified over elements holds at each of them. -/
def opened : Pat → Pat
  | .bind .all _ _ p => opened p
  | p => p

def opens (sig : Signature) : Pat → Bool
  | .bind .all _ x p => sig.sortOK [] x.ty && opens sig p
  | _ => true

/-- A term beside each alternative in turn. -/
def spread (s : KSort) (q : Pat) : Pat → Pat
  | .bin .disj t a b => .bin .disj t (spread s q a) (spread s q b)
  | p => .bin .conj s q p

namespace Instance

def assign (i : Instance) (v : Var) : Option Pat :=
  (i.chosen.find? fun pair => pair.1 == v).map Prod.snd

def source (i : Instance) : Pat := i.law.body.instantiate fun _ => i.sort

def schema (i : Instance) : Pat := opened i.source

def ground (i : Instance) : Pat := i.schema.subst KSort.var i.assign

def pattern (i : Instance) : Pat :=
  match i.meet with
  | none => i.ground
  | some (s, q) => spread s q i.ground

def met (ctx : Context) (i : Instance) : Bool :=
  match i.meet with
  | none => true
  | some (s, q) =>
    ctx.inhabited q && P1.patternOK ctx.sig [] q && ctx.sig.result? q == some s &&
      (ctx.sig.result? i.law.body).any fun r => (r.subst fun _ => i.sort) == s

/-- Both peers of a single application agree. This lets an asserted equality
    transport a written exclusion through an intermediate common name. -/
def bridge (ctx : Context) : Pat → Bool
  | .cmp .eq s _ a b =>
    (constants ctx.sig).any fun
      | .app h [] =>
        ctx.sig.result? (.app h []) == some s && P1.patternOK ctx.sig [] (.app h []) &&
        (let peers := Conflict.alternatives ctx h []
         (peers.contains b && peers.any (Conflict.incompatible ctx a)) ||
           (stated ctx s (.cmp .eq s s (.app h []) b) && (constants ctx.sig).any fun r =>
             ctx.sig.result? r == some s && P1.patternOK ctx.sig [] r &&
             stated ctx s (.cmp .eq s s (.app h []) r) && Conflict.incompatible ctx a r))
      | _ => false
  | _ => false

def broken (ctx : Context) : Pat → Bool
  | .cmp .eq _ _ (.bin .disj _ a b) d => ctx.atMostOne d && ctx.inhabited a &&
    ctx.inhabited b && Conflict.disjoint ctx a b
  | .cmp .eq _ _ a b => Conflict.incompatible ctx a b
  | .test .floor s _ p =>
    P1.patternOK ctx.sig [] p && ctx.sig.result? p == some s && voidPattern (ctx.normalize p)
  | _ => false

/-- The instance holds in every model of the text and its normal form
    holds nowhere. Each test is of the instance alone. How the instance
    was found plays no part. -/
def valid (ctx : Context) (i : Instance) : Bool :=
  assertion ctx.sig i.law && P1.patternOK ctx.sig i.law.params i.law.body &&
    ctx.sig.sortOK [] i.sort &&
    (ctx.sig.result? i.law.body).any (fun s => ctx.sig.sortOK [] (s.subst fun _ => i.sort)) &&
    opens ctx.sig i.source && P1.patternOK ctx.sig [] i.schema &&
    i.chosen.all (fun pair => !pair.1.isSet && pair.2.closed && ctx.singleton pair.2 &&
      P1.patternOK ctx.sig [] pair.2 && ctx.sig.result? pair.2 == some pair.1.ty) &&
    i.met ctx && P1.patternOK ctx.sig [] i.pattern && (ctx.sig.result? i.pattern).isSome

def lapses (ctx : Context) (i : Instance) : Bool :=
  i.valid ctx &&
    (broken ctx i.pattern || voidPattern (ctx.normalize i.pattern) ||
      (Rulings.Entry.overloaded i.law.attrs && bridge ctx i.pattern))

end Instance

def disjuncts : Pat → List Pat
  | .bin .disj _ p q => disjuncts p ++ disjuncts q
  | p => [p]

/-- An implication can fail on a proper subset of its result sort.
    Test it at an inhabited instance of its own premise. A predicate
    premise is already uniform across the sort. Constants keep
    this second enumeration bounded even for high-arity clauses. -/
def premiseTests (ctx : Context) (sig : Signature) (t : KSort) (room : Nat)
    (b : Bounds) : List Instance :=
  let atoms := (constants sig).filter ctx.singleton
  let pool := fun s => atoms.filter fun p => sig.result? p == some s
  let plan := CellErratum.plan sig
  let eligible := Thunk.mk fun _ => sig.axioms.filterMap fun f =>
    match f.body with
    | .bin .imp _ _ _ =>
      if plan.fact f then
        let body := f.body.instantiate (fun _ => t)
        let count := demand pool body
        if count != 0 && count ≤ b.perLaw then some (f,body.freeVars.eraseDups,count) else none
      else none
    | _ => none
  if atoms.length ≤ b.terms && (eligible.get.map fun law => law.2.2).sum ≤ room then
    eligible.get.flatMap fun (f,vs,_) => (assignments pool vs).filterMap fun chosen =>
      let i : Instance := ⟨f,t,chosen,none⟩
      match i.ground with
      | .bin .imp s p _ =>
        if predicate p then none else some {i with meet := some (s,ctx.normalize p)}
      | _ => none
  else []

/-- A law past its own bound is left out whole. A sentence of alternatives
    at a fixed sort is also read at each written term of that sort. -/
private def candidatesWith (q : QueryPlan) (ctx : Context) (x : Request) (b : Bounds) : List Instance :=
  let sig := q.sig
  let plan := q.facts
  if !q.hasFacts.get then [] else
  match sig.result? x.start with
  | none => []
  | some t =>
    let closed := (q.closed.get ++ q.atoms.get).eraseDups.filter Pat.closed
    let terms := closed.filter ctx.singleton
    let extra := Thunk.mk fun _ => (tokens x).filter ctx.singleton
    let pool := fun s =>
      let matchesSort := fun p => sig.result? p == some s
      let plain := terms.filter matchesSort
      if plain.isEmpty then extra.get.filter matchesSort else plain
    let laws := Thunk.mk fun _ => sig.axioms.filterMap fun f =>
      if plan.fact f then
        let body := opened (f.body.instantiate fun _ => t)
        let vars := body.freeVars.eraseDups
        let meets : List (KSort × Pat) :=
          match f.params, body, sig.result? f.body with
          | [], .bin .disj .., some s =>
            (closed.filter fun q => ctx.inhabited q && sig.result? q == some s).map fun q =>
              (s, q)
          | _, _, _ => []
        let size := (vars.map fun v => (pool v.ty).length).foldl (· * ·) 1 * (meets.length + 1)
        if size != 0 && size ≤ b.perLaw then some (f, vars, meets, size) else none
      else none
    if terms.length ≤ b.terms && (laws.get.map fun law => law.2.2.2).sum ≤ b.lapses then
      let direct := laws.get.flatMap fun law => (assignments pool law.2.1).flatMap fun chosen =>
        ⟨law.1, t, chosen, none⟩ :: law.2.2.1.map fun m => ⟨law.1, t, chosen, some m⟩
      direct ++ premiseTests ctx sig t (b.lapses - direct.length) b
    else []

def candidates (ctx : Context) (x : Request) (b : Bounds := {}) : List Instance :=
  candidatesWith (queryPlan x) ctx x b

private def collectReached (q : QueryPlan) (ctx : Context) (t : KSort) (b : Bounds)
    (instances : List Pat) : List Instance :=
  let sig := q.sig
  let plan := q.facts
  let closed := q.closed.get
  let plain := (closed ++ q.atoms.get).eraseDups
  let more := instances.filter fun q =>
    q.closed && !plain.contains q && ctx.inhabited q
  let found := sig.axioms.flatMap fun f =>
    match f.params, opened f.body, sig.result? f.body with
    | [], .bin .disj .., some s =>
      if plan.fact f && (opened f.body).freeVars.isEmpty then
        (more.filter fun q => sig.result? q == some s).map fun q =>
          (⟨f, t, [], some (s, q)⟩ : Instance)
      else []
    | _, _, _ => []
  if found.length ≤ b.lapses then found else []

private def collectReachedFast (q : QueryPlan) (ctx : Context) (t : KSort) (b : Bounds)
    (instances : List Pat) : List Instance :=
  if instances.isEmpty then [] else collectReached q ctx t b instances

@[csimp] private theorem collectReached_eq : @collectReached = @collectReachedFast := by
  funext q ctx t b instances
  cases instances with
  | cons => rfl
  | nil =>
    unfold collectReachedFast collectReached
    simp only [List.isEmpty_nil, ite_true, List.filter_nil, List.map_nil, ite_self]
    apply ite_eq_right_iff.mpr
    intro _
    apply List.flatMap_eq_nil_iff.mpr
    intro f _
    split <;> rfl

/-- A closed sentence of alternatives is also read at each instance of an
    application the text writes with variables. -/
private def reachedWith (q : QueryPlan) (ctx : Context) (x : Request) (b : Bounds) : List Instance :=
  let sig := q.sig
  if !q.hasFacts.get then [] else
  match sig.result? x.start with
  | none => []
  | some t =>
    collectReached q ctx t b q.instances.get

def reached (ctx : Context) (x : Request) (b : Bounds := {}) : List Instance :=
  reachedWith (queryPlan x) ctx x b

def copies (ctx : Context) (x : Request) : List Instance :=
  let sig := ctx.sig
  match sig.result? x.start with
  | none => []
  | some t =>
    if sig.axioms.length > 48 then [] else
    let atoms := (constants sig).filter ctx.singleton
    let pool := fun s => atoms.filter fun p => sig.result? p == some s
    sig.axioms.flatMap fun f =>
      if (EquationOrder.lhs? f.body).isSome && duplicate sig f then
        let body := f.body.instantiate fun _ => t
        if demand pool body ≤ 32 then
          (assignments pool body.freeVars.eraseDups).map fun vs => ⟨f,t,vs,none⟩
        else []
      else []

/-- Probe each variable of a homogeneous law at the same token. This is
    linear even for laws too large for a Cartesian product. -/
def diagonal (ctx : Context) (x : Request) : List Instance := Id.run do
  let some t := ctx.sig.result? x.start | return []
  if ctx.sig.axioms.length > 48 then return []
  let terms := samples ctx.sig
  if terms.length > 24 then return []
  return ctx.sig.axioms.flatMap fun f => Id.run do
    let .bin .imp _ (.top _) (.cmp .eq ..) := f.body | return []
    let vs := (f.body.instantiate fun _ => t).freeVars.eraseDups
    if vs.isEmpty then return []
    return terms.filterMap fun p =>
      if vs.all fun v => ctx.sig.result? p == some v.ty then
        some ⟨f,t,vs.map (·,p),none⟩
      else none

/-- Probe equality axioms with singleton casts in the overload family.
    A finite search budget limits discovery only. Replay checks each instance. -/
private def castInstancesWith (q : QueryPlan) (ctx : Context) (x : Request) : List Instance := Id.run do
  let some t := ctx.sig.result? x.start | return []
  let sig := ctx.sig
  if sig.axioms.length > 32 then return []
  let castTerms := if ctx.info.overloads.isEmpty then [] else
    q.instances.get.filter fun
      | p@(.app h _) => ctx.directInjection h && ctx.singleton p
      | _ => false
  if castTerms.isEmpty then return []
  let terms := (constants sig ++ castTerms).eraseDups.filter ctx.singleton
  if terms.length > 16 then return []
  let pool := fun s => terms.filter fun p => sig.result? p == some s
  return sig.axioms.flatMap fun f => Id.run do
    if !factAxiom sig f then return []
    let body := f.body.instantiate fun _ => t
    if !(body matches .cmp .eq ..) then return []
    if demand pool body > 32 then return []
    return (assignments pool body.freeVars.eraseDups).map fun chosen => ⟨f,t,chosen,none⟩

def castInstances (ctx : Context) (x : Request) : List Instance :=
  castInstancesWith (queryPlan x) ctx x

/-- An equality of disjoint images fails already at a sorted valuation.
    No closed singleton spelling of its arguments is needed. -/
def schematicClashes (ctx : Context) (x : Request) : List Instance := Id.run do
  let some t := ctx.sig.result? x.start | return []
  return ctx.sig.axioms.filterMap fun f => match f.body with
    | .cmp .eq _ _ (.app a _) (.app b _) =>
      if ctx.separated a b && factAxiom ctx.sig f then some ⟨f,t,[],none⟩ else none
    | _ => none

def lapses (ctx : Context) (x : Request) : List Instance :=
  let axioms := x.signature.axioms
  (candidates ctx x ++ reached ctx x ++ copies ctx x ++ diagonal ctx x ++ castInstances ctx x ++
    schematicClashes ctx x).filter fun i =>
    (axioms.any fun f => decide (f = i.law)) && i.lapses ctx

private def lapsesWith (q : QueryPlan) (ctx : Context) (x : Request)
    (duplicates : List Instance) : List Instance :=
  let axioms := q.sig.axioms
  (candidatesWith q ctx x {} ++ reachedWith q ctx x {} ++ duplicates ++ diagonal ctx x ++
    castInstancesWith q ctx x ++ schematicClashes ctx x).filter fun i =>
    (axioms.any fun f => decide (f = i.law)) && i.lapses ctx

private theorem lapses_eq (ctx : Context) (x : Request) :
    lapses ctx x = lapsesWith (queryPlan x) ctx x (copies ctx x) := rfl

/-- Of any elements the quantifiers name, two are one or one is a term's. -/
def alternatives : Pat → Bool
  | .bin .disj _ p q => alternatives p && alternatives q
  | .cmp .. => true
  | _ => false

def bounds (i : Instance) : Bool :=
  Entry.universal i.law && alternatives i.schema

/-- Two instances of a universally quantified equation at one left
    hand side. Variables local to its right side need not agree. -/
structure Fork where
  sort : KSort
  pred : KSort
  lhs : Pat
  left : Pat
  right : Pat
  first : Instance
  second : Instance
  deriving Inhabited, Repr, DecidableEq

def Fork.assigns (ctx : Context) (w : Fork) (i : Instance) (p : Pat) : Bool :=
  i.pattern == .bin .imp w.pred (.top w.pred) (.cmp .eq w.sort w.pred w.lhs p) &&
    (ctx.sig.axioms.any fun f => decide (f = i.law)) && i.valid ctx &&
    P1.patternOK ctx.sig [] p && ctx.sig.result? p == some w.sort

def Fork.check (ctx : Context) (w : Fork) : Bool :=
  w.assigns ctx w.first w.left && w.assigns ctx w.second w.right &&
    Conflict.incompatible ctx (ctx.normalize w.left) (ctx.normalize w.right)

private def forkFrom? (ctx : Context) (instances : List Instance) : Option Fork := do
  guard (instances.length ≤ 48)
  instances.findSome? fun i => do
    let .bin .imp t (.top _) (.cmp .eq s _ lhs a) := i.pattern | none
    instances.findSome? fun j => do
      let .bin .imp _ (.top _) (.cmp .eq _ _ other b) := j.pattern | none
      guard (lhs == other && a != b)
      let w := Fork.mk s t lhs a b i j
      guard (w.check ctx)
      return w

def fork? (ctx : Context) (x : Request) : Option Fork :=
  forkFrom? ctx (copies ctx x)

private def enabled (feature : Unit → Bool) (withinLimit : Bool) :=
  feature () && withinLimit

@[inline] private def enabledFast (feature : Unit → Bool) (withinLimit : Bool) :=
  withinLimit && feature ()

@[csimp] private theorem enabled_eq : @enabled = @enabledFast := by
  funext feature withinLimit
  exact Bool.and_comm _ _

/-- A reassociation of four arguments can expose incompatible middle
    arguments of an injective operation even when a triple cannot. -/
private def regroupWith (ctx : Context) (atoms : List Pat) : List Pat := Id.run do
  if !enabled (fun _ => ctx.sig.axioms.any (fun f => bare f.attrs "assoc")) (atoms.length ≤ 16) then
    return []
  return ctx.sig.axioms.flatMap fun f => Id.run do
    let .cmp .eq s _ (.app h [_,_]) _ := f.body | return []
    if !bare f.attrs "assoc" || !ctx.injective h then return []
    let args := atoms.filter (vertex ctx s)
    return args.flatMap fun a => args.flatMap fun b =>
      if Conflict.disjoint ctx a b then
        let pair := Pat.app h [a,b]
        [.app h [pair,pair], .app h [.app h [pair,a],b], .app h [a,.app h [b,pair]]]
      else []

def regroup (ctx : Context) : List Pat := regroupWith ctx (constants ctx.sig)

/-- Instantiate a polymorphic nullary symbol at the unit's sort and
    compare the two unit equations at this instance. -/
def unitInstances (ctx : Context) : List Pat := Id.run do
  let ds := ctx.sig.declarations
  if !enabled (fun _ => ctx.sig.axioms.any Entry.variant) (ds.length ≤ 32) then return []
  return ds.flatMap fun d => Id.run do
    let [n] := d.attrs.filterMap unitForm | return []
    let e := Head.mk n []
    let g := Head.mk d.name []
    if !ctx.injective g then return []
    return ds.flatMap fun u =>
      if u.params.length == 1 && u.args.isEmpty then
        let p := Pat.app ⟨u.name,[d.result]⟩ []
        [Pat.app g [.app e [],p], Pat.app g [p,.app e []]]
      else []

inductive Cause where
  | guarded (w : Guarded)
  | boundImage (w : BoundImage)
  | deadArgument (w : DeadArgument)
  | offDiagonal (w : OffDiagonal)
  | diagonal (w : Diagonal)
  | fiber (w : Fiber)
  | division (w : Division)
  | coincide (w : Coincidence)
  | quantified (w : Quantified)
  | fork (w : Fork)
  | collision (w : Collision)
  | emptyArg (w : EmptyArg)
  | collapse (w : Collapse)
  | temporal (w : Next)
  | cycle (w : Cycle)
  | clash (finding : Finding)
  | lapse (fact : Instance)
  deriving Inhabited, Repr, DecidableEq

def Cause.check (ctx : Context) : Cause → Bool
  | .guarded w => w.check ctx
  | .boundImage w => w.check ctx
  | .deadArgument w => w.check ctx
  | .offDiagonal w => w.check ctx
  | .diagonal w => w.check ctx
  | .fiber w => w.check ctx
  | .division w => w.check ctx
  | .coincide w => w.check ctx
  | .quantified w => w.check ctx
  | .fork w => w.check ctx
  | .collision w => w.check ctx
  | .emptyArg w => w.check ctx
  | .collapse w => w.check ctx
  | .temporal w => w.check ctx
  | .cycle w => w.check ctx
  | .clash f => decide (Conflict.inspect ctx f.query = some f.why)
  | .lapse i => (ctx.sig.axioms.any fun f => decide (f = i.law)) && i.lapses ctx

def Cause.Seen (ctx : Context) (c : Cause) := c.check ctx = true

/-- A convention whose facts a route may rest on. Its entry is named
    where the route is lost once the convention states nothing. -/
inductive Convention where
  | unitLaw
  | algebraicLaws
  | overloadApart
  | constructorApart
  | injectivity
  | injectiveFunction
  | rangeElement
  | parametricVariant
  | setIdempotency
  | totalValue
  deriving Inhabited, Repr, DecidableEq

namespace Convention

def all : List Convention :=
  [.unitLaw, .algebraicLaws, .overloadApart, .constructorApart, .injectivity,
    .injectiveFunction, .rangeElement, .parametricVariant,
    .setIdempotency, .totalValue]

def entry : Convention → Entry
  | .unitLaw => .unitLaw
  | .algebraicLaws => .algebraicLaws
  | .overloadApart => .overloadUncovered
  | .injectivity => .injectiveAlone
  | .injectiveFunction => .injectiveFunction
  | .rangeElement => .rangeElement
  | .constructorApart => .constructorAlone
  | .parametricVariant => .parametricVariant
  | .setIdempotency => .setOverlap
  | .totalValue => .totalFunction

/-- The entry states the no model itself, beside no other. -/
def alone : Convention → Bool
  | .setIdempotency | .totalValue => true
  | _ => false

def isInjectivity : Convention → Bool
  | .injectivity | .injectiveFunction | .rangeElement => true
  | _ => false

/-- The entry's readings part what the convention states. -/
def unsettled : Convention → Bool
  | .overloadApart | .constructorApart => true
  | c => c.isInjectivity

def marks : Convention → List String
  | .unitLaw => ["unit"]
  | .algebraicLaws => ["assoc", "comm", "idem"]
  | .totalValue => ["total"]
  | _ => []

def point : Convention → Option Point
  | .overloadApart => some Point.uncovered
  | .injectivity => some Point.injectivity
  | .injectiveFunction => some Point.injectiveFunction
  | .rangeElement => some Point.rangeElement
  | .constructorApart => some Point.constructorMeaning
  | _ => none

def dropped (c : Convention) (sig : Signature) (f : Formula) : Bool :=
  match c with
  | .parametricVariant => Entry.variant f
  | .setIdempotency => asserted f && bare f.attrs "idem" && !f.body.every fun
    | .app h _ => !sig.declarations.any fun d =>
      d.name == h.name && Builtin.hookStrings d.attrs == ["SET.concat"]
    | _ => true
  | .totalValue => false
  | _ => c.marks.any (bare f.attrs)

def unmarked (c : Convention) (attrs : Attrs) : Attrs :=
  attrs.filter fun p => match c with
    | .unitLaw => (unitForm p).isNone
    | _ => !c.marks.any (bare [p])

def rewritten (x : Request) (edit : Sentence → Option Sentence) : Request :=
  let modules := x.definition.modules.map fun m =>
    { m with sentences := m.sentences.filterMap edit }
  if modules == x.definition.modules then x
  else { x with definition := { x.definition with modules := modules }, writtenCensus := [] }

/-- The request whose text writes no sentence of the convention's law. -/
def unwritten (c : Convention) (x : Request) : Request :=
  let sig := x.signature
  rewritten x fun
    | .ax f => if c.dropped sig f then none else some (.ax f)
    | s => some s

/-- The request whose text and readings state nothing by the convention. -/
def without (c : Convention) (x : Request) : Request :=
  let bare := rewritten (c.unwritten x) fun
    | .symbol d => some (.symbol { d with attrs := c.unmarked d.attrs })
    | s => some s
  match c.point with
  | some p => { bare with readings := x.readings.filter fun r => r.1 != p.key }
  | none => bare

end Convention

/-- A written fact that leaves a total function no value is read by
    the function's own entry. A clash there is already so routed. -/
def Convention.reads : Convention → Cause → Bool
  | .totalValue, .clash _ => false
  | _, _ => true

def reproduces (ctx : Context) : Cause → Bool
  | .clash f => (Conflict.inspect ctx f.query).isSome
  | .lapse i => ctx.sig.axioms.contains i.law && i.lapses ctx
  | r => r.check ctx

/-- The route is lost without the convention, and the convention's own
    law carries it where the text also writes that law. -/
def restsOn (compile : HostCompiler) (x : Request) (r : Cause) (c : Convention) : Bool :=
  c.entry.bears x.signature && c.reads r &&
    (let ctx := contextFor compile (c.without x)
     -- Removing a reading alone leaves t396 (4)'s unconditional law.
     let stripped := if c == .constructorApart then
       { ctx with info := { ctx.info with uncontested := false } } else ctx
     !reproduces stripped r) &&
    (c.marks.isEmpty || !x.signature.axioms.any (c.dropped x.signature) ||
      reproduces (contextFor compile (c.unwritten x)) r)

/-- t396 supplies the same separation under every reading for ordinary
    constants that no equality puts on either side. A clash through
    those constants depends only on the injectivity reading. -/
def unchallenged (sig : Signature) (i : Instance) : Bool := Id.run do
  let .cmp .eq s _ (.var _) (.app h _) := i.law.body | return false
  let constants := sig.declarations.filter fun d =>
    d.result == s && bare d.attrs "constructor"
  let free := fun p => match p with
    | Pat.app g _ => !constants.any (fun d => d.name == g.name)
    | _ => true
  return (sig.declarations.any fun d => d.name == h.name && bare d.attrs "injective") &&
    !constants.isEmpty && constants.all (fun d => d.args.isEmpty && !hasLaw d) &&
    sig.axioms.all fun f =>
      !asserted f || (Exec.writtenFunction? f.body).isSome || f.body.every fun
        | .cmp .eq _ _ a b => free a && free b
        | _ => true

def rests (compile : HostCompiler) (x : Request) (r : Cause) : List Convention :=
  let found := Convention.all.filter (restsOn compile x r)
  let common := found.any Convention.isInjectivity && match r with
    | .lapse i => unchallenged x.signature i
    | _ => false
  if found.contains .overloadApart || common then found.filter (· != .constructorApart) else found

/-- An injection applied at a pair of sorts no sentence writes. -/
def unrelated (ctx : Context) : Pat → Bool
  | .app ⟨"inj", [s, t]⟩ _ => !ctx.info.direct.contains (s, t)
  | _ => false

/-- One route to the no model: the entries that state it and the
    conventions it rests on. -/
structure Route where
  stated : List Entry
  rests : List Convention
  deriving Inhabited


def Route.entries (r : Route) : List Entry :=
  match r.rests.filter Convention.alone with
  | [] => r.stated ++ r.rests.map Convention.entry
  | own => own.map Convention.entry

def castEquality (ctx : Context) (p : Pat) : Bool :=
  !p.every fun
    | .cmp .eq _ _ (.app h _) (.app g _) => !(h == g && ctx.directInjection h)
    | _ => true

def clashRoute (ctx : Context) (f : Finding) (cs : List Convention) : Route := Id.run do
  let base := if unrelated ctx f.query then [.noSubsortPair] else route ctx f.why
  let .app h _ := f.query | return ⟨base, cs⟩
  let .incompatible _ a b := f.why | return ⟨base, cs⟩
  if cs.any Convention.isInjectivity && (a == f.query || b == f.query) then
    if let (.app l _, .app r _) := (a,b) then
      if l == h && r == h then return ⟨[],cs⟩
  if a != f.query && b != f.query && !ctx.isFunction h && !ctx.marked h "constructor" &&
      ctx.sig.axioms.all (fun l => !asserted l || match l.body with
        | .cmp .eq .. => true
        | _ => false) then
    return ⟨base, cs.filter (· != .constructorApart)⟩
  let eqs := ctx.sig.axioms.filterMap fun l =>
    (Equation.equation? (selected ctx.readings) l).filter (·.head == h)
  if (nothing a || nothing b) && eqs.any (fun eq => castEquality ctx eq.rhs) then
    return ⟨.coherence :: base, cs⟩
  if ctx.info.functions.contains h && ctx.marked h "idem" && eqs.any (fun eq => eq.args == [eq.rhs,eq.rhs]) then
    return ⟨.algebraicLaws :: base, cs⟩
  return ⟨base,cs⟩

/-- The cause is lost without t401's scoped productions, read with the
    constructor convention or without it. -/
def scopedCast (compile : HostCompiler) (x : Request) (ctx : Context) (r : Cause) : Bool :=
  let off := fun (ctx : Context) => { ctx with info := { ctx.info with scopedCasts := false } }
  let bare := contextFor compile (Convention.constructorApart.without x)
  !reproduces (off ctx) r || (reproduces bare r && !reproduces (off bare) r)

def Route.scoped (r : Route) : Route :=
  ⟨.castApart :: r.stated.filter (· != .castApart), r.rests.filter (· != .constructorApart)⟩

def trace (compile : HostCompiler) (x : Request) (ctx : Context) (r : Cause) : Route :=
  match r with
  | .guarded _ => ⟨[.connectives,.writtenFacts], []⟩
  | .boundImage _ | .deadArgument _ => ⟨[.writtenFacts], []⟩
  | .offDiagonal _ | .fiber _ => ⟨[.writtenFacts], rests compile x r⟩
  | .diagonal _ => ⟨[.hookValues], []⟩
  | .division _ => ⟨[.totalFunction], []⟩
  | .coincide _ =>
    let cs := rests compile x r
    if cs.contains .parametricVariant then ⟨[.parametricVariant], []⟩
    else ⟨[.writtenFacts], cs⟩
  | .quantified w =>
    let membership := !w.body.every fun | .cmp .mem .. => false | _ => true
    ⟨[.connectives,.writtenFacts] ++ (if membership then [.membership] else []), []⟩
  | .fork _ => ⟨[.writtenFacts], []⟩
  | .collision _ => ⟨[.coherence, .hookAttribute, .writtenFacts], []⟩
  | .emptyArg _ => ⟨[.writtenFacts], []⟩
  | .collapse w =>
    match w.excess with
    | .inverse .. => ⟨[.writtenFacts], []⟩
    | _ => ⟨[.carrierBound], []⟩
  | .temporal w =>
    let facts := if voidPattern (ctx.normalize w.dst) then [Entry.writtenFacts] else []
    let steps := if w.blocked ctx then [Entry.successors,.next] else []
    ⟨facts ++ steps, []⟩
  | .cycle w =>
    let key := if Builtin.domainName? ctx.sig w.sort == some "BOOL.Bool"
      then Entry.hookAttribute else if ctx.wordWidth? w.sort == some 1
        then .wordCarrier else .carrierBound
    let needs := if w.check (contextFor compile (Convention.constructorApart.without x))
      then [] else [Convention.constructorApart]
    ⟨[key], needs⟩
  | .clash f =>
    let route := clashRoute ctx f (rests compile x r)
    if scopedCast compile x ctx r then route.scoped else route
  | .lapse i => Id.run do
    if scopedCast compile x ctx r then return ⟨[.castApart,.writtenFacts],
      (rests compile x r).filter (· != .constructorApart)⟩
    match i.pattern with
    | .bin .imp _ (.top _) (.cmp .eq _ _ (.app h _) (.dv ..)) =>
      if hooked ctx h then return ⟨[.hookValues], []⟩
    | .bin .imp _ (.top _) (.cmp .eq _ _ (.test .ceil _ _ (.app h _)) _) =>
      if hooked ctx h then return ⟨[.hookAttribute,.writtenFacts], []⟩
    | _ => pure ()
    if bounds i then return ⟨[.carrierBound], []⟩
    let cs := rests compile x r
    if let some (_, .app h _) := i.meet then
      if ctx.directInjection h && cs.contains .constructorApart then
        return ⟨[.castApart,.writtenFacts],cs.filter (· != .constructorApart)⟩
      if hooked ctx h then return ⟨[.connectives,.writtenFacts],cs⟩
    return ⟨[.writtenFacts],cs⟩

def Route.dominates (a b : Route) : Bool :=
  let l := a.rests.filter Convention.unsettled
  let r := b.rests.filter Convention.unsettled
  l.all r.contains && !r.all l.contains

private def routesFrom (compile : HostCompiler) (x : Request) (ctx : Context)
    (qs : List Pat) (is : List Instance) (atoms : List Pat) (fork : Thunk (Option Fork)) :
    List (Cause × Route) :=
  let fs := findings ctx qs
  let clashes := fs.map fun f => (Cause.clash f, trace compile x ctx (.clash f))
  let survivors := clashes.filter fun (_,r) => !clashes.any fun (_,s) => s.dominates r
  let inner := innermost (survivors.filterMap fun
    | (.clash f,_) => some f
    | _ => none)
  let minimal := clashes.filter fun
    | (.clash f,_) => inner.contains f
    | _ => false
  let laws := is.filterMap fun i =>
    let route := trace compile x ctx (.lapse i)
    let nested := (Conflict.applications i.pattern).any fun q => fs.any fun f => f.query == q
    if nested && !route.rests.contains .overloadApart && !Entry.overloaded i.law.attrs then none
    else some (Cause.lapse i,route)
  let cycles := (cycle? ctx atoms).toList.map fun w =>
    (Cause.cycle w, trace compile x ctx (.cycle w))
  let extras := (collapse? ctx atoms).toList.map Cause.collapse ++
    (next? ctx).toList.map Cause.temporal ++ (emptyArg? ctx).toList.map Cause.emptyArg
  let all := minimal ++ laws ++ cycles ++ extras.map fun r => (r,trace compile x ctx r)
  let direct := all.filter fun (cause,r) =>
    r.stated.isEmpty && r.rests.length == 1 && r.rests.any Convention.isInjectivity && cause.check ctx
  if !direct.isEmpty && all.all (fun (_,r) => r.rests.any Convention.isInjectivity) then direct
  else if all.isEmpty then
    let other := (collision? ctx qs).map Cause.collision <|> fork.get.map Cause.fork <|>
      ((ctx.sig.result? x.start).bind (Quantified.find? ctx)).map Cause.quantified <|>
      (Guarded.find? ctx).map Cause.guarded <|>
      (BoundImage.find? ctx).map Cause.boundImage <|> (DeadArgument.find? ctx).map Cause.deadArgument <|>
      (OffDiagonal.find? ctx).map Cause.offDiagonal <|>
      (diagonal? ctx qs).map Cause.diagonal <|> (fiber? ctx qs).map Cause.fiber <|>
      (division? ctx qs).map Cause.division <|>
      (coincide? ctx (qs ++ atoms ++ regroupWith ctx atoms) (unitInstances ctx)).map Cause.coincide
    other.toList.map fun w => (w, trace compile x ctx w)
  else all

def routes (compile : HostCompiler) (x : Request) (ctx : Context) : List (Cause × Route) :=
  routesFrom compile x ctx (queries x) (lapses ctx x) (constants ctx.sig) (.mk fun _ => fork? ctx x)

private def routesFast (compile : HostCompiler) (x : Request) (ctx : Context) : List (Cause × Route) :=
  let plan := queryPlan x
  let duplicates := copies ctx x
  routesFrom compile x ctx plan.queries (lapsesWith plan ctx x duplicates)
    (constants ctx.sig) (.mk fun _ => forkFrom? ctx duplicates)

@[csimp] theorem routes_eq_fast : @routes = @routesFast := by
  funext compile x ctx
  rw [routes, queries_eq, lapses_eq]
  rfl

/-- Minimize the unsettled conventions by inclusion. Incomparable
    explanations both contribute citations. Each must replay on its own. -/
def select (ctx : Context) (pool : List (Cause × Route)) : List (Cause × Route) :=
  let checked := pool.filter fun r => r.1.check ctx
  checked.filter fun r => !checked.any fun s => s.2.dominates r.2

def Route.dependencies (r : Route) := r.rests.filter Convention.unsettled

def Minimal (ctx : Context) (pool : List (Cause × Route)) (r : Cause × Route) : Prop :=
  r ∈ pool ∧ r.1.Seen ctx ∧
    ∀ s ∈ pool, s.1.Seen ctx → s.2.dependencies ⊆ r.2.dependencies →
      r.2.dependencies ⊆ s.2.dependencies

theorem selected_iff {ctx : Context} {pool : List (Cause × Route)} {r : Cause × Route} :
    r ∈ select ctx pool ↔ Minimal ctx pool r := by
  have below (l d : List Convention) : l.all d.contains = true ↔ l ⊆ d := by
    simp only [List.all_eq_true,List.contains_iff_mem]
    exact ⟨fun h _ => h _, fun h _ he => h he⟩
  simp only [select,List.mem_filter,Bool.not_eq_true',List.any_eq_false,Route.dominates,
    Bool.and_eq_true,below,Minimal,Cause.Seen,Route.dependencies]
  constructor
  · rintro ⟨⟨mem,ok⟩,none⟩
    refine ⟨mem,ok,fun s hs seen sub => ?_⟩
    apply Classical.byContradiction
    intro missing
    exact none s ⟨hs,seen⟩ ⟨sub, Bool.eq_false_iff.mpr (fun h => missing ((below _ _).mp h))⟩
  · rintro ⟨mem,ok,minimal⟩
    refine ⟨⟨mem,ok⟩,?_⟩
    rintro s ⟨hs,seen⟩ ⟨sub,bad⟩
    exact Bool.false_ne_true (bad.symm.trans ((below _ _).mpr (minimal s hs seen sub)))

def poolWith (compile : HostCompiler) (x : Request) (ctx : Context) : List (Cause × Route) :=
  if unopposed x.signature then
    (cycle? ctx (constants ctx.sig)).toList.map fun w =>
      (Cause.cycle w, trace compile x ctx (.cycle w))
  else routes compile x ctx

def pool (compile : HostCompiler) (x : Request) :=
  poolWith compile x (contextFor compile x)

def Route.citations (r : Route) : List Entry :=
  if r.stated.contains .hookAttribute || r.stated.contains .wordCarrier then r.stated
  else r.entries

def citing (ctx : Context) (es : List Entry) : Option Reasons :=
  if es.all (Entry.bears ctx.sig) then Rulings.reasons? es else none

theorem citing_bears {x : Request} {host : Builtin.Host} {es : List Entry} {ids : Reasons}
    (cited : citing (Context.make x host) es = some ids) :
    ∀ id ∈ ids.entries, Rulings.Bears x id := by
  unfold citing at cited
  split at cited
  next all => exact Rulings.reasons_bear cited all
  · contradiction

end Refute

structure Refutation where
  ids : Reasons
  cause : Refute.Cause
  deriving Inhabited, Repr, DecidableEq

def auditWith (compile : HostCompiler) (x : Request) (ctx : Context) : Option Refutation := do
  let routes := Refute.select ctx (Refute.poolWith compile x ctx)
  let (r,_) :: _ := routes | none
  if r.check ctx then
    (Refute.citing ctx (routes.flatMap (fun c => c.2.citations)).eraseDups).map fun ids => ⟨ids,r⟩
  else none

/-- Plain rules can still mention a finite hook domain. Check only its
    cardinality when there are no written assertions to instantiate. -/
def audit? (compile : HostCompiler) (x : Request) : Option Refutation :=
  auditWith compile x (contextFor compile x)

def refute? (compile : HostCompiler) (x : Request) : Option Refutation :=
  if unopposed x.signature then none else audit? compile x

theorem refute?_unopposed {compile : HostCompiler} {x : Request}
    (h : unopposed x.signature = true) : refute? compile x = none := by
  simp [refute?, h]

theorem refute?_audit {compile : HostCompiler} {x : Request} {r : Refutation}
    (h : refute? compile x = some r) : audit? compile x = some r := by
  unfold refute? at h
  split at h
  · contradiction
  · exact h

theorem audit?_found {compile : HostCompiler} {x : Request} {r : Refutation}
    (h : audit? compile x = some r) :
    r.cause.Seen (Context.make x (compile x)) ∧ ∀ id ∈ r.ids.entries, Rulings.Bears x id := by
  unfold audit? auditWith at h
  dsimp only at h
  split at h
  next =>
    split at h
    next ok =>
      obtain ⟨ids,cited,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨ok,Refute.citing_bears cited⟩
    next => contradiction
  next => contradiction

/-- The reported set is exactly the union of the checked minimal routes
    in this search. In particular, a citation from a discarded route alone
    cannot appear, even when the text bears its attribute. -/
theorem audit?_provenance {compile : HostCompiler} {x : Request} {r : Refutation}
    (h : audit? compile x = some r) (id : String) :
    id ∈ r.ids.entries ↔ ∃ w, Refute.Minimal (Context.make x (compile x)) (Refute.pool compile x) w ∧
      ∃ entry ∈ w.2.citations, entry.id = id := by
  unfold audit? auditWith at h
  dsimp only at h
  split at h
  next =>
    split at h
    next =>
      obtain ⟨ids,cited,rfl⟩ := Option.map_eq_some_iff.mp h
      have names {es : List Rulings.Entry}
          (made : Refute.citing (Context.make x (compile x)) es = some ids) :
          ids.entries = es.map Rulings.Entry.id := by
        unfold Refute.citing at made
        split at made
        next =>
          unfold Rulings.reasons? at made
          split at made
          · contradiction
          next eq => cases Option.some.inj made; exact eq.symm
        next => contradiction
      change id ∈ ids.entries ↔ _
      rw [names cited]
      simp only [List.mem_map,List.mem_eraseDups,List.mem_flatMap,← Refute.selected_iff]
      constructor
      · rintro ⟨e,⟨w,hw,he⟩,eq⟩
        exact ⟨w,hw,e,he,eq⟩
      · rintro ⟨w,hw,e,he,eq⟩
        exact ⟨e,⟨w,hw,he⟩,eq⟩
    next => contradiction
  next => contradiction

theorem refute?_found {compile : HostCompiler} {x : Request} {r : Refutation}
    (h : refute? compile x = some r) :
    r.cause.Seen (Context.make x (compile x)) ∧ ∀ id ∈ r.ids.entries, Rulings.Bears x id :=
  audit?_found (refute?_audit h)

end KoreLean.Exec
