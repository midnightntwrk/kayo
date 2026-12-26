import KoreLean.Rulings.WordRule
import KoreLean.Rulings.Held
import KoreLean.Registry.Snapshot
import KoreLean.Rulings.Unfixed
import KoreLean.Builtins.Default
import KoreLean.Interpreter.Consistency
import KoreLean.Interpreter.Refute
import KoreLean.Interpreter.Ground
import KoreLean.Interpreter.Stationary

namespace KoreLean.Exec

inductive Evidence where
  | graph (rows : Certificate)
  | contradiction (sentence : Formula)
  | clash (cause : Refute.Cause)
  | diagnostic
  | split (witness : Rulings.Split)
  | branch (witness : Rulings.Branch)
  | unfixed (witness : Rulings.Unfixed)
  | held (witness : Rulings.Held)
  | wordRule (witness : Rulings.WordRule)
  | loose (witness : Rulings.Loose)
  | retry (budget : Nat)
  | inadmissible
  deriving Inhabited, Repr

structure Report where
  answer : End
  evidence : Evidence
  deriving Inhabited, Repr

/-- Only validation may refuse a request. A stepper can report a gap or
    an open point, but it cannot supply its own finals or inconsistency. -/
def diagnostic : End → Report
  | .openPoints ids => ⟨.openPoints ids, .diagnostic⟩
  | .unsupported t => ⟨.unsupported t, .diagnostic⟩
  | _ => ⟨.unsupported "unsupported:invariant-off-sort", .diagnostic⟩

def inScope (sig : Signature) (s : KSort) (p : Pat) : Bool :=
  sig.result? p == some s && P1.patternOK sig [] p

/-- Replay may receive arbitrary sources. In particular, it must never
    interpret an ill-sorted row at a different sort from the request. -/
def scopedStep (ctx : Context) (s : KSort) (rules : List Ranked) : Stepper := fun p =>
  if inScope ctx.sig s p then
    match ctx.expandCovered s rules p with
    | .error err => .error err
    | .ok result =>
      if result.finals.all (inScope ctx.sig s) then .ok result
      else .error (.unsupported "unsupported:invariant-off-sort")
  else .error (.unsupported "unsupported:invariant-off-sort")

/-- A t307 conjunct cannot affect this run if both readings specialize
    to bottom on the start and miss every possible successor. Restrict
    this check to a single sort with closed images. The ordinary step
    checker still has to verify the graph for the written request. -/
def inactiveGuards (x : Request) : Bool := Id.run do
  let sig := x.signature
  let some s := sig.result? x.start | return false
  let rules := sig.rules
  unless x.start.closed && rules.all (fun r =>
      r.params.isEmpty && r.ty == s && r.rhs.closed) do return false
  let ctx := Context.make x Builtin.defaultHost
  let misses := fun left =>
    let p := ctx.normalize left
    let (_, domain) := ctx.specialize s p (ctx.matchView p x.start)
    isBot domain && rules.all (fun r => ctx.apart p r.rhs)
  return rules.all fun r =>
    match sig.guard r.writtenLeft with
    | .absent => true
    | .elsewhere => false
    | .conjunct =>
      -- Only discharge an isolated truth test. Other conjuncts could
      -- mask a test whose own truth still depends on the reading.
      let guards := (conjuncts r.writtenLeft).filter predicateCondition
      guards.length == 1 && guards.all sig.atBool &&
        misses r.writtenLeft && misses (meetTrue sig (sig.condition r.writtenLeft))

/-- Rule conventions this evaluator cannot settle from the text.
    A selected reading has no stated meaning away from a requires
    conjunct. Under applied-blocks an ensures does not affect
    applicability, so its written arity matters under the other
    reading of t03 only. -/
def gate (x : Request) : Option End :=
  let sig := x.signature
  let guards := sig.rules.map fun r => sig.guard r.writtenLeft
  if sig.predicateRequires.isNone && guards.any (· != .absent) &&
      !((selected x.readings Point.requires).isNone && inactiveGuards x) then
    if (selected x.readings Point.requires).isNone then
      some (.openPoints { first := Point.requires.entry })
    else some (.unsupported "unsupported:readings-inadmissible")
  else if sig.predicateRequires == some true && guards.contains .elsewhere then
    some (.unsupported "unsupported:connective")
  else if !x.readings.contains (Point.blocking.key, "applied-blocks") &&
      sig.rules.any (fun r => ensuresUnread sig r.rhs) then
    some (.unsupported "unsupported:connective")
  else none

def symbolic (x : Request) (host : Builtin.Host) (s : KSort) : Except End Stepper :=
  let ctx := Context.make x host
  match gate x with
  | some e => .error e
  | none =>
    match schedule ctx.sig s x.readings with
    | .ok rules => .ok (scopedStep ctx s rules)
    | .error err => .error err

def prepare (x : Request) (host : Builtin.Host) : Except End Stepper :=
  let sig := x.signature
  if sig.rules.isEmpty then .ok (stationaryStep x host)
  else
    match sig.result? x.start with
    | none => .error (.unsupported "unsupported:invariant-off-sort")
    | some s =>
      if Ground.supports x s then .ok (Ground.step x)
      else symbolic x host s

private def prepareWith (x : Request) (ctx : Thunk Context) : Except End Stepper :=
  let sig := x.signature
  if sig.rules.isEmpty then .ok (stationaryStepPrepared x ctx)
  else
    match sig.result? x.start with
    | none => .error (.unsupported "unsupported:invariant-off-sort")
    | some s =>
      if Ground.supports x s then .ok (Ground.step x)
      else match gate x with
        | some e => .error e
        | none => match schedule sig s x.readings with
          | .ok rules => .ok (scopedStep ctx.get s rules)
          | .error err => .error err

private theorem prepareWith_eq (x : Request) (host : Builtin.Host) (ctx : Thunk Context)
    (h : ctx.get = Context.make x host) : prepareWith x ctx = prepare x host := by
  unfold prepareWith prepare
  rw [stationaryStepPrepared_eq x host ctx h, h]
  rfl

private def prepareShared (x : Request) (host : Builtin.Host) : Except End Stepper :=
  prepareWith x (.mk fun _ => Context.make x host)

@[csimp] private theorem prepare_eq_shared : @prepare = @prepareShared := by
  funext x host
  exact (prepareWith_eq x host _ rfl).symm

def outputGap : End := .unsupported "unsupported:unbuilt"

/-- Even an exact denotation is not always an admissible answer. This
    includes a stationary request containing a temporal or fixpoint pattern. -/
def summarize (x : Request) : Except End Certificate → Report
  | .ok rows =>
    let fs := outputs rows
    if writable x fs then ⟨.finals fs, .graph rows⟩ else diagnostic outputGap
  | .error e => diagnostic e

def runValid (compile : HostCompiler) (x : Request) (budget : Nat) : Option Report :=
  match inconsistent? x.signature with
  | some f => some ⟨.noModel { first := Rulings.emptyId }, .contradiction f⟩
  | none =>
    match refute? compile x with
    | some r => some ⟨.noModel r.ids, .clash r.cause⟩
    | none =>
      match prepare x (compile x) with
      | .error e => some (diagnostic e)
      | .ok step => (explore step x.start budget).map (summarize x)

structure Preparation (compile : HostCompiler) (x : Request) where
  step : Thunk (Except End Stepper)
  step_eq : step.get = prepare x (compile x)

def preparation (compile : HostCompiler) (x : Request) : Preparation compile x :=
  ⟨Thunk.mk fun _ => prepare x (compile x), rfl⟩

def runValidPrepared {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (budget : Nat) : Option Report :=
  match inconsistent? x.signature with
  | some f => some ⟨.noModel { first := Rulings.emptyId }, .contradiction f⟩
  | none =>
    match refute? compile x with
    | some r => some ⟨.noModel r.ids, .clash r.cause⟩
    | none =>
      match prepared.step.get with
      | .error e => some (diagnostic e)
      | .ok step => (explore step x.start budget).map (summarize x)

theorem runValidPrepared_eq {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (budget : Nat) :
    runValidPrepared prepared budget = runValid compile x budget := by
  simp only [runValidPrepared, runValid, prepared.step_eq]

def run (compile : HostCompiler) (x : Request) (budget : Nat) : Option Report :=
  match P1.refusal x with
  | some id => some ⟨.refused id, .diagnostic⟩
  | none => runValid compile x budget

def evaluator (compile : HostCompiler) : Evaluator :=
  fun x budget => (run compile x budget).map Report.answer

def silent (ctx : Exec.Context) (x : Request) : Bool :=
  ctx.sig.axioms.any fun f =>
    match f.body with
    | .bin .imp _ (.bin .conj _ (.test .ceil _ _ p) _) (.cmp .eq _ _ (.app h _) _) =>
      asserted f && !ctx.inhabited p && p.closed &&
        (Exec.Refute.tokensOf p).any (fun
          | .dv s t => Builtin.domainName? ctx.sig s == some "BOOL.Bool" && t != "true" && t != "false"
          | _ => false) &&
        ctx.sig.rules.any fun r => r.lhs == x.start &&
          (Exec.Conflict.applications r.rhs).any fun
            | .app g _ => g == h
            | _ => false
    | _ => false

private def refineWith (audit : Thunk (Option Refutation)) (x : Request) (r : Report) : Report := Id.run do
  if unopposed x.signature then
    if let some clash := audit.get then
      return ⟨.noModel clash.ids, .clash clash.cause⟩
  return match r.answer with
  | .unsupported _ =>
    match Rulings.Split.find? x with
    | some q => ⟨.undetermined Rulings.splitId, .split q⟩
    | none => match Rulings.Loose.find? x with
      | some q => ⟨.undetermined Rulings.splitId, .loose q⟩
      | none => match Rulings.Branch.find? x with
        | some q => ⟨.undetermined Rulings.splitId, .branch q⟩
        | none => match Rulings.Unfixed.find? x with
          | some q => ⟨.undetermined Rulings.splitId, .unfixed q⟩
          | none => match Rulings.Held.find? x with
            | some q => ⟨.undetermined Rulings.splitId, .held q⟩
            | none => match Rulings.WordRule.find? x with
              | some q => ⟨.undetermined Rulings.splitId, .wordRule q⟩
              | none => r
  | _ => r

def refineEnd (compile : HostCompiler) (x : Request) (r : Report) : Report :=
  refineWith (.mk fun _ => audit? compile x) x r

def retry (compile : HostCompiler) (x : Request) (budget : Nat) (r : Report) : Report :=
  match r.answer, r.evidence with
  | .unsupported t, .diagnostic =>
    let id := if t == "unsupported:unbuilt" && silent (contextFor compile x) x then
      "unsupported:eq-silent" else t
    ⟨.unsupported id, .retry budget⟩
  | .openPoints ids, .diagnostic => ⟨.openPoints ids, .retry budget⟩
  | _, _ => r

/-- Replay can be requested independently of the search strategy. -/
def verify (compile : HostCompiler) (x : Request) (r : Report) : Bool :=
  match P1.refusal x, r.answer, r.evidence with
  | some id, .refused other, .diagnostic => id == other
  | _, .unsupported id, .inadmissible =>
    id == "unsupported:readings-inadmissible" && !Registry.accepts Registry.parameters x.readings
  | none, .undetermined id, .split q => id == Rulings.splitId && q.checks x
  | none, .undetermined id, .branch q => id == Rulings.splitId && q.checks x
  | none, .undetermined id, .unfixed q => id == Rulings.splitId && q.checks x
  | none, .undetermined id, .held q => id == Rulings.splitId && q.checks x
  | none, .undetermined id, .wordRule q => id == Rulings.splitId && q.checks x
  | none, .undetermined id, .loose q => id == Rulings.splitId && q.checks x
  | none, .unsupported _, .retry n | none, .openPoints _, .retry n =>
    (runValid compile x n).any fun observed => (retry compile x n observed).answer == r.answer
  | none, .noModel why, .contradiction f =>
    why.entries == [Rulings.emptyId] && inconsistent? x.signature == some f
  | none, .noModel why, .clash cause => audit? compile x == some ⟨why, cause⟩
  | none, .finals ps, .graph rows =>
    match prepare x (compile x) with
    | .ok step => writable x ps && (check step x.start rows && ps == outputs rows)
    | .error _ => false
  | _, _, _ => false

private def verifyGraph {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (ps : List Pat) (rows : Certificate) : Bool :=
  match P1.refusal x with
  | some _ => false
  | none =>
    match prepared.step.get with
    | .ok step => writable x ps && check step x.start rows
    | .error _ => false

def verifyPrepared {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (r : Report) : Bool :=
  match r.answer, r.evidence with
  | .finals ps, .graph rows => verifyGraph prepared ps rows && ps == outputs rows
  | .unsupported _, .retry n | .openPoints _, .retry n =>
    if (P1.refusal x).isNone then
      (runValidPrepared prepared n).any fun observed => (retry compile x n observed).answer == r.answer
    else false
  | _, _ => verify compile x r

theorem verifyPrepared_eq {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (r : Report) :
    verifyPrepared prepared r = verify compile x r := by
  obtain ⟨a, ev⟩ := r
  cases a <;> cases ev <;> try rfl
  all_goals
    cases h : P1.refusal x <;>
      simp [verifyPrepared, verify, verifyGraph, h, runValidPrepared_eq, prepared.step_eq]
  all_goals split <;> simp [Bool.and_assoc]

/-- A reading of finished finals as another end of the catalogue. -/
abbrev Detector := Request → List Pat → Option End

/-- The search and its evidence stay as they are. Only the end read
    from exact finals changes. -/
def settle (detect : Detector) (x : Request) (r : Report) : Report :=
  match r.answer, r.evidence with
  | .finals fs, .graph rows =>
    match detect x fs with
    | some e => ⟨e, .graph rows⟩
    | none => r
  | _, _ => r

def concludeValid (detect : Detector) (compile : HostCompiler) (x : Request) (budget : Nat) :
    Option Report :=
  (runValid compile x budget).map (settle detect x)

def concludeValidPrepared (detect : Detector) {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (budget : Nat) : Option Report :=
  (runValidPrepared prepared budget).map (settle detect x)

theorem concludeValidPrepared_eq (detect : Detector) {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (budget : Nat) :
    concludeValidPrepared detect prepared budget = concludeValid detect compile x budget := by
  simp only [concludeValidPrepared, concludeValid, runValidPrepared_eq]

def conclude (detect : Detector) (compile : HostCompiler) (x : Request) (budget : Nat) :
    Option Report :=
  (run compile x budget).map (settle detect x)

def judge (detect : Detector) (compile : HostCompiler) : Evaluator :=
  fun x budget => (conclude detect compile x budget).map Report.answer

/-- Replay of a settled report: the finals behind it are verified as
    finals, and the end is read from them again. -/
def confirm (detect : Detector) (compile : HostCompiler) (x : Request) (r : Report) : Bool :=
  match r.answer, r.evidence with
  | .finals fs, .graph rows =>
    let source := outputs rows
    verify compile x ⟨.finals source,.graph rows⟩ &&
      (detect x source).getD (.finals source) == .finals fs
  | e, .graph rows =>
    verify compile x ⟨.finals (outputs rows), .graph rows⟩ && detect x (outputs rows) == some e
  | _, _ => verify compile x r

def confirmPrepared (detect : Detector) {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (r : Report) : Bool :=
  match r.evidence with
  | .graph rows =>
    let source := outputs rows
    verifyGraph prepared source rows &&
      match r.answer with
      | .finals fs => (detect x source).getD (.finals source) == .finals fs
      | e => detect x source == some e
  | _ => verifyPrepared prepared r

theorem confirmPrepared_eq (detect : Detector) {compile : HostCompiler} {x : Request}
    (prepared : Preparation compile x) (r : Report) :
    confirmPrepared detect prepared r = confirm detect compile x r := by
  have graph (rows : Certificate) :
      verifyGraph prepared (outputs rows) rows =
        verify compile x ⟨.finals (outputs rows), .graph rows⟩ := by
    rw [← verifyPrepared_eq prepared]
    simp only [verifyPrepared, beq_self_eq_true, Bool.and_true]
  obtain ⟨a, ev⟩ := r
  cases ev <;> cases a <;> simp only [confirmPrepared, confirm, verifyPrepared_eq, graph]

private def confirmShared (detect : Detector) (compile : HostCompiler) (x : Request) (r : Report) : Bool :=
  confirmPrepared detect (preparation compile x) r

@[csimp] theorem confirm_eq_shared : @confirm = @confirmShared := by
  funext detect compile x r
  exact (confirmPrepared_eq detect (preparation compile x) r).symm

section
open Equation EquationOrder
variable (sig : Signature) (start : Pat)
private abbrev withStart := { sig with writtenStart := some start }
local notation "updated" => withStart sig start

private theorem rules_start : (updated).rules = sig.rules := by
  have post : postSide updated = postSide sig := by
    funext p
    induction p using postSide.induct sig <;> unfold postSide <;>
      first | rfl | assumption | (simp only [*] <;> rfl) | (split <;> grind)
  have meet : meetTrue updated = meetTrue sig := by
    funext p
    induction p using meetTrue.induct sig <;> unfold meetTrue <;>
      first | rfl | (congr 1 <;> assumption) | (split <;> grind)
  unfold Signature.rules
  have eq : ruleOf? updated = ruleOf? sig := by
    funext f
    simp only [ruleOf?, readRequirement, requirement, post, meet]
    rfl
  rw [eq]
  rfl

private theorem prepared_start : prepare? updated = prepare? sig := by
  have mem : memberships updated = memberships sig := by
    funext t xs ys
    induction xs generalizing ys <;> cases ys <;> try rfl
    unfold memberships
    rename_i ih _ _
    rw [ih]
    rfl
  have excl : exclusions? updated = exclusions? sig := by
    funext rs f lhs gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      unfold exclusions?
      rw [ih]
      simp only [blocker?, sharpBlocker?, mem]
      rfl
  funext rs g s
  simp only [prepare?, restrict?, restrictBody?, excl]
  rfl

private theorem reverse_start : reversed updated = reversed sig := by
  funext p
  induction p using reversed.induct <;> unfold reversed <;>
    first | rfl | assumption | (simp only [*] <;> rfl) | (split <;> grind)

private theorem readings_start : readings updated = readings sig := by
  have peelEq : Equation.peel updated = Equation.peel sig := by
    funext p
    have hs : sideOK updated = sideOK sig := rfl
    induction p using Equation.peel.induct sig <;> unfold Equation.peel <;>
      first | rfl | assumption | (simp only [*, ↓reduceIte] <;> rfl) | (split <;> grind)
  funext p
  have rep : representation updated = representation sig := rfl
  have sorts : (updated).sortOK = sig.sortOK := rfl
  induction p using readings.induct sig <;> unfold readings <;>
    first | rfl | (simp only [*, orient, reverse_start, ↓reduceIte] <;> rfl) | (split <;> grind)

private theorem flipped_start : flipped updated = flipped sig := by
  funext p
  simp only [flipped, rules_start]
  rfl

private theorem derived_start : derived updated = derived sig := by
  funext q f
  simp only [derived, derivedBodies, flipped_start, readings_start, reverse_start]
  rfl

private theorem mirror_start : mirrored updated = mirrored sig := by
  funext q f
  simp only [mirrored, readings_start]
  rfl

private theorem index_start : semanticIndex updated = semanticIndex sig := by
  have step : derivedStep updated = derivedStep sig := by
    funext rs g skip s m
    simp only [derivedStep, derived_start]
  funext rs g
  simp only [semanticIndex, reverse_start, flipped_start, prepared_start, step]
  rfl

private theorem overloads_start : buildOverloads updated = buildOverloads sig := by
  have step : overloadStep updated = overloadStep sig := by
    funext q m f
    simp only [overloadStep, derived_start, mirror_start]
  funext rs g
  simp only [buildOverloads, step]
  rfl

private theorem ties_start : tieRules updated = tieRules sig := by
  have norm : Tie.normal updated = Tie.normal sig := by
    funext rules n p
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Tie.normal, ih]; rfl
  have round : Tie.round updated = Tie.round sig := by
    funext rules
    have ins : Tie.insert updated = Tie.insert sig := by
      funext acc e
      simp only [Tie.insert, norm]
      rfl
    simp only [Tie.round, ins]
  have comp : Tie.complete updated = Tie.complete sig := by
    funext n rules
    induction n generalizing rules with
    | zero => rfl
    | succ n ih => simp only [Tie.complete, round, ih]
  funext rs g
  simp only [tieRules, writtenTies, comp, derived_start, mirror_start]
  rfl

/-- Changing the written start leaves the definition facts, including the lazy
    equation, overload and tie tables, unchanged. -/
theorem facts_start (rs : Readings) :
    facts { sig with writtenStart := some start } rs = facts sig rs := by
  change facts updated rs = _
  simp only [facts, index_start, overloads_start, ties_start]
  rfl

end
structure Session (compile : HostCompiler) (x : Request) where
  valid : P1.refusal x = none
  ctx : Thunk Context
  ctx_eq : ctx.get = contextFor compile x
  prepared : Preparation compile x
  audit : Thunk (Option Refutation)
  audit_eq : audit.get = audit? compile x

namespace Session

variable {compile : HostCompiler} {x : Request}

def withContext (compile : HostCompiler) (x : Request) (valid : P1.refusal x = none)
    (ctx : Thunk Context) (eq : ctx.get = Context.make x (compile x)) : Session compile x :=
  { valid, ctx, ctx_eq := eq
    prepared := ⟨.mk fun _ => prepareWith x ctx, prepareWith_eq x _ ctx eq⟩
    audit := .mk fun _ => auditWith compile x ctx.get
    audit_eq := congrArg (auditWith compile x) eq }

def make (compile : HostCompiler) (x : Request) (valid : P1.refusal x = none)
    (host : Builtin.Host) (h : host = compile x) : Session compile x :=
  let ctx := Thunk.mk fun _ => Context.make x host
  have eq : ctx.get = Context.make x (compile x) := by rw [← h]; rfl
  withContext compile x valid ctx eq

def verifyFinals (s : Session compile x) (ps : List Pat) (rows : Certificate) : Bool :=
  match s.prepared.step.get with
  | .ok step => writable x ps && (check step x.start rows && ps == outputs rows)
  | .error _ => false

theorem verifyFinals_eq (s : Session compile x) (ps : List Pat) (rows : Certificate) :
    s.verifyFinals ps rows = verify compile x ⟨.finals ps, .graph rows⟩ := by
  simp only [verifyFinals, verify, s.valid, s.prepared.step_eq]

def run (s : Session compile x) (budget : Nat) : Option Report :=
  match inconsistent? x.signature with
  | some f => some ⟨.noModel { first := Rulings.emptyId }, .contradiction f⟩
  | none =>
    match if unopposed x.signature then none else s.audit.get with
    | some r => some ⟨.noModel r.ids, .clash r.cause⟩
    | none =>
      match s.prepared.step.get with
      | .error e => some (diagnostic e)
      | .ok step => (explore step x.start budget).map (summarize x)

theorem run_eq (s : Session compile x) (budget : Nat) :
    s.run budget = runValid compile x budget := by
  simp only [run, runValid, refute?, s.audit_eq, s.prepared.step_eq]

def retryWith (s : Session compile x) (budget : Nat) (r : Report) : Report :=
  match r.answer, r.evidence with
  | .unsupported t, .diagnostic =>
    let id := if t == "unsupported:unbuilt" && silent s.ctx.get x then
      "unsupported:eq-silent" else t
    ⟨.unsupported id, .retry budget⟩
  | .openPoints ids, .diagnostic => ⟨.openPoints ids, .retry budget⟩
  | _, _ => r

theorem retryWith_eq (s : Session compile x) (budget : Nat) (r : Report) :
    s.retryWith budget r = retry compile x budget r := by
  simp only [retryWith, retry, s.ctx_eq]

def finish (s : Session compile x) (budget : Nat) (r : Report) : Report :=
  s.retryWith budget (if (gate x).isSome then r else refineWith s.audit x r)

theorem finish_eq (s : Session compile x) (budget : Nat) (r : Report) :
    s.finish budget r = retry compile x budget
      (if (gate x).isSome then r else refineEnd compile x r) := by
  simp only [finish, retryWith_eq, refineWith, refineEnd, s.audit_eq]
  rfl

private def finals : Option Report → List Pat
  | some ⟨.finals fs, .graph _⟩ => fs
  | _ => []

private def once (d : Detector) (x : Request) (fs : List Pat)
    (hit : Thunk (Option End)) : Detector :=
  fun _ gs => if gs == fs then hit.get else d x gs

private theorem once_eq (d : Detector) (x : Request) (fs : List Pat) :
    once d x fs (.mk fun _ => d x fs) x = d x := by
  funext gs
  unfold once
  split
  next same => rw [eq_of_beq same]; rfl
  next => rfl

private def replay (s : Session compile x) (d : Detector) (r : Report) : Bool :=
  match r.evidence with
  | .graph rows =>
    let source := outputs rows
    match s.prepared.step.get with
    | .error _ => false
    | .ok step => writable x source && check step x.start rows &&
      match r.answer with
      | .finals fs => (d x source).getD (.finals source) == .finals fs
      | e => d x source == some e
  | .retry n => match r.answer with
    | .unsupported _ | .openPoints _ =>
      (s.run n).any fun observed => (s.retryWith n observed).answer == r.answer
    | _ => false
  | .clash cause => match r.answer with
    | .noModel why => s.audit.get == some ⟨why, cause⟩
    | _ => false
  | ev => match r.answer, ev with
    | .unsupported id, .inadmissible =>
      id == "unsupported:readings-inadmissible" && !Registry.accepts Registry.parameters x.readings
    | .undetermined id, .split q => id == Rulings.splitId && q.checks x
    | .undetermined id, .branch q => id == Rulings.splitId && q.checks x
    | .undetermined id, .unfixed q => id == Rulings.splitId && q.checks x
    | .undetermined id, .held q => id == Rulings.splitId && q.checks x
    | .undetermined id, .wordRule q => id == Rulings.splitId && q.checks x
    | .undetermined id, .loose q => id == Rulings.splitId && q.checks x
    | .noModel why, .contradiction f =>
      why.entries == [Rulings.emptyId] && inconsistent? x.signature == some f
    | _, _ => false

private theorem replay_eq (s : Session compile x) (d e : Detector) (same : d x = e x)
    (r : Report) : s.replay d r = confirm e compile x r := by
  rw [← confirmPrepared_eq e s.prepared]
  obtain ⟨a, ev⟩ := r
  cases ev with
  | graph rows =>
    simp only [replay, confirmPrepared, verifyGraph, s.valid, same]
    cases s.prepared.step.get <;> rfl
  | retry | clash =>
    cases a <;> simp [replay, confirmPrepared, verifyPrepared, verify, s.valid, run_eq,
      retryWith_eq, runValidPrepared_eq, s.audit_eq]
  | _ => cases a <;> simp only [replay, confirmPrepared, verifyPrepared, verify, s.valid]

def search (s : Session compile x) (d : Detector) (budget : Nat) :
    Option Report × (Report → Bool) :=
  let raw := s.run budget
  let fs := finals raw
  let hit := Thunk.mk fun _ => d x fs
  let cached := once d x fs hit
  (raw.map (settle cached x), s.replay cached)

theorem search_eq (s : Session compile x) (d e : Detector) (same : d x = e x) (budget : Nat) :
    s.search d budget = (concludeValid e compile x budget, confirm e compile x) := by
  unfold search concludeValid
  rw [← s.run_eq budget]
  generalize s.run budget = raw
  let fs := finals raw
  let hit := Thunk.mk fun _ => d x fs
  let cached := once d x fs hit
  have sameAt : cached x = e x := (once_eq d x fs).trans same
  have settles : settle cached x = settle e x := by
    funext r
    simp only [settle, sameAt]
  exact Prod.ext (congrArg raw.map settles) (funext (s.replay_eq cached e sameAt))

end Session

end KoreLean.Exec
