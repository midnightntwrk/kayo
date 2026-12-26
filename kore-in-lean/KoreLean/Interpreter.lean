import KoreLean.Rulings.WordRule
import KoreLean.Rulings.Held
import KoreLean.Registry.Snapshot
import KoreLean.Rulings.Unfixed
import KoreLean.Builtins.Default
import KoreLean.Interpreter.Consistency
import KoreLean.Interpreter.Refute
import KoreLean.Interpreter.Ground
import KoreLean.Interpreter.Stationary
import KoreLean.Parser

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

def run (compile : HostCompiler) (x : Request) (budget : Nat) : Option Report :=
  match P1.refusal x with
  | some id => some ⟨.refused id, .diagnostic⟩
  | none => runValid compile x budget

def evaluator (compile : HostCompiler) : Evaluator :=
  fun x budget => (run compile x budget).map Report.answer

def evaluate : Evaluator := evaluator defaultCompiler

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

def refineEnd (compile : HostCompiler) (x : Request) (r : Report) : Report := Id.run do
  if unopposed x.signature then
    if let some clash := audit? compile x then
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

def runText (text root start : String) (r : Readings) (budget : Nat) :
    Except String (Option Report) := do
  let x ← Parser.request text root start r
  return run defaultCompiler x budget

end KoreLean.Exec
