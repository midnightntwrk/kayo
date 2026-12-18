import KoreLean.SelfHost.Answer
import KoreLean.SelfHost.Written
import KoreLean.Console
import KoreLean.Agreement

open KoreLean KoreLean.SelfHost
open Lean (Json toJson)

namespace Compare

def defaults := Registry.Mode.fixed.expand Registry.parameters []

structure Program where
  d : Definition
  sig : Signature
  facts : Exec.Facts
  cache : Builtin.Equality.Cache
  schedule : Except End (List Exec.Ranked)

def load (text : String) : Except String Program := do
  let views ← Parser.Surface.definitionViews text
  if (Parser.Surface.checkDefinition views.written).isSome then throw "invalid KORE-NATIVE surface"
  let d ← views.normalized
  if let some id := Parser.Surface.beforeStart views.written d "KORE-NATIVE" then throw id
  let sig := Signature.ofModule d "KORE-NATIVE"
  let top := ty "GeneratedTopCell"
  unless sig.profile? ⟨"LblinitGeneratedTopCell",[]⟩ == some ([ty "Map"],top) do
    throw "expected KORE-NATIVE initializer"
  let some (cells,_) := sig.profile? ⟨"Lbl'-LT-'kore'-GT-'",[]⟩
    | throw "expected KORE-NATIVE configuration"
  unless cells.length == 23 && cells[9]? == some (ty "AnswerCell") do
    throw "unsupported KORE-NATIVE answer cell layout"
  return ⟨d,sig,Exec.facts sig defaults,Builtin.Equality.prepare sig defaults,
    Exec.schedule sig top defaults⟩

/-- Search may share an index across cases. Every successful outer graph
is replayed independently with the exact request and the deployed host. -/
structure Search where
  request : Request
  ctx : Exec.Context
  rules : List Exec.Ranked

def prepare (p : Program) (input : Written.Input) : Except String Search := do
  let x := Written.lift p.d defaults input
  let sig := {p.sig with writtenStart := some x.start}
  if let some id := P1.firstFailure (P1.requestChecks x) then throw ("outer P1 " ++ id)
  if let some e := Exec.gate x then throw ("gate " ++ CLI.render e)
  let rules ← p.schedule.mapError fun e => "schedule " ++ CLI.render e
  let host := (Backend.runtimePlugin x p.cache).host
  let ctx : Exec.Context := ⟨sig,defaults,host,{p.facts with unsettled := Builtin.MInt.unsettled x}⟩
  return ⟨x,ctx,rules⟩

def lifted (search : Search) (budget : Nat) : Except String (End × Nat) := do
  let x := search.request
  let step := Exec.scopedStep search.ctx (ty "GeneratedTopCell") search.rules
  let some result := Exec.explore step x.start budget | throw "outer budget"
  let rows ← result.mapError fun e => "step " ++ CLI.render e
  let fs := Exec.outputs rows
  let replay := Backend.runtimePlugin x (Builtin.Equality.prepare x.signature x.readings)
  unless Exec.verify replay.host x ⟨.finals fs,.graph rows⟩ do throw "outer replay"
  let some decoded := decode (.finals fs) | throw s!"undecodable ({fs.length} finals)"
  return (decoded,rows.length)

structure Pending where
  base : List (String × Json)
  direct : CLI.Result
  started : Nat
  task : Task (Except IO.Error (Except String (End × Nat) × Nat))

-- Keep the pure search inside the worker even with closed-term lifting.
@[noinline] def work (search : Except String Search) (n : Nat) :
    IO (Except String (End × Nat) × Nat) := do
  let result := search.bind fun ready => lifted ready n
  return (result, ← IO.monoMsNow)

def launch (p : Program) (timed : Bool) (line : String) : IO Pending := do
  let started ← IO.monoMsNow
  let [id,file,root,startFile,ids,options,budget] := line.splitOn "\t"
    | throw (IO.userError "expected seven TSV fields")
  let text ← CLI.readFile file
  let start ← CLI.readFile startFile
  let some n := budget.toNat? | throw (IO.userError "invalid budget")
  let flags := if options.isEmpty then [] else options.splitOn ","
  let (_,rs,_,mode) ← IO.ofExcept (CLI.options flags true true)
  let actual := Registry.Mode.fixed.expand Registry.parameters rs
  let direct := CLI.evaluate text root start actual (some n) true mode
  let base := [("id",toJson id)]
  let input := Written.read text root start ids rs
  let search := input.bind (prepare p)
  let base := match search with
    | .error _ => base
    | .ok ready =>
      let eqns := ready.ctx.info.equations.getD "LblinitGeneratedTopCell" []
      let unary := !eqns.isEmpty && eqns.all fun eqn => match (ready.ctx.tidy eqn).args with
        | [.var _] => true
        | _ => false
      ("outerP1",toJson true) :: ("unaryInitializer",toJson unary) ::
        ("knownConfigKey",toJson (ready.ctx.knownToken (ty "KConfigVar") "$DEF")) :: base
  let task ← if timed then IO.asTask (work search n) .dedicated
    else pure (Task.pure (.ok (← work search n)))
  return ⟨base,direct,started,task⟩

def finish (pending : Pending) (limit : Option Nat) : IO (Json × Bool) := do
  let ⟨base,direct,started,task⟩ := pending
  if let some ms := limit then
    while !(← IO.hasFinished task) && (← IO.monoMsNow) < started + ms do
      IO.sleep 20
  let pendingAtLimit := limit.isSome && !(← IO.hasFinished task)
  let (answer,stop) ← if pendingAtLimit then do
      IO.cancel task
      pure (.error "outer timeout", ← IO.monoMsNow)
    else IO.ofExcept task.get
  let timeout := pendingAtLimit || limit.any fun ms => stop > started + ms
  let a := if timeout then .error "outer timeout" else answer
  let base := ("ms",toJson (stop - started)) :: base
  let details := match a with
    | .ok (e,n) => [("decoded",CLI.jsonAnswer e),("outerRows",toJson n),("outerReplay",toJson true)]
    | .error msg => [("liftError",toJson msg)]
  let result := match direct with
    | .answer b replayed =>
      let equal := match a with
        | .ok (e,_) => replayed && Agreement.agrees e b
        | .error _ => false
      [("direct",CLI.jsonAnswer b),("replay",toJson replayed),("agree",toJson equal)]
    | .exhausted => [("directError",toJson "budget")]
    | .error kind msg => [("directError",toJson (kind ++ " " ++ msg))]
  return (Json.mkObj (base ++ details ++ result), timeout)

def run (path : String) (limit : Option Nat) : IO UInt32 := do
  let t ← IO.monoMsNow
  let program ← IO.ofExcept (load (← CLI.readFile path))
  IO.eprintln s!"KORE-NATIVE loaded in {(← IO.monoMsNow) - t} ms"
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  -- Normal operation streams single requests. The finite suite shares
  -- one immutable program across a bounded group of timed searches.
  let mut jobs : Array Pending := #[]
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    if jobs.size ≥ 24 then throw (IO.userError "timed batch exceeds 24 cases")
    let job ← launch program limit.isSome line.trimAsciiEnd.copy
    if limit.isSome then
      jobs := jobs.push job
    else
      let (result,_) ← finish job none
      stdout.putStrLn result.compress
      stdout.flush
  let mut expired := false
  for job in jobs do
    let (result,timeout) ← finish job limit
    stdout.putStrLn result.compress
    stdout.flush
    expired := expired || timeout
  -- Pure search has no cancellation points within a single large step.
  if expired then IO.Process.exit 3
  return 0

end Compare

def main (args : List String) : IO UInt32 := CLI.command "kore-lean-compare" args do
  match args with
  | [path] => Compare.run path none
  | [path,"--batch-ms",n] =>
    let some ms := n.toNat? | throw (IO.userError "invalid batch deadline")
    Compare.run path (some ms)
  | _ => throw (IO.userError (CLI.usage "kore-lean-compare"))
