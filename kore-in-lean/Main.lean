import KoreLean.ModelCheck.Runtime
import KoreLean.Console
import KoreLean.Printer
import KoreLean.Comparison
import KoreLean.SelfHost.Answer
import KoreLean.SelfHost.Written

open KoreLean KoreLean.SelfHost
open KoreLean.CLI (Json)

namespace KoreLean.App.Model

private def render : ModelCheck.Finding → String
  | .realized => "P3 yes"
  | .inconsistentProfile => "P3 no\nIncompatible readings or constructor requirements"
  | .emptyAxiom f =>
    "P3 no\nEmpty assertion\n" ++ Printer.formulaText f "axiom"
  | .clash (.incompatible p a b) =>
    "P3 no\nIncompatible consequences for " ++ Printer.pattern p ++ "\n" ++
      Printer.pattern a ++ "\n" ++ Printer.pattern b
  | .clash (.multiple p q) =>
    "P3 no\nMultiple values for a single-valued term " ++ Printer.pattern p ++ "\n" ++
      Printer.pattern q

def run (args : List String) : IO UInt32 := CLI.command "kore-lean model" args do
  let deployed := args.contains "--deployed"
  let (text, root, initial, _, rs, _, json, _) ←
    CLI.inputs "kore-lean model" (args.filter (· != "--deployed")) false
  let decision ← if deployed then do
      let parsed ← IO.ofExcept (ModelCheck.parseDeployed text root initial rs)
      pure ((ModelCheck.deployed parsed.val.2).map fun yes => if yes then "P3 yes" else "P3 no")
    else do
      let input ← IO.ofExcept (CellErratum.Source.read text root initial rs)
      pure ((ModelCheck.find input).map render)
  let result := decision.getD "P3 unknown"
  if json then
    let lines := result.splitOn "\n"
    IO.println (Json.mkObj [("p3", .str ((lines.headD "").drop 3).copy),
      ("details", .arr ((lines.drop 1).map .str))]).compress
  else IO.println result
  return if decision.isSome then 0 else 3

end KoreLean.App.Model

namespace KoreLean.App.Corpus

private def splitSep (sep : Char) (s : String) : List String :=
  if s.isEmpty then [] else s.splitOn (String.singleton sep)

private def parseExpected (kind payload : String) : Except String End :=
  match kind with
  | "finals" => do
    let parts := splitSep '\x1f' payload
    let mut pats : List Pat := []
    for p in parts do
      match Parser.pattern p with
      | .ok pat => pats := pat :: pats
      | .error e => throw s!"expected pattern parse failed: {e}"
    return .finals pats.reverse
  | "refused" => return .refused payload
  | "undetermined" => return .undetermined payload
  | "unsupported" => return .unsupported payload
  | "open" =>
    match splitSep '\x1f' payload with
    | [] => throw "empty open reasons"
    | a :: rest => return .openPoints ⟨a, rest⟩
  | "nomodel" =>
    match splitSep '\x1f' payload with
    | [] => throw "empty nomodel reasons"
    | a :: rest => return .noModel ⟨a, rest⟩
  | "unwritable" =>
    match splitSep '\x1f' payload with
    | [sortStr, entry] =>
      match Parser.pattern ("\\top{" ++ sortStr ++ "}()") with
      | .ok (.top s) => return .unwritable s entry
      | .ok _ => throw s!"expected sort, got pattern for '{sortStr}'"
      | .error e => throw s!"expected sort parse failed: {e}"
    | _ => throw "unwritable expects sort<US>entry"
  | _ => throw s!"unknown expected kind '{kind}'"

private def endKind : End → String
  | .finals _ => "finals"
  | .noModel _ => "nomodel"
  | .unwritable _ _ => "unwritable"
  | .undetermined _ => "undetermined"
  | .openPoints _ => "open"
  | .refused _ => "refused"
  | .unsupported _ => "unsupported"

private def sanitize (s : String) : String :=
  let s := s.replace "\t" " "
  let s := s.replace "\n" " "
  let s := s.replace "\r" " "
  if s.length > 240 then (s.take 240).toString ++ "..." else s

private abbrev Cache :=
  Std.DHashMap (String × String) (fun key => CLI.Prepared key.1 key.2)

private def cached (cache : IO.Ref Cache) (text root : String) (limit : Option Nat) :
    IO (CLI.Prepared text root) :=
  cache.modifyGet fun entries =>
    match entries.get? (text,root) with
    | some input => (input, entries)
    | none =>
      let input := CLI.prepareDefinition text root limit
      (input, entries.insert (text,root) input)

private def runCase (cache : IO.Ref Cache) (line : String) : IO String := do
  let fields := line.splitOn "\t"
  let [cid, defPath, root, startPath, mode, readingsStr, budgetStr, expKind, expPayload] := fields
    | return s!"{fields.headD "?"}\tbad_manifest\terror\tinvalid field count {fields.length}\tfalse\t0"
  let t0 ← IO.monoNanosNow
  let mut flags : List String := [s!"--budget={budgetStr}"]
  if mode == "default" then
    flags := "--fixed-defaults" :: flags
  let opts := CLI.options (flags ++ splitSep ',' readingsStr)
  let (limit, readings, _, evalMode) ← match opts with
    | .ok o => pure o
    | .error e =>
      let dt := (← IO.monoNanosNow) - t0
      return s!"{cid}\toption_error\terror\t{sanitize e}\tfalse\t{dt / 1000}"
  let expected ← match parseExpected expKind expPayload with
    | .ok e => pure e
    | .error e =>
      let dt := (← IO.monoNanosNow) - t0
      return s!"{cid}\texpect_parse_error\terror\t{sanitize e}\tfalse\t{dt / 1000}"
  let text ← CLI.readFile defPath
  let initial ← CLI.readFile startPath
  let input ← cached cache text root limit
  let (result, request) := CLI.evaluatePrepared input initial readings limit true evalMode
  let dt := (← IO.monoNanosNow) - t0
  match result with
  | .error st msg =>
    return s!"{cid}\t{st}\terror\t{sanitize msg}\tfalse\t{dt / 1000}"
  | .exhausted =>
    return s!"{cid}\tbudget_exhausted\terror\tbudget={budgetStr}\tfalse\t{dt / 1000}"
  | .answer act replayed =>
    if !replayed then
      return s!"{cid}\treplay_error\terror\tcertificate replay failed\tfalse\t{dt / 1000}"
    let raw := Agreement.agrees act expected
    let normalized := match act, expected with
      | .finals _, .finals _ =>
        request.bind fun x => Comparison.agrees? x act expected
      | _, _ => some raw
    let failure := match act with
      | .unsupported _ => "ticket"
      | .openPoints _ => "open_point"
      | _ => "mismatch"
    let status := fun ok => if ok == true then "pass" else failure
    let norm := (normalized.map status).getD "normalization_rejected"
    let points : Json := match act with
      | .openPoints ids => .arr (ids.entries.eraseDups.map .str)
      | _ => .arr []
    let detail := sanitize (CLI.render act)
    return s!"{cid}\t{status raw}\t{endKind act}\t{detail}\t{replayed}\t{dt / 1000}\t{norm}\t{points.compress}"

private def isPassRow (row : String) : Bool :=
  match row.splitOn "\t" with
  | _ :: "pass" :: _ => true
  | _ => false

def run (args : List String) : IO UInt32 := CLI.command "kore-lean corpus" args do
  let stdout ← IO.getStdout
  let cache ← IO.mkRef ({} : Cache)
  let writeRow := fun line : String => do
    let trimmed := (line.dropEndWhile fun c => c == '\n' || c == '\r').copy
    if trimmed.isEmpty then return true
    let out ← runCase cache trimmed
    stdout.putStrLn out
    stdout.flush
    return isPassRow out
  let mut failed := false
  match args with
  | [path] =>
    for line in (← CLI.readFile path).splitOn "\n" do
      failed := !(← writeRow line) || failed
  | [] =>
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      failed := !(← writeRow line) || failed
  | _ =>
    IO.eprintln "usage: kore-lean corpus [BATCH_TSV]"
    return 2
  return if failed then 1 else 0

end KoreLean.App.Corpus

namespace KoreLean.App.Compare

def defaults := Registry.Mode.fixed.expand Registry.parameters []

private def baseSignature (d : Definition) : Signature :=
  let x : Request := ⟨d, "KORE-NATIVE", .top (ty "GeneratedTopCell"), defaults, [], .auto⟩
  { x.signature with writtenStart := none }

structure Program where
  d : Definition
  sig : Signature
  facts : Exec.Facts
  cache : Builtin.Equality.Cache
  schedule : Except End (List Exec.Ranked)
  valid : P1.Valid d
  signature_eq : sig = baseSignature d
  facts_eq : facts = Exec.facts sig defaults
  cache_eq : cache = Builtin.Equality.prepare sig defaults

def load (text : String) : Except String Program := do
  let views ← Parser.Surface.definitionViews text
  if (Parser.Surface.checkDefinition views.written).isSome then throw "invalid KORE-NATIVE surface"
  let d ← views.normalized
  match header : Parser.Surface.beforeStart views.written d "KORE-NATIVE" with
  | some id => throw id
  | none =>
    let top := ty "GeneratedTopCell"
    let sig := baseSignature d
    unless sig.profile? ⟨"LblinitGeneratedTopCell",[]⟩ == some ([ty "Map"],top) do
      throw "expected KORE-NATIVE initializer"
    let some (cells,_) := sig.profile? ⟨"Lbl'-LT-'kore'-GT-'",[]⟩
      | throw "expected KORE-NATIVE configuration"
    unless cells.length == 23 && cells[9]? == some (ty "AnswerCell") do
      throw "unsupported KORE-NATIVE answer cell layout"
    return ⟨d,sig,Exec.facts sig defaults,Builtin.Equality.prepare sig defaults,
      Exec.schedule sig top defaults, (Parser.Surface.beforeStart_ok header).1, rfl, rfl, rfl⟩

/-- Search may share an index across cases. Every successful outer graph
is replayed independently with the exact request and the deployed host. -/
structure Search where
  request : Request
  ctx : Exec.Context
  rules : List Exec.Ranked
  session : Exec.Session Backend.runtimeCompiler request

private def context (p : Program) (x : Request) : Exec.Context :=
  let sig := {p.sig with writtenStart := some x.start}
  let host := (Backend.runtimePlugin x p.cache).host
  ⟨sig,defaults,host,{p.facts with unsettled := Builtin.MInt.unsettled x}⟩

theorem context_lift (p : Program) (input : Written.Input) :
    let x := Written.lift p.d defaults input
    context p x = Exec.Context.make x (Backend.runtimeCompiler x) := by
  dsimp only
  let x := Written.lift p.d defaults input
  have sig : x.signature = {p.sig with writtenStart := some x.start} := by
    rw [p.signature_eq]
    rfl
  have cache : p.cache = Builtin.Equality.prepare x.signature x.readings := by
    rw [p.cache_eq, sig]
    rfl
  have host : (Backend.runtimePlugin x p.cache).host = Backend.runtimeCompiler x := by
    rw [cache, Backend.runtimePlugin_eq, Backend.runtimeCompiler_eq]
    rfl
  change context p x = Exec.Context.make x _
  unfold context Exec.Context.make
  dsimp only
  rw [host, p.facts_eq, sig, Exec.facts_start]
  rfl

def prepare (p : Program) (input : Written.Input) : Except String Search := do
  let x := Written.lift p.d defaults input
  match checks : P1.firstFailure (P1.requestChecks x) with
  | some id => throw ("outer P1 " ++ id)
  | none =>
    if let some e := Exec.gate x then throw ("gate " ++ CLI.render e)
    let rules ← p.schedule.mapError fun e => "schedule " ++ CLI.render e
    have valid := (P1.refusal_none x).mpr ⟨p.valid, (P1.firstFailure_none _).mp checks⟩
    let ctx := context p x
    let session := Exec.Session.withContext Backend.runtimeCompiler x valid
      (.mk fun _ => ctx) (context_lift p input)
    return ⟨x,ctx,rules,session⟩

def outerReplay (search : Search) (fs : List Pat) (rows : Exec.Certificate) : Bool :=
  search.session.verifyFinals fs rows

theorem outerReplay_eq (search : Search) (fs : List Pat) (rows : Exec.Certificate) :
    outerReplay search fs rows =
      Exec.verify Backend.runtimeCompiler search.request ⟨.finals fs,.graph rows⟩ :=
  search.session.verifyFinals_eq fs rows

def lifted (search : Search) (budget : Nat) : Except String (End × Nat) := do
  let x := search.request
  let step := Exec.scopedStep search.ctx (ty "GeneratedTopCell") search.rules
  let some result := Exec.explore step x.start budget | throw "outer budget"
  let rows ← result.mapError fun e => "step " ++ CLI.render e
  let fs := Exec.outputs rows
  unless outerReplay search fs rows do throw "outer replay"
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
  let base := [("id", Json.str id)]
  let input := Written.read text root start ids rs
  let search := input.bind (prepare p)
  let base := match search with
    | .error _ => base
    | .ok ready =>
      let eqns := ready.ctx.info.equations.getD "LblinitGeneratedTopCell" []
      let unary := !eqns.isEmpty && eqns.all fun eqn => match (ready.ctx.tidy eqn).args with
        | [.var _] => true
        | _ => false
      ("outerP1", Json.bool true) :: ("unaryInitializer", Json.bool unary) ::
        ("knownConfigKey", Json.bool (ready.ctx.knownToken (ty "KConfigVar") "$DEF")) :: base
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
  let base := ("ms", Json.nat (stop - started)) :: base
  let details := match a with
    | .ok (e,n) => [("decoded",CLI.jsonAnswer e),("outerRows",Json.nat n),("outerReplay",Json.bool true)]
    | .error msg => [("liftError",Json.str msg)]
  let result := match direct with
    | .answer b replayed =>
      let equal := match a with
        | .ok (e,_) => replayed && Agreement.agrees e b
        | .error _ => false
      [("direct",CLI.jsonAnswer b),("replay",Json.bool replayed),("agree",Json.bool equal)]
    | .exhausted => [("directError",Json.str "budget")]
    | .error kind msg => [("directError",Json.str (kind ++ " " ++ msg))]
  return (Json.mkObj (base ++ details ++ result), timeout)

def runBatch (path : String) (limit : Option Nat) : IO UInt32 := do
  let t ← IO.monoMsNow
  let program ← IO.ofExcept (load (← CLI.readFile path))
  IO.eprintln s!"KORE-NATIVE loaded in {(← IO.monoMsNow) - t} ms"
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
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
  if expired then IO.Process.exit 3
  return 0

def run (args : List String) : IO UInt32 := CLI.command "kore-lean compare" args do
  match args with
  | [path] => runBatch path none
  | [path,"--batch-ms",n] =>
    let some ms := n.toNat? | throw (IO.userError "invalid batch deadline")
    runBatch path (some ms)
  | _ => throw (IO.userError (CLI.usage "kore-lean compare"))

end KoreLean.App.Compare

private def runEval (args : List String) : IO UInt32 := CLI.command "kore-lean" args do
  if args == ["--list-readings"] then
    for p in Registry.parameters do
      IO.println (p.point.key ++ "=" ++ String.intercalate "|" p.values)
    return 0
  let (text, root, initial, limit, readings, replay, json, mode) ← CLI.inputs "kore-lean" args true
  match CLI.evaluate text root initial readings limit replay mode with
  | .error _ message => throw (IO.userError message)
  | .exhausted =>
    IO.eprintln "search budget exhausted without an answer"
    return 3
  | .answer answer checked =>
    if replay && !checked then
      IO.eprintln "no replayable certificate for this answer, or certificate rejected"
      return 4
    IO.println (if json then (CLI.jsonAnswer answer).compress else CLI.render answer)
    return 0

def main (args : List String) : IO UInt32 :=
  match args with
  | "model" :: rest => KoreLean.App.Model.run rest
  | "corpus" :: rest => KoreLean.App.Corpus.run rest
  | "compare" :: rest => KoreLean.App.Compare.run rest
  | _ => runEval args
