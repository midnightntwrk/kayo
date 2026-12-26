import KoreLean.Parser.Checked
import KoreLean.Printer
import KoreLean.Rulings.Structural
import KoreLean.Registry
import KoreLean.Backend.Runtime

namespace KoreLean.CLI

def options (xs : List String) (execution : Bool := true) (strict : Bool := false) : Except String (Option Nat × Readings × Bool × EvalMode) := do
  let mut budget : Option Nat := some 10000
  let mut r : Readings := []
  let mut replay := true
  let mut evalMode := EvalMode.auto
  let mut mode := Registry.Mode.explicitOnly
  for x in xs do
    if x == "--verify" then
      unless execution do throw "--verify is an execution option"
      replay := true
    else if x == "--fixed-defaults" then
      mode := .fixed
    else
      match x.splitOn "=" with
      | ["--eval-mode", value] =>
        unless execution do throw "--eval-mode is an execution option"
        evalMode ← match value with
          | "auto" => pure .auto
          | "cbv" => pure .cbv
          | "step" => pure .step
          | _ => throw "expected auto, cbv or step for --eval-mode"
      | ["--budget", "ground"] =>
        unless execution do throw "--budget is an execution option"
        budget := none
      | ["--budget", n] =>
        unless execution do throw "--budget is an execution option"
        let some k := n.toNat? | throw "expected a natural number or ground for --budget"
        budget := some k
      | [key, value] =>
        if key.isEmpty || value.isEmpty then
          throw s!"empty reading '{key}'"
        r := (key, value) :: r
      | _ => throw s!"expected parameter=reading, got '{x}'"
  let chosen ← if execution && !strict then pure (mode.expand Registry.parameters r.reverse)
    else Registry.prepare Registry.parameters mode r.reverse
  return (budget, chosen, replay, evalMode)

def render := Printer.answer

def replayRefusal (text root start : String) (r : Readings) (id : String) : Bool :=
  match Parser.surfaceRequest text root start r with
  | .error reason => reason.startsWith "kk:" && reason == id
  | _ => Exec.verifySourceWith Backend.runtimeCompiler text root start r ⟨.refused id,.diagnostic⟩

inductive Result where
  | error (kind message : String)
  | exhausted
  | answer (endKind : End) (replayed : Bool)

open Exec Rulings Parser

structure Ops where
  before : Option End
  earlyReplay : End → Bool
  search : Unit → Option Report × (Report → Bool)
  finish : Report → Report

def standardOps (text initial : String) (x : Request) (n : Nat)
    (conclude : Detector → Option Report) : Ops :=
  let cache := Builtin.Equality.prepare x.signature x.readings
  let host := (Backend.runtimePlugin x cache).host
  let d := Structural.detector ⟨text,initial⟩ cache host
  { before := Structural.beforeSearch Backend.runtimeCompiler x
    earlyReplay := Structural.replay host x
    search := fun _ => (conclude d, confirm d Backend.runtimeCompiler x)
    finish := fun r => retry Backend.runtimeCompiler x n
      (if (gate x).isSome then r else refineEnd Backend.runtimeCompiler x r) }

private def index (sig : Signature) (rs : Readings) :=
  Equation.semanticIndex sig rs (EquationOrder.families sig)

private theorem index_eq (x : Request) (host : Builtin.Host) :
    index x.signature x.readings = (Context.make x host).info.equations := rfl

def evaluateCore (text root initial : String) (readings : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode) (parsed : Except String RuleAliases.Reading)
    (ops : ∀ written y, parsed = .ok (.accepted written y) → Nat → Ops) :
    Result × Option Request :=
  match parsed with
  | .error e =>
    if e.startsWith "kk:" then
      (.answer (.refused e) (replay && replayRefusal text root initial readings e), none)
    else (.error "parse_error" e, none)
  | .ok (.unsupported why) => (.error "unsupported_surface" why, none)
  | .ok (.refused id) =>
    let checked := replay && Exec.verifySourceWith Backend.runtimeCompiler text root initial readings ⟨.refused id,.diagnostic⟩
    (.answer (.refused id) checked, none)
  | .ok (.halted _ e) =>
    (.answer e (replay && Parser.RuleAliases.replay text root initial readings e), none)
  | .ok (.accepted written request) =>
    let x := { request with evalMode := mode }
    let result : Result := Id.run do
      if !Registry.accepts Registry.parameters x.readings then
        let r : Exec.Report := ⟨.unsupported "unsupported:readings-inadmissible", .inadmissible⟩
        return .answer r.answer (replay && Exec.verify Backend.runtimeCompiler x r)
      let some budget := limit <|> Exec.Ground.budget? x
        | return .error "option_error" "no ground bound for this request and readings, use a numeric budget"
      if budget == 0 then
        let sig := x.signature
        if !(index sig x.readings).all (fun key es => es.all (·.head.name == key)) then
          return .error "input_error" "inconsistent equation index"
        if (sig.result? x.start).isNone then return .error "input_error" "missing start sort"
        return .exhausted
      let worker := ops written request rfl budget
      if let some e := worker.before then
        return .answer e (replay && worker.earlyReplay e)
      let (found, checkReport) := worker.search ()
      let some r := found | return .exhausted
      let r := worker.finish r
      return .answer r.answer (replay && checkReport r)
    (result, some x)

def evaluateWithRequest (text root initial : String) (readings : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode := .auto) : Result × Option Request :=
  evaluateCore text root initial readings limit replay mode (RuleAliases.read text root initial readings)
    (fun _ y _ n =>
      let x := { y with evalMode := mode }
      standardOps text initial x n (fun d => Exec.concludeValid d Backend.runtimeCompiler x n))

def evaluate (text root initial : String) (readings : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode := .auto) : Result :=
  (evaluateCore text root initial readings limit replay mode (RuleAliases.read text root initial readings)
    (fun _ y _ n =>
      let x := { y with evalMode := mode }
      standardOps text initial x n (fun d => Exec.concludeValid d Backend.runtimeCompiler x n))).1

theorem evaluateWithRequest_fst (text root initial : String) (readings : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode := .auto) :
    (evaluateWithRequest text root initial readings limit replay mode).1 =
      evaluate text root initial readings limit replay mode := rfl

private theorem host_eq (x : Request) (cache : Builtin.Equality.Cache)
    (h : cache = Builtin.Equality.prepare x.signature x.readings) :
    (Backend.runtimePlugin x cache).host =
      Backend.runtimeCompiler x := by
  rw [h, Backend.runtimeCompiler_eq, Backend.runtimePlugin_eq]
  rfl

structure Prepared (text root : String) where
  source : PriorityProjection.Source text (Gaps.project root)
  reader : RuleAliases.Reader text root

def prepareDefinition (text root : String) (limit : Option Nat) : Prepared text root :=
  let src := if limit == some 0 || limit == some 1 || !text.contains "\\rewrites" then
      PriorityProjection.ordinary text (Gaps.project root)
    else PriorityProjection.prepare text (Gaps.project root)
  ⟨src, RuleAliases.reader src root⟩

private def sharedOps {text root : String} (input : Prepared text root)
    (initial : String) (rs : Readings) (mode : EvalMode) (written y : Request)
    (h : input.reader.run initial rs = .ok (.accepted written y)) (n : Nat) : Ops :=
  let x := { y with evalMode := mode }
  have ok := (input.reader.exactRead initial rs).symm.trans h
  let cache := Builtin.Equality.prepare x.signature x.readings
  have valid := RuleAliases.accepted_valid ok
  let s := Session.make Backend.runtimeCompiler x valid
    (Backend.runtimePlugin x cache).host (host_eq x cache (by unfold cache; rfl))
  let p := Gaps.prepare input.source initial rs mode ok
  { before := Structural.beforeSearchValid s
    earlyReplay := Structural.replayValid s
    search := fun _ => s.search (Structural.detectorPrepared s p cache) n
    finish := s.finish n }

private theorem sharedOps_eq {text root : String} (input : Prepared text root)
    (initial : String) (rs : Readings) (mode : EvalMode) :
    sharedOps input initial rs mode =
      fun _ y _ n =>
        let x := { y with evalMode := mode }
        standardOps text initial x n (fun d => concludeValid d Backend.runtimeCompiler x n) := by
  funext written y h n
  unfold sharedOps standardOps
  dsimp only
  rw [Structural.beforeSearchValid_eq, Session.search_eq _ _ _ (Structural.detectorPrepared_eq ..)]
  congr 1
  · funext e; exact Structural.replayValid_eq _ e

def evaluatePrepared {text root : String} (input : Prepared text root) (initial : String)
    (rs : Readings) (limit : Option Nat) (replay : Bool) (mode : EvalMode) :
    Result × Option Request :=
  evaluateCore text root initial rs limit replay mode (input.reader.run initial rs)
    (sharedOps input initial rs mode)

theorem evaluatePrepared_eq {text root : String} (input : Prepared text root) (initial : String)
    (rs : Readings) (limit : Option Nat) (replay : Bool) (mode : EvalMode) :
    evaluatePrepared input initial rs limit replay mode =
      evaluateWithRequest text root initial rs limit replay mode := by
  unfold evaluatePrepared evaluateWithRequest
  rw [sharedOps_eq, input.reader.exactRead]

private def fastPair (text root initial : String) (rs : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode) : Result × Option Request :=
  evaluatePrepared (prepareDefinition text root limit) initial rs limit replay mode

private def fastEval (text root initial : String) (rs : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode) :=
  (fastPair text root initial rs limit replay mode).1

@[csimp] private theorem eq_fastPair : @evaluateWithRequest = @fastPair := by
  funext text root initial rs limit replay mode
  exact (evaluatePrepared_eq (prepareDefinition text root limit) initial rs limit replay mode).symm

@[csimp] private theorem eq_fastEval : @evaluate = @fastEval := by
  funext text root initial rs limit replay mode
  rw [← evaluateWithRequest_fst text root initial rs limit replay mode, eq_fastPair]
  rfl

end KoreLean.CLI
