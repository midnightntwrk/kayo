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

/-- Authoritative deployed evaluation, shared by the interactive, corpus
    and direct comparison paths. Settlement and
    replay use the same prepared host and detector. -/
def evaluateWithRequest (text root initial : String) (readings : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode := .auto) : Result × Option Request :=
  match Parser.RuleAliases.read text root initial readings with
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
  | .ok (.accepted _ request) =>
    let x := { request with evalMode := mode }
    let result : Result := Id.run do
      if !Registry.accepts Registry.parameters x.readings then
        let r : Exec.Report := ⟨.unsupported "unsupported:readings-inadmissible", .inadmissible⟩
        return .answer r.answer (replay && Exec.verify Backend.runtimeCompiler x r)
      let some budget := limit <|> Exec.Ground.budget? x
        | return .error "option_error" "no ground bound for this request and readings, use a numeric budget"
      let cache := Builtin.Equality.prepare x.signature x.readings
      let host := (Backend.runtimePlugin x cache).host
      if budget == 0 then
        let ctx := Exec.Context.make x host
        if !ctx.info.equations.all (fun key es => es.all (·.head.name == key)) then
          return .error "input_error" "inconsistent equation index"
        if (ctx.sig.result? x.start).isNone then return .error "input_error" "missing start sort"
        return .exhausted
      if let some e := Rulings.Structural.beforeSearch Backend.runtimeCompiler x then
        return .answer e (replay && Rulings.Structural.replay host x e)
      let detect := Rulings.Structural.detector ⟨text, initial⟩ cache host
      let some r := Exec.concludeValid detect Backend.runtimeCompiler x budget | return .exhausted
      let r := if (Exec.gate x).isSome then r else Exec.refineEnd Backend.runtimeCompiler x r
      let r := Exec.retry Backend.runtimeCompiler x budget r
      return .answer r.answer (replay && Exec.confirm detect Backend.runtimeCompiler x r)
    (result, some x)

def evaluate (text root initial : String) (readings : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode := .auto) : Result :=
  match Parser.RuleAliases.read text root initial readings with
  | .error e =>
    if e.startsWith "kk:" then
      .answer (.refused e) (replay && replayRefusal text root initial readings e)
    else .error "parse_error" e
  | .ok (.unsupported why) => .error "unsupported_surface" why
  | .ok (.refused id) =>
    let checked := replay && Exec.verifySourceWith Backend.runtimeCompiler text root initial readings ⟨.refused id,.diagnostic⟩
    .answer (.refused id) checked
  | .ok (.halted _ e) =>
    .answer e (replay && Parser.RuleAliases.replay text root initial readings e)
  | .ok (.accepted _ request) =>
    let x := { request with evalMode := mode }
    Id.run do
      if !Registry.accepts Registry.parameters x.readings then
        let r : Exec.Report := ⟨.unsupported "unsupported:readings-inadmissible", .inadmissible⟩
        return .answer r.answer (replay && Exec.verify Backend.runtimeCompiler x r)
      let some budget := limit <|> Exec.Ground.budget? x
        | return .error "option_error" "no ground bound for this request and readings, use a numeric budget"
      let cache := Builtin.Equality.prepare x.signature x.readings
      let host := (Backend.runtimePlugin x cache).host
      if budget == 0 then
        let ctx := Exec.Context.make x host
        if !ctx.info.equations.all (fun key es => es.all (·.head.name == key)) then
          return .error "input_error" "inconsistent equation index"
        if (ctx.sig.result? x.start).isNone then return .error "input_error" "missing start sort"
        return .exhausted
      if let some e := Rulings.Structural.beforeSearch Backend.runtimeCompiler x then
        return .answer e (replay && Rulings.Structural.replay host x e)
      let detect := Rulings.Structural.detector ⟨text, initial⟩ cache host
      let some r := Exec.concludeValid detect Backend.runtimeCompiler x budget | return .exhausted
      let r := if (Exec.gate x).isSome then r else Exec.refineEnd Backend.runtimeCompiler x r
      let r := Exec.retry Backend.runtimeCompiler x budget r
      return .answer r.answer (replay && Exec.confirm detect Backend.runtimeCompiler x r)

theorem evaluateWithRequest_fst (text root initial : String) (readings : Readings) (limit : Option Nat)
    (replay : Bool) (mode : EvalMode := .auto) :
    (evaluateWithRequest text root initial readings limit replay mode).1 =
      evaluate text root initial readings limit replay mode := by
  unfold evaluateWithRequest evaluate
  cases Parser.RuleAliases.read text root initial readings with
  | error e => by_cases h : e.startsWith "kk:" <;> simp [h]
  | ok p => cases p <;> rfl

end KoreLean.CLI
