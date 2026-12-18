import KoreLean.Backend.Runtime
import KoreLean.Printer
import KoreLean.Console
import KoreLean.Agreement
import KoreLean.Comparison

open KoreLean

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
  | .unsupported _ => "ticket"

private def sanitize (s : String) : String :=
  let s := s.replace "\t" " "
  let s := s.replace "\n" " "
  let s := s.replace "\r" " "
  if s.length > 240 then (s.take 240).toString ++ "..." else s

private def runCase (line : String) : IO String := do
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
  let result := CLI.evaluate text root initial readings limit true evalMode
  let dt := (← IO.monoNanosNow) - t0
  match result with
  | .error st msg =>
    return s!"{cid}\t{st}\terror\t{sanitize msg}\tfalse\t{dt / 1000}"
  | .exhausted =>
    return s!"{cid}\tbudget_exhausted\terror\tbudget={budgetStr}\tfalse\t{dt / 1000}"
  | .answer act replayed =>
    if !replayed then
      return s!"{cid}\treplay_error\terror\tcertificate replay failed\tfalse\t{dt / 1000}"
    let ok := match act, expected with
      | .finals _, .finals _ =>
        match Parser.request text root initial readings with
        | .ok x => Comparison.agrees x act expected
        | .error _ => Agreement.agrees act expected
      | _, _ => Agreement.agrees act expected
    let st :=
      if ok then "pass"
      else match act with
        | .unsupported _ => "ticket"
        | .openPoints _ => "open_point"
        | _ => "mismatch"
    let detail := sanitize (CLI.render act)
    return s!"{cid}\t{st}\t{endKind act}\t{detail}\t{replayed}\t{dt / 1000}"

def main (args : List String) : IO UInt32 := CLI.command "kore-lean-corpus" args do
  let stdout ← IO.getStdout
  match args with
  | [path] =>
    let content ← CLI.readFile path
    for line in content.splitOn "\n" do
      if !line.isEmpty then
        let out ← runCase line
        stdout.putStrLn out
        stdout.flush
    return 0
  | [] =>
    let stdin ← IO.getStdin
    repeat do
      let line ← stdin.getLine
      if line.isEmpty then
        break
      let trimmed := (line.dropEndWhile fun c => c == '\n' || c == '\r').toString
      if !trimmed.isEmpty then
        let out ← runCase trimmed
        stdout.putStrLn out
        stdout.flush
    return 0
  | _ =>
    IO.eprintln "usage: kore-lean-corpus [BATCH_TSV]"
    return 2
