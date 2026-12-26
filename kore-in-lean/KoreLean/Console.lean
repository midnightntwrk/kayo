import KoreLean.CLI

namespace KoreLean.CLI

/-- Minimal pure-Init JSON value avoiding `import Lean.Data.Json` (which otherwise
    pulls the entire Lean compiler library into the `kore-lean` executable). -/
inductive Json where
  | str (s : String)
  | bool (b : Bool)
  | nat (n : Nat)
  | arr (items : List Json)
  | obj (fields : List (String × Json))

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def escapeJsonChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ =>
    let n := c.toNat
    if n == 0x08 then "\\b"
    else if n == 0x0c then "\\f"
    else if n < 0x20 then
      String.ofList ['\\', 'u', '0', '0', hexDigit ((n / 16) % 16), hexDigit (n % 16)]
    else String.singleton c

private def jsonStr (s : String) : String :=
  "\"" ++ s.toList.foldl (fun acc c => acc ++ escapeJsonChar c) "" ++ "\""

partial def Json.compress : Json → String
  | .str s => jsonStr s
  | .bool b => if b then "true" else "false"
  | .nat n => toString n
  | .arr xs => "[" ++ String.intercalate "," (xs.map Json.compress) ++ "]"
  | .obj fs =>
    "{" ++ String.intercalate "," (fs.map fun (k, v) => jsonStr k ++ ":" ++ v.compress) ++ "}"

def Json.mkObj (fields : List (String × Json)) : Json := .obj fields

def usage (name : String) : String :=
  let args := match name with
    | "kore-lean compare" | "kore-lean-compare" => "DEFINITION_FILE [--batch-ms N]\nRead TSV cases on stdin (id, definition file, module, start file, READINGS, assignments, budget). Emit JSON lines."
    | "kore-lean corpus" | "kore-lean-corpus" => "[BATCH_TSV]\nRead tab-separated cases from the file or stdin. Each row specifies its budget and is replayed."
    | "kore-lean model" | "kore-lean-model" => "DEFINITION_FILE MODULE START_FILE [--deployed] [--json] [--fixed-defaults] [parameter=reading ...]"
    | _ => "DEFINITION_FILE MODULE START_FILE [--budget=N|ground] [--eval-mode=auto|cbv|step] [--verify] [--json] [--fixed-defaults] [parameter=reading ...]\nSubcommands: model, corpus, compare.\nDefault --budget=10000. Zero validates and indexes without search. Use --list-readings for allowed assignments."
  s!"usage: {name} {args}\nOptions: -h, --help, --version\nExit codes: 0 classified answer or successful command, 2 CLI/input/I/O error, 3 budget exhausted or P3 unknown, 4 replay failed."

def readFile (path : String) : IO String := do
  try IO.FS.readFile path
  catch e => throw (IO.userError s!"cannot read '{path}': {e.toString.trimAscii}")

def command (name : String) (args : List String) (run : IO UInt32) : IO UInt32 := do
  try
    match args with
    | ["--help"] | ["-h"] => IO.println (usage name); return 0
    | ["--version"] => IO.println s!"{name} 0.1.0 (Lean {Lean.versionString})"; return 0
    | _ => run
  catch e =>
    IO.eprintln s!"error: {e}"
    return 2

def inputs (name : String) (args : List String) (execution : Bool) :
    IO (String × String × String × Option Nat × Readings × Bool × Bool × EvalMode) := do
  let json := args.contains "--json"
  let file :: root :: start :: flags := args.filter (· != "--json")
    | throw (IO.userError (usage name))
  let (limit, rs, verify, mode) ← IO.ofExcept (options flags execution true)
  return (← readFile file, root, ← readFile start, limit, rs, verify, json, mode)

def jsonAnswer (e : End) : Json :=
  let field := match e with
    | .finals ps => ("finals", .arr (ps.map fun p => .str (Printer.pattern p)))
    | .noModel ids => ("nomodel", .arr (ids.entries.eraseDups.map .str))
    | .openPoints ids => ("open", .arr (ids.entries.eraseDups.map .str))
    | .refused id => ("refused", .str id)
    | .unsupported id => ("unsupported", .str id)
    | .undetermined id => ("undetermined", Json.mkObj [("entry", .str id)])
    | .unwritable s id => ("unwritable", Json.mkObj [("sort", .str (Printer.sortText s)), ("entry", .str id)])
  Json.mkObj [field]

end KoreLean.CLI
