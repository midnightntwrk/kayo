import KoreLean.CLI
import Lean.Data.Json

namespace KoreLean.CLI
open Lean (Json toJson)

def usage (name : String) : String :=
  let args := match name with
    | "kore-lean-compare" => "DEFINITION_FILE [--batch-ms N]\nRead TSV cases on stdin (id, definition file, module, start file, READINGS, assignments, budget). Emit JSON lines."
    | "kore-lean-corpus" => "[BATCH_TSV]\nRead tab-separated cases from the file or stdin. Each row specifies its budget and is replayed."
    | "kore-lean-model" => "DEFINITION_FILE MODULE START_FILE [--json] [--fixed-defaults] [parameter=reading ...]"
    | _ => "DEFINITION_FILE MODULE START_FILE [--budget=N|ground] [--eval-mode=auto|cbv|step] [--verify] [--json] [--fixed-defaults] [parameter=reading ...]\nDefault --budget=10000. Zero validates and indexes without search. Use --list-readings for allowed assignments."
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
    | .finals ps => ("finals", toJson (ps.map Printer.pattern))
    | .noModel ids => ("nomodel", toJson ids.entries.eraseDups)
    | .openPoints ids => ("open", toJson ids.entries.eraseDups)
    | .refused id => ("refused", toJson id)
    | .unsupported id => ("unsupported", toJson id)
    | .undetermined id => ("undetermined", Json.mkObj [("entry", toJson id)])
    | .unwritable s id => ("unwritable", Json.mkObj [("sort", toJson (Printer.sortText s)), ("entry", toJson id)])
  Json.mkObj [field]

end KoreLean.CLI
