import KoreLean.Console

open KoreLean

def main (args : List String) : IO UInt32 := CLI.command "kore-lean" args do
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
