import KoreLean.CLI

open KoreLean

private def resourceControl (name root : String) (budget : Nat) (expected : List Pat) : IO Unit := do
  let dir := "../semantics/kore/controls/" ++ name ++ "/"
  let text ← IO.FS.readFile (dir ++ name ++ ".kore")
  let start ← IO.FS.readFile (dir ++ "start.kore")
  let .answer (.finals fs) true := CLI.evaluate text root start [] (some budget) true
    | throw (IO.userError s!"{name} failed explicit replay at budget {budget}")
  unless fs == expected do throw (IO.userError s!"{name} returned different finals")

def resourceChecks : IO Unit := do
  resourceControl "c9202-r13sound-growing-ensures" "MAIN" 2 []
  for (name, root) in [("c9750-hook-past-bound-bound-variable", "C-HOSTSIZE"),
                        ("c9765-hostsize3-concat-bound-variable", "C-HOSTSIZE3")] do
    let start ← IO.FS.readFile ("../semantics/kore/controls/" ++ name ++ "/start.kore")
    let .ok (.app ⟨"g", []⟩ [held]) := Parser.pattern start | throw (IO.userError name)
    resourceControl name root 3 [.app ⟨"h", []⟩ [held]]
