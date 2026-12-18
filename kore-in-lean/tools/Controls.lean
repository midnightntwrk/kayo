import KoreLean.Proofs.DisputedWords
import KoreLean.Proofs.RuleAliasModel
import KoreLean.Proofs.RuleAliasLaw
import KoreLean.Proofs.WordRule
import KoreLean.Proofs.HookImageModel
import KoreLean.Proofs.FamilyModel
import Lean.Elab.Command
import KoreLean.Proofs.Models.AnywhereAlgebra
import KoreLean.Proofs.Diagnostic.Ends
import KoreLean.CLI
import KoreLean.Comparison
import KoreLean.Proofs.OctetsModel
import KoreLean.Proofs.Models.Effects

open KoreLean

def readings (flags : List String) : IO Readings := do
  let .ok (_,rs,_,_) := CLI.options ("--fixed-defaults" :: flags) | throw (IO.userError "invalid flags")
  unless Registry.accepts Registry.parameters rs do throw (IO.userError "inadmissible readings")
  return rs

def check (label text root start : String) (flags : List String)
    (accept : End → Bool) : IO Unit := do
  let rs ← readings flags
  match CLI.evaluate text root start rs (some 200) true with
  | .answer e true =>
    IO.println s!"{label}  {CLI.render e}"
    unless accept e do throw (IO.userError s!"{label} unexpected answer")
  | .error _ msg => throw (IO.userError msg)
  | _ => throw (IO.userError s!"{label} no replay")

def probe (label decls start : String) (flags : List String)
    (accept : End → Bool) : IO Unit :=
  check label ("[]\nmodule TEST\n" ++ decls ++ "\nendmodule []") "TEST" start flags accept

def compare (decls left right : String) (flags : List String) (expected : Bool)
    (strict := false) : IO Unit := do
  let rs ← if strict then pure [] else readings flags
  let .ok x := Parser.request ("[]\nmodule TEST\n" ++ decls ++ "\nendmodule []") "TEST" right rs
    | throw (IO.userError "bad comparator input")
  let .ok p := Parser.pattern left | throw (IO.userError left)
  let a := End.finals [p]
  let b := End.finals [x.start]
  unless (Comparison.normalizeEnd? x a).isSome && (Comparison.normalizeEnd? x b).isSome &&
      Comparison.agrees x a b == expected do throw (IO.userError s!"comparison {left}")
  IO.println s!"comparison {left}  {expected}"

def readControl (id : String) : IO (String × String × String) := do
  let dir := "../semantics/kore/controls/" ++ id ++ "/"
  return (← IO.FS.readFile (dir ++ id ++ ".kore"), id.toUpper, ← IO.FS.readFile (dir ++ "start.kore"))
