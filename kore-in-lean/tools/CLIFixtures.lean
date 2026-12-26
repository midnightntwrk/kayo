import Lean.Data.Json

/- Exercise the installed CLI. Keep KORE fixtures and checks of printed patterns
   together on the Lean side, including cases too large to check in verbatim. -/
namespace CLIFixtures

open Lean System

private def invoke (args : List String) (status : UInt32 := 0) : IO String := do
  let output ← IO.Process.output { cmd := ".lake/build/bin/kore-lean", args := args.toArray }
  unless output.exitCode == status do
    throw (IO.userError s!"{args}: exit {output.exitCode}\n{output.stdout}\n{output.stderr}")
  return output.stdout

private def result (args : List String) (status : UInt32 := 0) : IO Json := do
  IO.ofExcept (Json.parse (← invoke (args ++ ["--json"]) status))

private def expect (args : List String) (expected : Json) : IO Unit := do
  let actual ← result args
  unless actual == expected do
    throw (IO.userError s!"{args}: expected {expected.compress}, got {actual.compress}")

private def finalPattern (pat : String) : Json :=
  Json.mkObj [("finals", toJson [pat])]

private def p3 (args : List String) (expected : String) (status : UInt32 := 0) : IO Unit := do
  let actual ← result ("model" :: args) status
  unless (actual.getObjValAs? String "p3").toOption == some expected do
    throw (IO.userError s!"{args}: expected P3 {expected}, got {actual.compress}")

private def profiles (dir start : FilePath) : IO Unit := do
  let mini := dir / "mini.kore"
  let boolean := r#"hooked-sort SortB{} [hook{}("BOOL.Bool")]"#
  let integer := r#"hooked-sort SortN{} [hook{}("INT.Int")]"#
  let pick := r#"hooked-symbol Lblpick{SortX,SortY}(SortB{},SortX,SortY) : SortX
        [function{}(),total{}(),hook{}("KEQUAL.ite")]"#
  let number := r#"\dv{SortN{}}("1")"#
  let carries := "hook-at-declared-sort=hook-carries"
  let profile := fun (decls : List String) (initial : String) => do
    IO.FS.writeFile mini ("[]\nmodule MINI\n  sort SortS{} []\n  " ++
      String.intercalate "\n  " decls ++ "\nendmodule []")
    IO.FS.writeFile start initial
  let args := [mini.toString, "MINI", start.toString]
  profile [boolean, integer, pick] number
  for flag in [carries, "--fixed-defaults"] do
    p3 (args ++ [flag]) "yes"
    let actual ← result (args ++ [flag, "--verify"])
    unless (actual.getObjVal? "nomodel").isOk do throw (IO.userError actual.compress)
    p3 (args ++ [flag, "--deployed"]) "no"
  p3 (args ++ ["--deployed", "hook-at-declared-sort=rest"]) "yes"
  profile [boolean, integer, pick.replace "total{}()," ""] number
  p3 (args ++ [carries]) "yes"
  p3 (args ++ ["--deployed", carries]) "unknown" 3
  let safe := (pick.replace "{SortX,SortY}" "{SortX}").replace "SortY" "SortX"
  for (decls, initial) in [([boolean], r#"\dv{SortB{}}("true")"#), ([integer], number),
      ([boolean, integer], number), ([boolean, integer, safe], number)] do
    profile decls initial
    p3 (args ++ ["--deployed", carries]) "yes"
    expect (args ++ ["--verify", carries]) (finalPattern initial)

private def recursion (dir start : FilePath) : IO Unit := do
  let call := "peel{}(" ++ String.join (List.replicate 40 "succ{}(") ++ "zero{}()" ++
    String.join (List.replicate 41 ")")
  IO.FS.writeFile start call
  let args := ["RECURSIVE", start.toString, "functional-attribute-meaning=functional-axiom",
    "constructor-attribute-meaning=no-confusion"]
  let tiny := "tools/recursive.kore" :: args
  let zero := finalPattern "zero{}()"
  let bound := Json.mkObj [("unsupported", toJson "unsupported:search-bound")]
  for replay in [[], ["--verify"]] do
    expect (tiny ++ ["--eval-mode=cbv"] ++ replay) zero
  for mode in [[], ["--eval-mode=auto"], ["--eval-mode=step"]] do
    expect (tiny ++ mode ++ ["--verify"]) bound
  -- D-01 through D-03. The recursive definition contributes one indexed head.
  let many := dir / "many.kore"
  let base ← IO.FS.readFile "tools/recursive.kore"
  for count in [256, 257] do
    let extra := r#"  symbol f0{}() : Nat{} [function{}()]
  axiom{R} \equals{Nat{},R}(f0{}(), zero{}()) []
"# ++ String.join ((List.range (count - 2)).map fun i =>
      let name := "f" ++ toString (i + 1)
      "  symbol " ++ name ++ "{}(Nat{}) : Nat{} [function{}()]\n" ++
      "  axiom{R} \\equals{Nat{},R}(" ++ name ++ "{}(X:Nat{}), X:Nat{}) []\n")
    IO.FS.writeFile many (base.replace "endmodule" (extra ++ "endmodule"))
    for mode in ["auto", "cbv"] do
      let flags := many.toString :: args ++ ["--eval-mode=" ++ mode, "--verify"]
      IO.FS.writeFile start call
      expect flags (if count == 256 && mode == "auto" then bound else zero)
      if count == 257 then
        IO.FS.writeFile start "f0{}()"
        expect flags zero

private def priorities (dir start : FilePath) : IO Unit := do
  let table := dir / "priority.kore"
  let dv := fun (n : Int) => "\\dv{I{}}(\"" ++ toString n ++ "\")"
  let lookup := fun (n : Nat) => "lookup{}(" ++ dv n ++ ")"
  let header := r#"[]
module PRIORITY
  hooked-sort I{} [hook{}("INT.Int"), hasDomainValues{}()]
  symbol lookup{}(I{}) : I{} [function{}()]
  axiom{R} \implies{R}(\top{R}(), \equals{I{},R}(lookup{}(X:I{}), \dv{I{}}("-1"))) [owise{}()]
"#
  let rows := (List.range 1210).map fun i =>
    r#"  axiom{R} \implies{R}(\top{R}(), \equals{I{},R}("# ++ lookup i ++
      r#", \dv{I{}}("1"))) [priority{}("20")]"#
  IO.FS.writeFile table (header ++ String.intercalate "\n" rows ++ "\nendmodule []")
  for (key, expected) in [(1209, (1 : Int)), (1210, -1)] do
    IO.FS.writeFile start (lookup key)
    expect [table.toString, "PRIORITY", start.toString, "--eval-mode=cbv", "--verify"]
      (finalPattern (dv expected))

def run : IO Unit := IO.FS.withTempDir fun dir => do
  let c1 := "../semantics/kore/controls/c1-t409-alone/"
  let input := c1 ++ "start.kore"
  expect [c1 ++ "c1-t409-alone.kore", "C1-T409-ALONE", input, "--verify", "--fixed-defaults"]
    (finalPattern "Lblb{}()")
  let start := dir / "start.kore"
  profiles dir start
  recursion dir start
  priorities dir start
  let path := dir / "alias.kore"
  IO.FS.writeFile path "[] module M sort S{} [] alias bad{}() : S{} where X:S{} := X:S{} [] endmodule []"
  let entry := "kk:t419-alias-sentence"
  expect [path.toString, "M", input, "--verify"] (Json.mkObj [("refused", toJson entry)])
  let tsv := dir / "cases.tsv"
  IO.FS.writeFile tsv s!"alias\t{path}\tM\t{input}\tdefault\t\t200\trefused\t{entry}\n"
  let fields := (← invoke ["corpus", tsv.toString]).splitOn "\t"
  unless fields[1]? == some "pass" && fields[4]? == some "true" do
    throw (IO.userError s!"alias refusal: {fields}")

end CLIFixtures
