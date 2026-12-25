import Lean.Elab.Command
import KoreLean.Boundary
import KoreLean.CLI
import KoreLean.Proofs.Normalize.Reduction

namespace KoreLean.Quickwins
open Exec.Refute

private def text (decls : String) : String := "[]\nmodule TEST\n" ++ decls ++ "\nendmodule []"

private def issues (decls : String) : List (Boundary.Clause × List String) :=
  match Parser.definition (text decls) with
  | .ok d => (Boundary.explain d "TEST").issues.map fun i => (i.clause, i.symbols)
  | .error _ => []

private def evaluated := r#"  sort S{} []
  symbol f{}(S{}) : S{} [anywhere{}()]
  symbol g{}(S{}) : S{} [function{}()]
  symbol a{}() : S{} [constructor{}(), functional{}()]
  symbol b{}() : S{} [constructor{}(), functional{}()]
"#

private def equated := issues (evaluated ++
  r#"  axiom{R} \and{R}(\equals{S{},R}(f{}(X:S{}), a{}()), \equals{S{},R}(a{}(), b{}())) []"#)

#guard equated.contains (.equatedConstructor, ["a"]) && equated.contains (.equatedConstructor, ["b"])

#guard (issues (evaluated ++
  r#"  axiom{R} \equals{S{},R}(\and{S{}}(f{}(a{}()), \top{S{}}()), b{}()) [anywhere{}()]"#)).all fun i =>
    i.1 != .equatedConstructor

#guard (issues (evaluated ++
  r#"  axiom{R} \and{R}(\equals{S{},R}(f{}(X:S{}), a{}()), \equals{S{},R}(g{}(Y:S{}), \or{S{}}(a{}(), b{}()))) []"#)).contains
    (.manyValuedRightSide, ["g", "or"])

private def cover (generators : String) := r#"  sort S{} []
  symbol c{}() : S{} [constructor{}(), functional{}()]
  symbol u{}() : S{} []
  axiom{R} \exists{R}(V:S{}, \equals{S{},R}(V:S{}, u{}())) [functional{}()]
  axiom{} \not{S{}}(\and{S{}}(u{}(), c{}())) []
  axiom{} \or{S{}}("# ++ generators ++ r#"\bottom{S{}}()) []"#

#guard (issues (cover "c{}(), ")).contains (.noJunkOmitsConstructor, ["u"])
#guard (issues (cover "c{}(), u{}(), ")).all fun i => i.1 != .noJunkOmitsConstructor

private def sets := r#"  sort SortS{} []
  sort SortKItem{} []
  hooked-sort SortC{} [concat{}(Lblcat{}()), element{}(Lblel{}()), hook{}("SET.Set"), unit{}(Lblnil{}())]
  symbol Lblr{}(SortC{}) : SortS{} []
  symbol Lbla{}() : SortKItem{} []
  symbol Lblb{}() : SortKItem{} []
  hooked-symbol Lblcat{}(SortC{}, SortC{}) : SortC{} [function{}(), hook{}("SET.concat"), idem{}()]
  hooked-symbol Lblel{}(SortKItem{}) : SortC{} [function{}(), functional{}(), hook{}("SET.element"), total{}()]
  hooked-symbol Lblnil{}() : SortC{} [function{}(), functional{}(), hook{}("SET.unit"), total{}()]
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblr{}(K0:SortC{}))) []
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lbla{}())) []
  axiom{R} \exists{R} (Val:SortKItem{}, \equals{SortKItem{}, R} (Val:SortKItem{}, Lblb{}())) []
  axiom{} \not{SortKItem{}} (\and{SortKItem{}} (Lbla{}(), Lblb{}())) []
"#

private def setLaw :=
  r#"  axiom{R} \implies{R} (\top{R}(), \equals{SortC{}, R} (Lblcat{}(K:SortC{}, K:SortC{}), K:SortC{})) [idem{}()]"#

private def otherLaw := r#"  axiom{R} \equals{SortKItem{}, R} (Lbla{}(), Lblb{}()) [idem{}()]"#

private def start := r#"Lblr{}(Lblcat{}(Lblel{}(Lbla{}()), Lblel{}(Lblb{}())))"#

private def answer (law : String) : String :=
  match CLI.evaluate (text (sets ++ law)) "TEST" start [] (some 200) true with
  | .answer e _ => CLI.render e
  | _ => ""

#guard answer setLaw == "nomodel = [\"kk:t35-set-concat-overlap\"]"
#guard answer otherLaw == "nomodel = [\"kk:t836-written-facts-no-denotation\"]"

private def request (law : String) : Request :=
  match Parser.request (text (sets ++ law)) "TEST" start with
  | .ok x => { x with writtenCensus := [x.start] }
  | .error _ => default

private def kept (c : Convention) (law : String) : Bool :=
  (c.unwritten (request law)).signature.axioms.length == (request law).signature.axioms.length

#guard !kept .setIdempotency setLaw
#guard kept .setIdempotency otherLaw

#guard Convention.all.all fun c =>
  let bare := c.without (request setLaw)
  if bare.definition == (request setLaw).definition then
    bare.writtenCensus == [(request setLaw).start]
  else
    bare.writtenCensus.isEmpty

open Lean Elab Command in
run_cmd
  let env ← getEnv
  for n in [`KoreLean.Exec.Context.groundRoundsChecked, `KoreLean.Exec.Normalize.groundRoundsChecked,
      `KoreLean.Exec.Reach.bfs] do
    if env.contains n then throwError "{n} is exposed"

end KoreLean.Quickwins
