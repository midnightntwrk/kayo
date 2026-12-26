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

-- t396 (4) applies across readings to a tie of function equations.
-- A constructor equality or a lower priority alternative must not
-- produce this contradiction.
private def tie (lastAttrs extra : String) : Option End := do
  let decls := r#"  sort S{} []
  symbol a{}() : S{} [constructor{}()]
  symbol b{}() : S{} [constructor{}()]
  symbol f{}(S{}) : S{} [function{}(), total{}()]
  axiom{R} \exists{R} (Val:S{}, \equals{S{}, R} (Val:S{}, a{}())) [functional{}()]
  axiom{R} \exists{R} (Val:S{}, \equals{S{}, R} (Val:S{}, b{}())) [functional{}()]
  axiom{R} \implies{R} (\top{R}(), \equals{S{}, R} (f{}(X:S{}), a{}())) []
  axiom{R} \implies{R} (\top{R}(), \equals{S{}, R} (f{}(X:S{}), b{}())) "# ++ lastAttrs ++ "\n" ++ extra
  let .answer e true := CLI.evaluate (text decls) "TEST" "f{}(a{}())" [] (some 200) true | none
  return e

#guard (tie "[]" "").any fun
  | .noModel ids => ids.entries.contains "kk:t396-ctor-attribute-alone" &&
      ids.entries.contains "kk:t836-written-facts-no-denotation"
  | _ => false
#guard (tie "[]" r#"  axiom{R} \equals{S{}, R} (a{}(), b{}()) []"#).any fun e =>
  !(e matches .noModel ..)
#guard (tie r#"[priority{}("70")]"# "").any fun e => !(e matches .noModel ..)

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

private def substHostResult (attrs : String) : Option Builtin.Result := do
  let decls := r#"  sort SortKItem{} []
  sort SortExp{} []
  hooked-sort SortKVar{} [hook{}("KVAR.KVar")]
  hooked-sort SortInt{} [hook{}("INT.Int")]
  symbol inj{X,Y}(X) : Y [sortInjection{}()]
  symbol Lble{}() : SortExp{} [constructor{}(), functional{}()]
  hooked-symbol Lblsubst{S}(S, SortKItem{}, SortKItem{}) : S ["# ++ attrs ++ r#", hook{}("SUBSTITUTION.substOne")]
  axiom{R} \exists{R}(V:SortKItem{}, \equals{SortKItem{},R}(V:SortKItem{}, inj{SortInt{},SortKItem{}}(X:SortInt{}))) [subsort{SortInt{},SortKItem{}}()]
"#
  let req ← (Parser.request (text decls) "TEST" "Lble{}()").toOption
  let sig := req.signature
  let exp := KSort.app "SortExp" []
  let intSort := KSort.app "SortInt" []
  let item := Builtin.Collections.item
  let castInt := fun n => Pat.app (injection intSort item).head [.dv intSort n]
  let args := [.app ⟨"Lble", []⟩ [], castInt "0", castInt "1"]
  let call ← Builtin.call? sig ⟨"Lblsubst", [exp]⟩ args
  let rs : Readings := [
    ("substitution-variable-position", "variable-last"),
    ("binder-middle-variable-position", "variable-last"),
    ("substitution-uncovered-argument", "uncovered-no-value")
  ]
  return Builtin.Substitution.host sig rs call

#guard substHostResult "function{}(), total{}()" == some .unknown
#guard substHostResult "function{}(), functional{}()" == some .unknown
#guard substHostResult "function{}()" == some .undefined

private def diamondBranches (withMeetSubsort : Bool) : Option Bool := do
  let subMeet := if withMeetSubsort then
    r#"  axiom{R} \exists{R}(V:A{}, \equals{A{},R}(V:A{}, inj{M{},A{}}(X:M{}))) [subsort{M{},A{}}()]
  axiom{R} \exists{R}(V:B{}, \equals{B{},R}(V:B{}, inj{M{},B{}}(X:M{}))) [subsort{M{},B{}}()]
"#
  else ""
  let decls := r#"  sort M{} []
  sort A{} []
  sort B{} []
  sort S{} []
  symbol inj{X,Y}(X) : Y [sortInjection{}()]
  symbol m{}(M{}) : S{} [constructor{}(), functional{}()]
  symbol a{}(A{}) : S{} [constructor{}(), functional{}()]
  symbol b{}(B{}) : S{} [constructor{}(), functional{}()]
  symbol g{}(S{}) : S{} [constructor{}(), functional{}()]
  axiom{} \top{S{}}() [symbol-overload{}(g{}(),m{}())]
  axiom{} \top{S{}}() [symbol-overload{}(g{}(),a{}())]
  axiom{} \top{S{}}() [symbol-overload{}(g{}(),b{}())]
  axiom{R} \exists{R}(V:S{}, \equals{S{},R}(V:S{}, inj{A{},S{}}(X:A{}))) [subsort{A{},S{}}()]
  axiom{R} \exists{R}(V:S{}, \equals{S{},R}(V:S{}, inj{B{},S{}}(X:B{}))) [subsort{B{},S{}}()]
"# ++ subMeet
  let req ← (Parser.request (text decls) "TEST" "g{}(a{}(X:A{}))").toOption
  let sig := req.signature
  return OverloadPolicy.branches sig "a" "b"

#guard diamondBranches true == some false
#guard diamondBranches false == some true

open Lean Elab Command in
run_cmd
  let env ← getEnv
  for n in [`KoreLean.Exec.Context.groundRoundsChecked, `KoreLean.Exec.Normalize.groundRoundsChecked,
      `KoreLean.Exec.Reach.bfs] do
    if env.contains n then throwError "{n} is exposed"

end KoreLean.Quickwins
