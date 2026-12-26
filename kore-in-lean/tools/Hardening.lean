import KoreLean.Proofs.RowWitness
import KoreLean.Proofs.Scope.Lookup
import KoreLean.Rulings.Catalogue
import KoreLean.Registry.Witness

namespace KoreLean.Hardening
open Exec Exec.Context Rulings

private def s := KSort.app "S" []
private def head (name : String) : Head := ⟨name, []⟩
private def call (name : String) : Pat := .app (head name) []
private def pair (p : Pat) := Pat.app (head "pair") [p, p]
private def symbol (n attr : String) : Sentence :=
  .symbol ⟨n, [], [], s, false, [call attr]⟩
private def request : Request :=
  { definition := ⟨[], [⟨"M", [.sortDecl ⟨"S", [], false, []⟩,
      symbol "f" "function", symbol "g" "function", symbol "a" "constructor",
      symbol "b" "constructor", .ax ⟨[], .top s, [call "owise"]⟩], []⟩]⟩
    root := "M", start := call "f", writtenCensus := [call "f"]
    readings := [(Point.constructorMeaning.key, "no-confusion")] }

private def eqn (name : String) (rhs : Pat) (rank : Option Int := none)
    (premise : Option Pat := none) : Equation :=
  ⟨head name, [], rhs, premise, rank⟩

private def context (es : List Equation) (mode : EvalMode := .cbv) : Context :=
  let ctx := Context.make request Builtin.defaultHost
  { ctx with info := { ctx.info with
      evalMode := mode
      equationTable := .mk fun _ => es.foldr (Equation.insertEquation {}) {} } }

private def padded (n : Nat) (mode : EvalMode) : Context :=
  context (eqn "f" (call "a") :: (List.range (n-1)).map fun i =>
    eqn ("dummy" ++ toString i) (call "a")) mode

-- D-01 through D-03
#guard !(padded 256 .auto).groundMode
#guard (padded 257 .auto).groundMode
#guard (padded 257 .auto).normalizeChecked (call "f") == some (call "a")
#guard (padded 257 .cbv).normalizeChecked (call "f") == some (call "a")

private def cut {α : Type} (m : GroundM α) (work output : Nat) (reason : GroundCut) : Bool :=
  match m.run { work, output } with
  | .error e => e == reason
  | .ok _ => false

-- D-04
private def chain := context ((List.range 24).map fun i => eqn (toString i) (call (toString (i+1))))
#guard match (chain.groundRoundsM 100 4 8 (call "0")).run ⟨100, 100, false⟩ with
  | .ok (p, a) => p == call "24" && a.work < 60 && a.output < 40
  | _ => false
#guard cut (chain.groundRoundsM 100 4 8 (call "0")) 30 100 .work
#guard cut (chain.groundRoundsM 100 4 8 (call "0")) 100 30 .output
#guard cut (chain.groundRoundsM 100 0 8 (call "0")) 100 100 .depth
#guard cut (chain.groundRoundsM 100 4 2 (call "0")) 100 100 .rounds

-- D-05 and D-06
#guard (context [eqn "f" (pair (call "f"))]).normalizeChecked (call "f") == some (call "f")
private def cycle := context [eqn "f" (pair (call "g")), eqn "g" (pair (call "f"))]
#guard cut (cycle.groundRoundsM 100 30 256 (call "f")) 10000 200 .output
#guard cut (cycle.groundRoundsM 100 30 256 (call "f")) 100 10000 .work

-- D-07
private def x : Var := ⟨"X", s, false⟩
private def tree (n : Nat) := (List.range n).foldl (fun p _ => pair p) (call "a")
private def huge := tree 30
#guard (tree 8).fits 1000 && !(pair (tree 8)).fits 1000
#guard cut (instantiateChecked 1000 [(x, tree 8)] (pair (.var x))) 100 2000 .output
#guard cut (instantiateChecked 2000 [(x, tree 8)] (pair (.var x))) 100 1000 .output
#guard cut (instantiateChecked 1000 [(x, huge)] (pair (.var x))) 100 2000 .output
#guard substCost (fun _ => some huge) (.bind .ex s x (.var x)) 2 == some 0

-- D-08
private def guarded := context [eqn "f" (call "a") (some 1) (some (.top s)),
  eqn "f" (call "b") (some 2)]
#guard cut (guarded.groundRoundsM 100 1 10 (call "f")) 100 100 .depth

private def nestedGuard := context [eqn "g" (call "f"),
  eqn "f" (call "a") (some 1) (some (.top s)), eqn "f" (call "b") (some 2)]
#guard match (nestedGuard.groundRoundsM 100 2 3 (call "g")).run ⟨100, 100, false⟩ with
  | .ok (p, a) => p == call "a" && !a.truncated
  | .error _ => false
#guard cut (nestedGuard.groundRoundsM 100 2 3 (call "g")) 10 100 .work
#guard cut (nestedGuard.groundRoundsM 100 2 3 (call "g")) 100 13 .output

namespace Countdown

private def boolSort := KSort.app "B" []
private def hook (key : String) := Pat.app (head "hook") [.lit key]
private def int (n : Nat) := Pat.dv s (toString n)
private def unary (name : String) (p : Pat) := Pat.app (head name) [p]
private def entry := call "entry"

private def branch (arg : Pat) := Pat.app (head "ite") [
  .app (head "le") [arg, int 0], int 7, unary "next" (.app (head "sub") [arg, int 1])]

private def countdown (n : Nat) : Context :=
  let names := ["down", "step1", "step2", "step3", "next", "opaque"]
  let attrs := [call "function", call "functional"]
  let decls := [
    Sentence.sortDecl ⟨"S", [], true, [hook "INT.Int"]⟩,
    .sortDecl ⟨"B", [], true, [hook "BOOL.Bool"]⟩,
    symbol "entry" "function",
    .symbol ⟨"le", [], [s,s], boolSort, true, hook "INT.le" :: attrs⟩,
    .symbol ⟨"sub", [], [s,s], s, true, hook "INT.sub" :: attrs⟩,
    .symbol ⟨"ite", [], [boolSort,s,s], s, true, hook "KEQUAL.ite" :: attrs⟩] ++
    names.map fun name => .symbol ⟨name, [], [s], s, false, attrs⟩
  let r : Request :=
    { definition := ⟨[], [⟨"M", decls, []⟩]⟩, root := "M", start := entry,
      readings := [(Point.functional.key, "functional-axiom")], evalMode := .cbv }
  let cache := Builtin.Equality.prepare r.signature r.readings
  let ctx := contextFor (fun _ => (Builtin.defaultPlugin.combine (Builtin.Equality.plugin cache)).host) r
  let arg := Pat.var x
  let step := fun (name : String) (rhs : Pat) => Equation.mk (head name) [arg] rhs none none
  let es := [eqn "entry" (unary "down" (int n)), step "down" (unary "step1" arg),
    step "step1" (unary "step2" arg), step "step2" (unary "step3" arg),
    step "step3" (branch arg), step "next" (unary "down" arg)]
  { ctx with info := { ctx.info with
    equationTable := .mk fun _ => es.foldr (Equation.insertEquation {}) {} } }

#guard
  let l := groundLimits entry
  match ((countdown 384).groundEvalM l.cap l.depth none {} entry).run ⟨l.work, l.output, false⟩ with
  | .ok (p, a) => a.truncated && p == branch (int 185)
  | .error _ => false
#guard (countdown 255).normalizeChecked entry == some (int 7)
#guard (countdown 384).normalizeChecked entry == some (int 7)
#guard cut ((countdown 384).groundRoundsM 100 1 2
  (.app (head "ite") [.dv boolSort "true", int 7, int 8])) 100 100 .depth

private def shared := (List.range 64).foldl (fun p _ => unary "step1" p) (int 1)
private def frame := GroundFrame.bind {} [shared] 131
private def testCall (cap : Nat) :=
  let args := [Pat.var x, .var x]
  let e : Equation := ⟨head "down", [.var x], .app (head "sub") args,
    some (.cmp .eq s s (.var x) (.var x)), none⟩
  (countdown 0).groundCallM frame (fun _ _ => pure (.top s)) cap e.head [shared] e

#guard match (testCall 131).run ⟨10, 8, false⟩ with
  | .ok (some (_, q), a) => a.output == 0 && q == .app (head "sub") [shared, shared]
  | _ => false
#guard cut (testCall 130) 10 8 .output
#guard cut (testCall 131) 10 7 .output
#guard cut (groundPremiseM pure frame.sizes 130 [(x, shared)]
  (some (.cmp .eq s s (.var x) (.var x)))) 10 8 .output
#guard substCost (fun _ => some shared) (.bind .ex s x (.var x)) 2 frame.sizes == some 0

private def pick := Pat.app (head "ite") [.dv boolSort "true", shared, int 8]
#guard match ((countdown 0).chooseBranchM pure pick).run ⟨10, 2, false⟩ with
  | .ok (.selected q, a) => q == shared && a.output == 0
  | _ => false

private def heldBranch (cond : Pat) :=
  Pat.app (head "ite") [.app (head "le") [cond, int 0], int 7, int 8]
private def oneHeld := heldBranch (unary "opaque" (int 1))
#guard match ((countdown 0).chooseBranchM pure oneHeld).run ⟨10, 2, false⟩ with
  | .ok (.residual q, a) => q == oneHeld && a.output == 1
  | _ => false
#guard match ((countdown 0).chooseBranchM pure (int 7)).run ⟨10, 2, false⟩ with
  | .ok (.ordinary, a) => a.output == 2
  | _ => false

private def heldTower := (List.range 24).foldl (fun p _ => heldBranch p) (unary "opaque" (int 1))
#guard match ((countdown 0).groundEvalM 1000 200 none {} heldTower).run ⟨400, 400, false⟩ with
  | .ok (q, a) => q == heldTower && !a.truncated
  | .error _ => false
#guard (countdown 0).normalizeChecked heldTower == some heldTower
#guard match ((countdown 0).groundRootM frame (fun _ => pure) 131 pick).run ⟨10, 1, false⟩ with
  | .ok (q, a) => q == shared && a.output == 0
  | _ => false
#guard match ((countdown 0).groundEvalM 131 1 none frame shared).run ⟨1, 0, false⟩ with
  | .ok (q, a) => q == shared && a.work == 0 && !a.truncated
  | _ => false

end Countdown

-- D-09 through D-12
private def select (es : List Equation) :=
  Equation.uniqueMatch id Equation.rank es (fun e => some e.rhs)
private def a := eqn "f" (call "a")
private def b := eqn "f" (call "b")
#guard select [] == .NoMatch
#guard select [a, a] == .Unique (call "a")
#guard select [a, b] == .Conflict
#guard select [a, { b with rank := some 1 }] == .Unique (call "a")
#guard select [a, { b with rank := some 1 }, b] == .Conflict
private def conflict := context [a, b]
#guard (conflict.splitCall id (head "f") [] [a, b]).isSome
#guard conflict.equationRoot id 100 (call "f") == call "f"
#guard cut (conflict.groundRoundsM 100 8 10 (call "f")) 100 100 .conflict
#guard Equation.heldChoice conflict.sig [((0,0,1), call "a"), ((0,0,1), call "b")] == .Conflict

private def prio (n : Nat) : Pat := .app (head "priority") [.lit (toString n)]
private def twice : Formula := ⟨[], .cmp .eq s s (call "f") (call "a"), [prio 40, prio 60]⟩
private def once : Formula := ⟨[], .cmp .eq s s (call "f") (call "b"), [prio 40]⟩
private def smaller : Readings := [(Point.multiple.key, "priority-smaller")]
private def larger : Readings := [(Point.multiple.key, "priority-larger")]
private def rankUnder (rs : Readings) (f : Formula) :=
  (Equation.equation? (selected rs) f).map (·.rank)
#guard rankUnder [] twice == some none
#guard rankUnder smaller twice == some (some 40) && rankUnder larger twice == some (some 60)
#guard rankUnder smaller once == some (some 40) && rankUnder [] once == some (some 40)
#guard [twice, once].all fun f => rankUnder smaller f == some (EquationOrder.number? smaller f)
private def rankedPeers (rs : Readings) :=
  select ([twice, once].filterMap (Equation.equation? (selected rs)))
#guard rankedPeers smaller == .Conflict
#guard rankedPeers larger == .Unique (call "a")

#guard conflict.groundOutcome (call "f") matches .conflict
#guard match (context [a, { b with rank := some 1 }]).groundOutcome (call "f") with
  | .stable q => q == call "a"
  | _ => false
#guard !GroundCut.conflict.exhausted &&
  [GroundCut.work, .output, .depth, .rounds, .blocked 0 0].all (·.exhausted)

-- D-13 and D-14
open Builtin BinaryFloat
private def fp (k : Int) : FPNumber := ⟨53, 11, .finite false 1 k⟩
#guard [1000000000, -1000000000].all fun k =>
  (rootCandidate? ⟨53,11⟩ 1 k 2).isNone && (root [] (fp k) 2).isNone &&
  (power [] (fp k) (fp 0)).isNone && (power [] (fp 0) (fp k)).isNone
#guard (power [] (fp 1000) (fp 15)).isNone
#guard (root [] (fp 0) 1000000000).isSome

-- D-15
private def cached : HostCompiler := fun r =>
  let cache := Equality.prepare r.signature r.readings
  fun _ _ _ => if cache.separate (head "a") (head "b") then .undefined else .unknown
private def observe (r : Request) :=
  let ctx := contextFor cached r
  ctx.host ctx.sig ctx.readings default
private def bareRequest := Refute.Convention.constructorApart.without request
#guard observe request == .undefined && observe bareRequest == .unknown
#guard bareRequest.writtenCensus == request.writtenCensus
#guard (Refute.Convention.rewritten request fun _ => none).writtenCensus.isEmpty

-- D-16
private def empty : Request := ⟨⟨[], []⟩, "M", call "a", [], [], .auto⟩
example : Registry.Ticket "unsupported:mint-width" := (Registry.ticket_iff _).mp (by decide)
example (b : Backend) (std : Standard) : ¬ Applicable b std empty "unsupported:mint-width" := by
  intro h
  generalize he : "unsupported:mint-width" = id at h
  cases h with
  | search _ valid =>
    have failed : (P1.refusal empty).isSome = true := by decide
    rw [(P1.refusal_none _).mpr valid] at failed
    contradiction
  | gap _ _ _ _ site =>
    cases site with
    | priority => contradiction
    | application p k mem found =>
      cases p <;> try contradiction
      rename_i h args
      have absent : Gaps.hook empty.signature h = none := by
        have table : empty.signature.symbols = {} := rfl
        simp [Gaps.hook, table]
      simp [Gaps.gap?, show (make empty (b.host empty)).sig = empty.signature from rfl, absent] at found
  | _ => contradiction

-- D-17
private def foreign : Gaps.GapSource :=
  ⟨"[] module M sort S{} [] symbol a{}() : S{} [] axiom{} \\rewrites{S{}}(\\or{S{}}(a{}(),a{}()),a{}()) [owise{}()] endmodule []", "a{}()"⟩
#guard match Parser.RuleAliases.read foreign.text "M" foreign.initial [] with
  | .ok (.accepted _ y) =>
    let actual := { y with evalMode := .cbv }
    Gaps.sourceMatches foreign actual &&
      Gaps.findGap foreign (cached actual) actual [] == some ⟨.priorityOffForm, none⟩
  | _ => false
#guard Gaps.priority foreign.text request
#guard !(Gaps.sourceMatches foreign request)
#guard (Gaps.findGap foreign (cached request) request []).isNone

-- D-18 through D-20
open Registry
private def policy (name : String) : Parameter :=
  ⟨⟨"test","kk:test"⟩, none, ["a","b"], .policy name ["a","b"]⟩
#guard !(policy "future-policy").wellFormed
#guard (policy "future-policy").executionDefault?.isNone
#guard resolve (policy "future-policy") [] true matches .openPoint _
#guard wellFormed parameters && accepts parameters (executionDefaults parameters)
#guard parameters.all fun p =>
  match p.decision with
  | .policy name picks =>
    (executionDefaults parameters).lookup p.point.key == some name &&
      decide (resolve p [] true = .consult name picks)
  | _ => true
#guard parameters.all fun p =>
  match p.decision with
  | .policy _ (v :: _) =>
    let rs := [(p.point.key, v)]
    (withDefaults parameters rs).lookup p.point.key == some v && decide (resolve p rs true = .given v)
  | _ => true
#guard executablePolicies.all fun n =>
  let p := policy n
  let rs := [(p.point.key, "b")]
  (withDefaults [p] rs).lookup p.point.key == some "b" && decide (resolve p rs true = .given "b")

end KoreLean.Hardening

-- D-24
namespace KoreLean.Hardening.GroundTests
open Exec

private def rule (lhs rhs : Pat) (priority : Int := 10) : Sentence :=
  .ax ⟨[], .bin .rewrites s lhs rhs, [.app (head "priority") [.lit (toString priority)]]⟩

private def graph (rules : List Sentence) (blocks := true) : Request :=
  { definition := ⟨[], [⟨"M", rules, []⟩]⟩
    root := "M", start := call "a"
    readings := [(Point.blocking.key,
      if blocks then "applied-blocks" else "undefined-rhs-does-not-block")] }

example (x : Request) (p : Pat) : Ground.indexedStep x p = Ground.step x p :=
  Ground.indexedStep_apply x p

private def agrees (x : Request) (p : Pat) (expected : Expansion) : Bool :=
  match Ground.indexedStep x p with
  | .ok result => result == expected && result == Ground.expand x.readings x.signature.rules p
  | .error _ => false

private def dead := rule (call "a") (.bot s)
private def live := rule (call "a") (call "b") 20
#guard agrees (graph [live]) (call "b") ⟨[call "b"], []⟩
#guard agrees (graph [live, dead]) (call "a") ⟨[], []⟩
#guard agrees (graph [live, dead] false) (call "a") ⟨[], [call "b"]⟩
#guard agrees (graph [dead] false) (call "a") ⟨[call "a"], []⟩
#guard agrees (graph [dead, rule (call "a") (call "b")]) (call "a") ⟨[], [call "b"]⟩
#guard agrees (graph (["b", "c", "b", "d", "c"].map fun n => rule (call "a") (call n)))
  (call "a") ⟨[], [call "b", call "c", call "d"]⟩
#guard agrees (graph [live, rule (call "a") (call "c") 0, rule (call "a") (call "d") 7])
  (call "a") ⟨[], [call "c"]⟩
#guard (priority? [.app (head "priority") [.lit "-3"]]).isNone
#guard agrees (graph [rule (call "a") (call "b") 0, rule (call "a") (call "c") (-3),
    rule (call "a") (call "d") 7]) (call "a") ⟨[], [call "b", call "c"]⟩

private def collision := Pat.app ⟨"a", [s]⟩ []
private def mixed := graph [live, rule collision (call "c") 0]
#guard collision != call "a" && fingerprint collision == fingerprint (call "a")
#guard agrees mixed (call "a") ⟨[], [call "b"]⟩
#guard Ground.indexedStep mixed collision matches .error (.unsupported "unsupported:invariant-off-sort")
#guard agrees (graph [live, rule (call "a") collision, rule collision (call "c") 0])
  collision ⟨[], [call "c"]⟩
#guard agrees (graph [rule (call "a") collision, rule (call "a") (call "a"),
    rule (call "a") collision]) (call "a") ⟨[], [collision, call "a"]⟩

private def node (i : Nat) := call (toString i)

private def linear (n : Nat) : Bool :=
  let x := { graph ((List.range n).map fun i => rule (node i) (node (i+1))) with start := node 0 }
  let index := Ground.buildIndex x
  let step := Ground.step x
  let keys := Ground.pool x
  keys.length == n+1 &&
    keys.foldl (fun visits p => visits + (index.bucket p).length) 0 == n &&
    (List.range n).all (fun i => match step (node i) with
      | .ok e => e == ⟨[], [node (i+1)]⟩
      | .error _ => false) &&
    match step (node n) with
    | .ok e => e == ⟨[node n], []⟩
    | .error _ => false

private def cost (n : Nat) : IO Nat := do
  let before ← IO.getNumHeartbeats
  unless linear n do throw <| IO.userError s!"indexed ground chain failed at {n} rules"
  return (← IO.getNumHeartbeats) - before

#eval do
  let small ← cost 128
  let large ← cost 512
  unless small > 0 && large < 6 * small do
    throw <| IO.userError s!"ground chain heartbeats grew from {small} to {large} for 4× rules"

private def constructorsText (rules : List Sentence) :=
  [.sortDecl ⟨"S", [], false, []⟩, symbol "a" "constructor",
    symbol "b" "constructor", symbol "c" "constructor"] ++ rules

private def constructors (rules : List Sentence) : Request :=
  { definition := ⟨[], [⟨"M", constructorsText rules, []⟩]⟩
    root := "M", start := call "a", readings := [(Point.cardinality.key, "one-value")] }

private def move (lhs rhs : Pat) : Sentence := .ax ⟨[], .bin .rewrites s lhs rhs, []⟩

private def edge (src dst : String) : RowWitness :=
  ⟨⟨call src, ⟨[], [call dst]⟩⟩, .ground (some 50)⟩

private def leaf (src dst : String) : Row := ⟨call src, ⟨[call dst], []⟩⟩
private def ab := move (call "a") (call "b")
private def abcRules := [ab, move (call "b") (call "c")]
private def abc := constructors abcRules
private def pathRows := [edge "a" "b", edge "b" "c", ⟨leaf "c" "c", .ground none⟩]

-- D-25
#guard (checkWitnessGraph abc ⟨pathRows, [2, 1, 0]⟩).isSome
#guard (checkWitnessGraph abc ⟨pathRows, []⟩).isNone
#guard (checkWitnessGraph abc ⟨pathRows, [2, 1]⟩).isNone
#guard (checkWitnessGraph abc ⟨pathRows, [2, 1, 0, 3]⟩).isNone

-- D-26
private def idle := constructors []
private def stopAt (name : String) : RowWitness := ⟨leaf name name, .stationary⟩
private def stops := [stopAt "a", stopAt "b"]
#guard (checkWitnessGraph idle ⟨stops, [1]⟩) == some [leaf "a" "a"]
#guard (checkWitnessGraph idle ⟨stops, [1, 0]⟩).isNone
#guard !(checkLocal abc s [] (stopAt "a"))

-- D-27
private def loopRequest := constructors [ab, move (call "b") (call "a")]
private def loopGraph : WitnessGraph := ⟨[edge "a" "b", edge "b" "a"], [1, 0]⟩
#guard (checkWitnessGraph loopRequest loopGraph).map outputs == some []

-- D-28
private def ref (i : Nat) : RowWitness := ⟨leaf "a" "a", .discharged [i]⟩
#guard (checkWitnessGraph idle ⟨[stopAt "a", ref 0], [0]⟩).isSome
#guard (checkWitnessGraph idle ⟨[ref 0], [0]⟩).isNone
#guard (checkWitnessGraph idle ⟨[ref 1, stopAt "a"], [1]⟩).isNone
#guard (checkWitnessGraph idle ⟨[stopAt "a", ref 1], [1]⟩).isNone

-- D-29
private def summary := leaf "a" "c"
private def compressed : WitnessGraph := ⟨pathRows ++ [⟨summary, .discharged [2, 1, 0]⟩], [0]⟩
#guard checkWitnessGraph abc compressed == some [summary]
#guard !replayRow (Ground.step abc) summary
#guard !(checkLocal abc s (pathRows.reverse.map RowWitness.row)
  ⟨leaf "a" "b", .discharged [2, 1, 0]⟩)
#guard !(checkLocal abc s (pathRows.reverse.map RowWitness.row)
  ⟨summary, .discharged [2, 0]⟩)

private theorem abcSig : abc.signature =
    { Signature.ofSentences (constructorsText abcRules) with
      writtenStart := some abc.start, writtenCensus := [], predicateRequires := none } := by
  simp [abc, constructors, Request.signature, Signature.ofModule, Definition.scope,
    KModule.imports, constructorsText, abcRules, symbol, ab, move, selected]

private theorem abcSort : abc.signature.result? abc.start = some s := by
  change abc.signature.result? (.app (head "a") []) = _
  rw [Signature.result?, Signature.profile?, abcSig, Signature.lookup_symbol]
  rfl

private def link (src dst : String) : Rule :=
  ⟨[], s, call src, call dst, [], none, none⟩

private theorem links : abc.signature.rules = [link "a" "b", link "b" "c"] := by
  rw [Signature.rules, Signature.axioms, abcSig, Signature.sentences_ofSentences]
  rfl

private theorem abcWrites : writable abc [call "a", call "b", call "c"] = true := by
  simp only [writable, List.all_cons, call, P1.patternOK, Pat.every, Pat.fold,
    P1.nodeOK, Signature.result?, Signature.profile?, abcSig, Signature.lookup_symbol]
  rfl

private theorem abcSupported : Ground.supports abc s = true := by
  unfold Ground.supports
  apply decide_eq_true
  refine ⟨abcSort, rfl, ?_, ?_, .head _, ?_, ?_, ?_⟩
  · rw [links]
    decide
  · rw [unopposed, abcSig, Signature.sentences_ofSentences]
    rfl
  · change Ground.tree abc.signature s (.app (head "a") []) = true
    simp only [Ground.tree, Ground.declared, Signature.declarations, Signature.profile?,
      abcSig, Signature.lookup_symbol, Signature.sentences_ofSentences]
    rfl
  · rw [links]
    simp only [List.all_cons, Ground.supportedRule, Rule.lhs, link, Option.getD, call,
      Ground.tree, Ground.declared, Signature.declarations, Signature.profile?,
      abcSig, Signature.lookup_symbol, Signature.sentences_ofSentences]
    rfl
  · rw [Ground.pool, links]
    exact abcWrites

private theorem compressed_checked : checkWitnessGraph abc compressed = some [summary] := by
  have localGround (prior : Certificate) (r : Row) (rank : Option Int) :
      checkLocal abc s prior ⟨r, .ground rank⟩ = checkGroundRow abc s r rank := rfl
  have writes : writable abc [call "c"] = true :=
    List.all_eq_true.mpr fun _ h => List.all_eq_true.mp abcWrites _ (.tail _ (.tail _ h))
  simp only [checkWitnessGraph, abcSort, compressed, pathRows, edge, List.cons_append,
    List.nil_append, Option.bind_eq_bind, Option.bind_some, checkStore, checkStoreWith,
    localGround, checkGroundRow, abcSupported, Ground.pool, links]
  change (if graphShape abc.start [summary] && writable abc [call "c"] then some [summary] else none) = _
  rw [writes]
  rfl

theorem compressed_replay_rejected : replayRow (Ground.step abc) summary = false := by
  rw [replayRow, Ground.step, Ground.pool, links]
  rfl

theorem compressed_sound (std : Standard) (w : Frame) (hw : w.Realizes std abc)
    (ρ : Valuation w.M) (sorted : ρ.Sorted w.sig KSort.var) : SoundRow w s ρ summary :=
  (checkWitnessGraph_rows std compressed_checked).2.2 w hw s abcSort ρ sorted summary (.head _)

theorem compressed_p2 (std : Standard) : P2 std abc [call "c"] :=
  (checkWitnessGraph_sound (std := std) compressed_checked).2

-- D-30
private def fork := constructors [ab, move (call "a") (call "c")]
private def peers (rank : Int) : RowWitness :=
  ⟨⟨call "a", ⟨[], [call "c", call "b", call "b"]⟩⟩, .ground (some rank)⟩
#guard checkLocal fork s [] (peers 50)
#guard !(checkLocal fork s [] (edge "a" "b"))
#guard !(checkLocal fork s [] (peers 20))
#guard !(checkLocal abc s [] (peers 50))

end KoreLean.Hardening.GroundTests
