import tools.Images

open KoreLean KoreLean.Rulings

namespace Elaboration
open Rulings

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

def control (id : String) : IO (String × String × String) := do
  let dir := "../semantics/kore/controls/" ++ id ++ "/"
  let text ← IO.FS.readFile (dir ++ id ++ ".kore")
  let some line := (text.splitOn "\n").find? (·.startsWith "module ") | fail "module name"
  let [_,root] := line.splitOn " " | fail "module line"
  return (text, root, ← IO.FS.readFile (dir ++ "start.kore"))

def mutate (text old new : String) : IO String := do
  unless (text.splitOn old).length == 2 do fail s!"mutation site {old}"
  return text.replace old new

def extend (text extra : String) : IO String := mutate text "endmodule" (extra ++ "\nendmodule")

/-- Every end must replay. -/
def answer (label text root start : String) (rs : Readings) : IO End := do
  match CLI.evaluate text root start rs (some 200) true with
  | .answer e true =>
    IO.println s!"{label}  {CLI.render e}"
    return e
  | .answer e false => fail s!"{label} no replay of {CLI.render e}"
  | .error kind msg => fail s!"{label} {kind} {msg}"
  | .exhausted => fail s!"{label} exhausted"

def expect (label : String) (ok : Bool) : IO Unit :=
  unless ok do fail s!"{label} failed"

def elaborated (text root start : String) (rs : Readings) : IO Request := do
  match Parser.RuleAliases.read text root start rs with
  | .ok (.accepted _ x) => return x
  | _ => fail "request withheld"

def written (text root start : String) (rs : Readings) : IO Request := do
  let .ok x := Parser.request text root start rs | fail "bad request"
  return x

def name (n : String) : Pat := .app ⟨n,[]⟩ []
def a := name "Lbla"
def b := name "Lblb"
def s := KSort.app "SortS" []

def aliasNestedCycle : IO Unit := do
  let (text,root,start) ← control "c91-alias-applied"
  let rs ← readings []
  let nested ← extend text "  axiom{} back{SortS{}}(Lbla{}(), id{SortS{}}(Lblb{}())) []"
  let direct ← extend text "  axiom{} back{SortS{}}(Lbla{}(), Lblb{}()) []"
  for (label,body) in [("aliasNestedCycle",nested),("aliasNestedCycle direct",direct)] do
    let x ← elaborated body root start rs
    expect (label ++ " rules") (x.signature.rules.map (fun r => (r.writtenLeft,r.rhs)) == [(a,b),(b,a)])
    expect label ((← answer label body root start rs) == .finals [])

def aliasLabel : IO Unit := do
  let (text,root,_) ← control "c91-alias-applied"
  let rs ← readings []
  let labelled ← mutate text "\\rewrites{A} (X:A, Y:A) []" "\\rewrites{A} (X:A, Y:A) [label{}(\"foo\")]"
  let original ← elaborated text root "Lbla{}()" rs
  let x ← elaborated labelled root "Lbla{}()" rs
  expect "aliasLabel rules" (x.signature.rules == original.signature.rules && x.signature.rules.length == 1)
  expect "aliasLabel" ((← answer "aliasLabel" labelled root "Lbla{}()" rs) == .finals [b])

def aliasUnusedSortParameter : IO Unit := do
  let (text,root,_) ← control "c91-alias-applied"
  let rs ← readings []
  let body ← mutate text "axiom{} back{SortS{}}" "axiom{R} back{SortS{}}"
  let x ← elaborated body root "Lbla{}()" rs
  expect "aliasUnusedSortParameter rules"
    (x.signature.rules.map (fun r => (r.params,r.ty,r.writtenLeft,r.rhs)) == [(["R"],s,a,b)])
  expect "aliasUnusedSortParameter" ((← answer "aliasUnusedSortParameter" body root "Lbla{}()" rs) == .finals [b])

def third : String := r#"  symbol Lblc{}() : SortS{} []
  axiom{R} \exists{R} (Val:SortS{}, \equals{SortS{}, R} (Val:SortS{}, Lblc{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lbla{}(), Lblc{}())) []
  axiom{} \not{SortS{}} (\and{SortS{}} (Lblb{}(), Lblc{}())) []"#

def aliasPriorityRefusal : IO Unit := do
  let (text,root,start) ← control "c91-alias-applied"
  let rs ← readings []
  let refusal := End.refused "kk:t409-priority-not-numeral"
  let aliases ← extend text (third ++ "\n  axiom{} fwd{SortS{}}(Lbla{}(), Lblc{}()) [priority{}(\"bad\")]")
  let explicit ← extend (← mutate text "axiom{} back{SortS{}}(Lblb{}(), Lbla{}()) []"
      "axiom{} \\rewrites{SortS{}}(Lbla{}(), Lblb{}()) []")
    (third ++ "\n  axiom{} \\rewrites{SortS{}}(Lbla{}(), Lblc{}()) [priority{}(\"bad\")]")
  expect "aliasPriorityRefusal explicit" ((← answer "aliasPriorityRefusal explicit" explicit root "Lbla{}()" rs) == refusal)
  for initial in [start,"Lbla{}()"] do
    expect "aliasPriorityRefusal" ((← answer "aliasPriorityRefusal" aliases root initial rs) == refusal)

def aliasSetFormal : IO Unit := do
  let (text,root,start) ← control "c91-alias-applied"
  let rs ← readings []
  let body ← mutate text "fwd{A}(X:A, Y:A) := \\rewrites{A} (X:A, Y:A)"
    "fwd{A}(@U:A, Y:A) := \\rewrites{A} (@U:A, Y:A)"
  let formal := fun (source : String) => do
    let x ← written source root start rs
    let some (xs,rhs) := x.signature.sentences.findSome? fun
        | .aliasDecl d (.app _ xs) rhs => if d.name == "fwd" then some (xs,rhs) else none
        | _ => none
      | fail "aliasSetFormal declaration"
    return Parser.RuleAliases.elementFormals xs && Parser.RuleAliases.forwards xs rhs
  expect "aliasSetFormal forwarding" ((← formal text) && !(← formal body))
  expect "aliasSetFormal reader" (Parser.RuleAliases.read body root start rs matches
    .ok (.halted _ (.unsupported "unsupported:alias")))
  expect "aliasSetFormal" ((← answer "aliasSetFormal" body root start rs) ==
    .unsupported "unsupported:alias")
  expect "aliasSetFormal element formal" ((← answer "aliasSetFormal element formal" text root start rs) ==
    .finals [b])

def aliasMixedExpansion : IO Unit := do
  let (text,root,start) ← control "c91-alias-applied"
  let rs ← readings []
  let body ← extend text (r#"  alias cond{A}(A, A, A) : A where cond{A}(X:A, Y:A, Z:A) := \rewrites{A} (\and{A}(X:A, Z:A), Y:A) []"# ++
    "\n  axiom{} cond{SortS{}}(Lblb{}(), Lbla{}(), Lblb{}()) []")
  expect "aliasMixedExpansion reader" (Parser.RuleAliases.read body root start rs matches
    .ok (.halted _ (.unsupported "unsupported:alias")))
  expect "aliasMixedExpansion" ((← answer "aliasMixedExpansion" body root start rs) ==
    .unsupported "unsupported:alias")

def word (family arg : String) : KSort := .app family [.app arg []]

/-- The width call stays unevaluated in the single final. -/
def residual : End → Bool
  | .finals [p] => !p.every fun
      | .app h _ => h.name != "Lblbw"
      | _ => true
  | _ => false

def mintInstantiatedAlias : IO Unit := do
  let rs ← readings []
  let (text,root,start) ← control "c4262-hoursland5-t441-udiv-instance-total-zero"
  let lit := "  alias lit{W}() : SortM{W} where lit{W}() := \\dv{SortM{W}}(\"0p16\") []\n"
  let use := fun (n : String) =>
    "  axiom{} \\equals{SortM{" ++ n ++ "{}},SortS{}}(lit{" ++ n ++ "{}}(), lit{" ++ n ++ "{}}()) []"
  let direct := fun (n : String) =>
    let dv := "\\dv{SortM{" ++ n ++ "{}}}(\"0p16\")"
    "  axiom{} \\equals{SortM{" ++ n ++ "{}},SortS{}}(" ++ dv ++ ", " ++ dv ++ ") []"
  for (label,extra) in [("mintInstantiatedAlias",lit ++ use "SortSixtyFour"),
      ("mintInstantiatedAlias explicit",direct "SortSixtyFour")] do
    let body ← extend text extra
    let x ← elaborated body root start rs
    let t := word "SortM" "SortSixtyFour"
    let ctx := Exec.Context.make x (Backend.runtime.host x)
    let census := Builtin.MInt.census x.signature t
    let source ← written body root start rs
    expect (label ++ " source census") ((Builtin.MInt.census source.signature t).eraseDups == census.eraseDups)
    expect (label ++ " census") (census.contains 16 && census.contains 64 &&
      (Builtin.MInt.width? x.signature rs t).isNone && (ctx.wordWidth? t).isNone &&
      (Exec.Refute.division? ctx (Exec.Refute.queries x)).isNone)
    expect label ((← answer label body root start rs) matches .unsupported _)
  let (text,root,start) ← control "c3651-param5-t823-start-literal-width"
  for (label,extra) in [("mintInstantiatedAlias residual",lit ++ use "SortEight"),
      ("mintInstantiatedAlias residual explicit",direct "SortEight")] do
    let body ← extend text extra
    let x ← elaborated body root start rs
    expect (label ++ " width") (Builtin.MInt.width? x.signature rs (word "SortM" "SortEight")).isNone
    expect label (residual (← answer label body root start rs))

def mintNumericCompound : IO Unit := do
  let rs ← readings []
  let (text,root,start) ← control "c6946-mintcensus3-t454-getmint-compound-width"
  let lookup := fun (e : End) => match e with
    | .finals [.app c [.app gm [_,.dv _ "1p8"]]] => c.name == "Lblc" && gm.name == "Lblgm"
    | _ => false
  for n in ["NonNumeric","Sort8","Sort16"] do
    let body := (text.replace "SortM{SortM{SortW{}}}" ("SortM{" ++ n ++ "{SortW{}}}")).replace
      "sort SortW{} []" ("sort SortW{} []\n  sort " ++ n ++ "{X} []")
    let x ← elaborated body root start rs
    let t := KSort.app "SortM" [.app n [.app "SortW" []]]
    let ctx := Exec.Context.make x (Backend.runtime.host x)
    let census := Builtin.MInt.census x.signature t
    expect ("mintNumericCompound census " ++ n) (census.contains 8 && census.contains 16 &&
      (Builtin.MInt.width? x.signature rs t).isNone && (ctx.wordWidth? t).isNone)
    expect ("mintNumericCompound " ++ n) (lookup (← answer ("mintNumericCompound " ++ n) body root start rs))

def other : String := "  hooked-sort Other{W} [hasDomainValues{}(), hook{}(\"MINT.MInt\")]\n"

def tautology (ty : String) : String :=
  let dv := "\\dv{" ++ ty ++ "}(\"0p16\")"
  "  axiom{R} \\equals{" ++ ty ++ ", R}(" ++ dv ++ ", " ++ dv ++ ") []"

def mintSharedParameter : IO Unit := do
  let rs ← readings []
  let (text,root,start) ← control "c3651-param5-t823-start-literal-width"
  let t := word "SortM" "SortEight"
  for (label,ty) in [("mintSharedParameter",other ++ tautology "Other{SortEight{}}"),
      ("mintSharedParameter same family",tautology "SortM{SortEight{}}")] do
    let body ← extend text ty
    let x ← elaborated body root start rs
    let census := Builtin.MInt.census x.signature t
    expect (label ++ " census") (census.contains 8 && census.contains 16 &&
      (Builtin.MInt.width? x.signature rs t).isNone)
    expect label (residual (← answer label body root start rs))

def mintCompoundIsolation : IO Unit := do
  let rs ← readings []
  let (text,root,start) ← control "c3651-param5-t823-start-literal-width"
  let t := word "SortM" "SortEight"
  let body ← extend text (other ++ "  sort Foo{X} []\n" ++ tautology "Other{Foo{SortEight{}}}")
  let x ← elaborated body root start rs
  expect "mintCompoundIsolation census" ((Builtin.MInt.census x.signature t).eraseDups == [8] &&
    Builtin.MInt.width? x.signature rs t == some 8 &&
    Builtin.MInt.width? x.signature rs (.app "Other" [.app "Foo" [.app "SortEight" []]]) == some 16)
  expect "mintCompoundIsolation" ((← answer "mintCompoundIsolation" body root start rs) ==
    .finals [.app ⟨"Lblc",[]⟩ [.dv (.app "SortInt" []) "8"]])

def topEqTrueGuard : String := r#"\equals{SortB{}, SortS{}} (\top{SortB{}}(), \dv{SortB{}}("true"))"#
def trueEqTopGuard : String := r#"\equals{SortB{}, SortS{}} (\dv{SortB{}}("true"), \top{SortB{}}())"#
def guardedGoLhs : String := "\\and{SortS{}} (Lblgo{}(X:SortN{}), " ++ topEqTrueGuard ++ ")"

def requiresCommuted : IO Unit := do
  let rs ← readings []
  let (text,root,start) ← control "c1721-kddefgaps-t307-top-at-bool"
  let go := "Lblgo{}(X:SortN{})"
  let neutral := "\\and{SortS{}}(" ++ topEqTrueGuard ++ ", \\top{SortS{}}())"
  for (label,left) in [("requiresCommuted",guardedGoLhs),
      ("requiresCommuted reversed","\\and{SortS{}} (" ++ topEqTrueGuard ++ ", " ++ go ++ ")"),
      ("requiresCommuted neutral","\\and{SortS{}} (" ++ go ++ ", " ++ neutral ++ ")"),
      ("requiresCommuted neutral reversed","\\and{SortS{}} (" ++ neutral ++ ", " ++ go ++ ")"),
      ("requiresCommuted both orders","\\and{SortS{}} (" ++ trueEqTopGuard ++ ", " ++ go ++ ")")] do
    let body ← if left == guardedGoLhs then pure text else mutate text guardedGoLhs left
    let x ← elaborated body root start rs
    expect (label ++ " rule") (x.signature.rules.map (·.existentialTest) == [true,false])
    expect label ((← answer label body root start rs) == .finals [b])
  let literal ← readings ["requires-predicate-at-bool=evaluates-to-true"]
  let x ← elaborated text root start literal
  expect "requiresCommuted literal rule" (x.signature.rules.map (·.existentialTest) == [false,false] &&
    x.signature.rules.all fun r => r.lhs == r.writtenLeft)
  expect "requiresCommuted literal"
    ((← answer "requiresCommuted literal" text root start literal) == .finals [name "Lblc"])

def requiresUnselected : IO Unit := do
  let (text,root,start) ← control "c1721-kddefgaps-t307-top-at-bool"
  let rs := (← readings []).filter fun (key,_) => key != "requires-predicate-at-bool"
  let point := End.openPoints ⟨"kk:t307-req-predicate-at-bool",[]⟩
  expect "requiresUnselected" ((← answer "requiresUnselected" text root start rs) == point)
  expect "requiresUnselected strict" ((← answer "requiresUnselected strict" text root start []) == point)
  let plain ← mutate text guardedGoLhs "Lblgo{}(X:SortN{})"
  expect "requiresUnselected no bearing rule"
    ((← answer "requiresUnselected no bearing rule" plain root start rs) matches .finals _)

def ensures (bound : String) : String :=
  "\\equals{SortB{}, SortS{}} (Lblgt{}(X:SortN{}, \\dv{SortN{}}(\"" ++ bound ++ "\")), \\dv{SortB{}}(\"true\"))"

def twice : String := "\\and{SortS{}} (" ++ ensures "0" ++ ", " ++ ensures "0" ++ ")"

def weak : List String := ["rule-blocks-with-undefined-result=undefined-rhs-does-not-block"]

def image (n value : String) : Pat := .app ⟨n,[]⟩ [.dv (.app "SortN" []) value]

def ensuresIdempotentOr : IO Unit := do
  let (text,root,start) ← control "c12721-ensures-conjunct-written-twice"
  let either ← mutate text twice ("\\or{SortS{}} (" ++ ensures "0" ++ ", " ++ ensures "0" ++ ")")
  for flags in [[],weak] do
    let rs ← readings flags
    for (label,body) in [("ensuresIdempotentOr and",text),("ensuresIdempotentOr",either)] do
      let x ← elaborated body root start rs
      expect (label ++ " rule") ((x.signature.rules.map (·.post)).getLast? == some (some true))
      expect label ((← answer label body root start rs) == .finals [image "Lblb" "1"])

def ensuresDistinctPredicates : IO Unit := do
  let (text,root,start) ← control "c12721-ensures-conjunct-written-twice"
  let rs ← readings weak
  let distinct ← mutate text twice ("\\and{SortS{}} (" ++ ensures "0" ++ ", " ++ ensures "5" ++ ")")
  let both ← mutate text (twice ++ ", Lblb{}(X:SortN{})")
    (ensures "0" ++ ", \\equals{SortN{}, SortS{}} (X:SortN{}, X:SortN{})")
  for (label,body) in [("ensuresDistinctPredicates",distinct),("ensuresDistinctPredicates both",both)] do
    let x ← elaborated body root start rs
    expect (label ++ " rule") ((x.signature.rules.map (·.post)).getLast? == some none)
    let e ← answer label body root start rs
    expect label (match e with
      | .finals fs => fs.contains (image "Lbla" "0") && fs.contains (image "Lbla" "1")
      | .unsupported _ => true
      | _ => false)

def held : List String := ["dv-outside-domain=not-valid"]

def refusal815 : End := .refused "kk:t815-dv-outside-domain"

def floatSort (text literal : String) : IO String := do
  mutate (← mutate text "hook{}(\"INT.Int\")" "hook{}(\"FLOAT.Float\")") "\"7.0\"" ("\"" ++ literal ++ "\"")

/-- The refusal precedes the structural route that would answer. -/
def heldRefused (label body root start : String) : IO Unit := do
  let invalid ← readings held
  expect label ((← answer label body root start invalid) == refusal815)
  let x ← written body root start invalid
  let host := Backend.runtime.host x
  expect (label ++ " validity") (P1.refusal x == some "kk:t815-dv-outside-domain" &&
    (Exec.run host x 200).map (·.answer) == some refusal815)
  let some early := SetImage.detect host x <|> SetImage.sliced host x | fail (label ++ " route")
  expect (label ++ " structural") ((Structural.beforeSearch host x).isNone &&
    !Structural.replay host x early)
  expect (label ++ " default")
    ((← answer (label ++ " default") body root start (← readings [])) matches .finals [_])

def heldInvalidFloat : IO Unit := do
  let (text,root,start) ← control "c9200-r13sound-set-image"
  let invalid ← readings held
  heldRefused "heldInvalidFloat" (← floatSort text "f") root start
  expect "heldInvalidFloat syntax" (["f","1.0p24","","1.0e","p8x8","1..0"].all (fun t =>
      !P1.FloatText.literal t && Builtin.BinaryFloat.invalidSyntax t) &&
    ["7.0","1.0p24x8","-Infinity","NaNf","+.5e3","1.0p0x0"].all (fun t =>
      P1.FloatText.literal t && !Builtin.BinaryFloat.invalidSyntax t))
  expect "heldInvalidFloat unclassified" ((← answer "heldInvalidFloat unclassified"
    (← floatSort text "1.0p0x0") root start invalid) == .unsupported "unsupported:hook-lit")
  expect "heldInvalidFloat literal" ((← answer "heldInvalidFloat literal"
    (← floatSort text "7.5") root start invalid) matches .finals [_])
  let (text,root,start) ← control "c460-floatslice-suffix-no-x"
  expect "heldInvalidFloat c460" ((← answer "heldInvalidFloat c460" text root start invalid) == refusal815)

def heldInvalidPlain : IO Unit := do
  let (text,root,start) ← control "c9200-r13sound-set-image"
  let invalid ← readings held
  let declared := "hooked-sort SortN{} [hook{}(\"INT.Int\")]"
  heldRefused "heldInvalidPlain" (← mutate text declared "sort SortN{} []") root start
  expect "heldInvalidPlain Int" ((← answer "heldInvalidPlain Int" text root start invalid) matches .finals [_])
  expect "heldInvalidPlain marked" ((← answer "heldInvalidPlain marked"
    (← mutate text declared "sort SortN{} [hasDomainValues{}()]") root start invalid) matches .finals [_])
  expect "heldInvalidPlain other hook" ((← answer "heldInvalidPlain other hook"
    (← mutate text "hook{}(\"INT.Int\")" "hook{}(\"MINT.MInt\")") root start invalid) ==
    .unsupported "unsupported:hook-lit")

def wordRuleBothFrames : IO Unit := do
  let rs ← readings []
  for id in ["c9432-mint-literal-sort-variable-rule","c9433-mint-literal-sort-variable-rule-same"] do
    let (text,root,start) ← control id
    let x ← elaborated text root start rs
    let some q := WordRule.find? x | fail "wordRuleBothFrames witness"
    expect "wordRuleBothFrames checks" (q.checks x && Registry.accepts Registry.parameters x.readings &&
      (P1.refusal x).isNone)
    expect "wordRuleBothFrames" ((← answer ("wordRuleBothFrames " ++ id) text root start rs) == .undetermined splitId)

def structuralVersusGraphReplay : IO Unit := do
  let rs ← readings []
  for id in ["c7600-endkind-und-setvar-hooked-sort","c9200-r13sound-set-image",
      "c10806-held-dv-sibling-rule-at-head","c10807-held-dv-sibling-constant-argument"] do
    let (text,root,start) ← control id
    let x ← elaborated text root start rs
    let host := (Backend.runtimePlugin x (Builtin.Equality.prepare x.signature x.readings)).host
    let some e := Structural.beforeSearch host x | fail s!"{id} structural route"
    let graph := match e with
      | .finals fs => Exec.verify host x ⟨e,.graph (fs.map fun p => ⟨x.start,⟨[p],[]⟩⟩)⟩
      | _ => false
    expect ("structuralVersusGraphReplay " ++ id) (Structural.replay host x e && !graph &&
      (← answer ("structuralVersusGraphReplay " ++ id) text root start rs) == e)
  let (text,root,start) ← control "c91-alias-applied"
  let x ← elaborated text root start rs
  let host := (Backend.runtimePlugin x (Builtin.Equality.prepare x.signature x.readings)).host
  let some r := Exec.runValid host x 200 | fail "graph route"
  expect "structuralVersusGraphReplay graph" ((Structural.beforeSearch host x).isNone &&
    r.answer == .finals [b] && Exec.verify host x r && !Structural.replay host x r.answer)
  IO.println "structuralVersusGraphReplay  both certificate routes"

def strictFormals : IO Unit := do
  let u : Var := ⟨"U",s,true⟩
  let v : Var := ⟨"V",s,true⟩
  let x := Pat.var u
  let y := Pat.var v
  let pair := fun p q => Pat.app ⟨"pair",[]⟩ [p,q]
  let good := Parser.RuleAliases.additive [x,y]
  for p in [pair x y, .bin .conj s x y, .cmp .mem s s x y,
      .test .ceil s s (pair x y), .bin .disj s (pair x y) (pair y x)] do
    expect "strict in both formals" (good p)
  for p in [x,y,.bin .disj s x y,.un .neg s (pair x y),.bin .imp s x y,
      .bin .rewrites s x y, .top s, pair x (pair x y)] do
    expect "nonadditive formal" (!good p)

def propositional : IO Unit := do
  let t := Pat.top s
  let f := Pat.bot s
  let n := Pat.un .neg s
  let conj := Pat.bin .conj s
  let disj := Pat.bin .disj s
  let imp := Pat.bin .imp s
  let iffOp := Pat.bin .iff s
  let (text,root,start) ← control "c91-alias-applied"
  let y ← elaborated text root start (← readings [])
  let ctx := Exec.Context.make y (Backend.runtime.host y)
  for (p,expected) in [(conj a f,f),(conj f a,f),(disj a t,t),(disj t a,t),
      (conj a t,a),(conj t a,a),(disj a f,a),(disj f a,a),(conj a a,a),(disj a a,a),
      (n t,f),(n f,t),(n (n a),a),(imp t a,a),(imp f a,t),(imp a t,t),(imp a f,n a),
      (imp a a,t),(iffOp t a,a),(iffOp a t,a),(iffOp f a,n a),(iffOp a f,n a),(iffOp a a,t)] do
    expect (Printer.pattern p) (KoreLean.plain p == expected && ctx.normalize p == expected)
  for (p,expected) in [(conj a (disj a b),conj a (disj a b)),(conj (disj b a) a,conj a (disj a b)),
      (disj a (conj a b),disj a (conj a b)),(disj (conj b a) a,disj a (conj a b))] do
    expect (Printer.pattern p) (KoreLean.plain p == a && ctx.normalize p == a &&
      y.signature.condition p == expected)
  let eq := Pat.cmp .eq s s
  let c := name "Lblc"
  for (outer,inner,unit) in [(conj,disj,t),(disj,conj,f)] do
    let pair := outer a b
    let compound := inner (outer b a) c
    let simple := outer a (inner b a)
    for (p,want) in [(outer pair compound,pair),(outer a (outer compound b),pair),
        (outer (outer compound b) a,pair),(outer a (inner b (inner c a)),a),
        (outer simple unit,a),(outer simple simple,a),(n (outer (n a) (inner b (n a))),a),
        (outer (n a) (n (inner a b)),n (inner a b))] do
      expect ("associative absorption " ++ Printer.pattern p)
        (KoreLean.plain p == want && y.signature.condition (eq p p) == eq want want)
  for (p,expected) in [(conj a (conj b a),conj a b),(disj (disj b a) b,disj a b)] do
    expect (Printer.pattern p) (KoreLean.plain p == expected)
  for op in [Binder.ex,.all,.mu,.nu] do
    let x : Var := ⟨"X",s,op.fixed⟩
    let y : Var := ⟨"Y",s,op.fixed⟩
    let bind := fun v w => Pat.bind op s v (.app ⟨"f",[]⟩ [.var w])
    for combine in [conj,disj] do
      expect "renamed binder" (KoreLean.plain (combine (bind y y) (bind x x)) == bind x x)
      let nx := n (bind x x)
      let ny := n (bind y y)
      let kept := KoreLean.plain (combine nx ny)
      expect "canonical alpha-equivalent negation" (kept == nx &&
        KoreLean.plain (combine ny nx) == kept)
      expect "free occurrence" (KoreLean.plain (combine (bind x x) (bind y x)) ==
        combine (bind x x) (bind y x))
    let outer := Pat.bind op s x (bind y x)
    let inner := Pat.bind op s x (bind x x)
    expect "shadowing" (KoreLean.plain (disj outer inner) == disj inner outer)
  let sig := Signature.ofSentences [.symbol ⟨"Lbla",[],[],s,false,[name "function"]⟩]
  for key in [Pat.cmp .eq s s a b, .cmp .eq s s b a, .bin .rewrites s a b, imp a b] do
    for premise in [t,f] do
      expect "preserve keyed implication" (sig.condition (imp premise key) == imp premise key)
  let ordinary := Pat.cmp .eq s s b b
  expect "ordinary implication" (sig.condition (imp t ordinary) == ordinary)

end Elaboration
