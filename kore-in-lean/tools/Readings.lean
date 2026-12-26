import tools.Controls

open KoreLean KoreLean.Rulings

def withWidthMark (mark : String) : String :=
  "\\or{SortS{}}(Lblgo{}(),\\and{SortS{}}(\\bottom{SortS{}}()," ++ mark ++ "))"

def census (text root name token : String) (width : Nat) (division : Bool) : IO Unit := do
  let rs ← readings []
  let ty := "SortM{" ++ name ++ "{}}"
  let s := KSort.app "SortM" [.app name []]
  let boot := "  alias boot{}(" ++ ty ++ ") : SortS{} where boot{}(X:" ++ ty ++ ") := Lblgo{}() []\n"
  let dv := fun t => "\\dv{" ++ ty ++ "}(\"" ++ t ++ "\")"
  let call := fun n => "boot{}(" ++ dv ("0p" ++ toString (n : Nat)) ++ ")"
  let start := fun n => withWidthMark (call n)
  let source := fun extra => text.replace "endmodule" (boot ++ extra ++ "endmodule")
  let parse := fun body initial => do
    let .ok x := Parser.request body root initial rs | throw (IO.userError "bad MInt probe")
    return x
  let label := if division then "c4262" else "literal = bottom"
  check "discarded MInt set formal" ((source "").replace "boot{}(X:" "boot{}(@X:") root
    (call width) [] fun e => e matches .noModel _
  let agreed ← parse (source "") (start width)
  let compile := Backend.runtimeCompiler
  let ctx := Exec.contextFor compile agreed
  let witness := Exec.Refute.division? ctx (Exec.Refute.queries agreed)
  unless ctx.wordWidth? s == some width && ctx.knownToken s token && witness.isSome == division do
    throw (IO.userError s!"{label} missing positive evidence")
  let some report := Exec.runValid compile agreed 200 | throw (IO.userError "missing refutation")
  check (label ++ " agreed") (source "") root (start width) [] fun e => e matches .noModel _
  if division then
    check "c4262 at rest" (source "") root (start width) ["mint-division-by-zero=rest"]
      fun e => e matches .finals _
  let duplicate := "  claim{} \\equals{" ++ ty ++ ",SortS{}}(" ++ dv "0p16" ++ "," ++ dv "0p16" ++ ") []\n"
  for extra in ["",duplicate] do
    let x ← parse (source extra) (start 16)
    let ctx := Exec.contextFor compile x
    let lit := Pat.dv s token
    unless (Builtin.MInt.unsettled x).contains s == extra.isEmpty &&
        (Builtin.MInt.requestWidth? x.start x.signature rs s).isNone &&
        (Builtin.MInt.width? x.signature rs s).isNone && (ctx.wordWidth? s).isNone &&
        !ctx.knownToken s token && !ctx.uniqueToken s token && !ctx.singleton lit &&
        !ctx.inhabited lit && !ctx.atMostOne lit &&
        (Exec.Refute.division? ctx (Exec.Refute.queries x)).isNone &&
        !witness.any (fun w => (Exec.Refute.Cause.division w).check ctx) &&
        !Exec.verify compile x report do
      throw (IO.userError s!"{label} conflicting evidence")
    check (label ++ if extra.isEmpty then " conflict" else " duplicate claim")
      (source extra) root (start 16) [] fun e =>
        if division then e matches .unsupported _ else e == .finals [.app ⟨"Lblgo",[]⟩ []]

def orientation : IO Unit := do
  let text := r#"[]
module TEST
  sort S{} []
  symbol a{}() : S{} []
  symbol b{}() : S{} []
  symbol f{}(S{},S{}) : S{} []
  axiom{} \equals{S{},S{}}(f{}(a{}(),b{}()),f{}(b{}(),a{}())) []
endmodule []"#
  let .ok x := Parser.request text "TEST" "f{}(a{}(),b{}())" (← readings [])
    | throw (IO.userError "bad orientation probe")
  let .ok rhs := Parser.pattern "f{}(b{}(),a{}())" | throw (IO.userError "bad RHS")
  let ctx := Exec.Context.make x (Backend.runtime.host x)
  unless ctx.stepsTo x.start rhs && ctx.equationRoot ctx.simplify 64 x.start == x.start do
    throw (IO.userError "same-head equality changed orientation")
  IO.println "same-head equality retained"

private def compactWordChecks : IO Unit := do
  let rs ← readings []
  for (id,n) in [("c7784-hostsize2-mint-integer","5"), ("c7785-hostsize2-list-size-mint","2")] do
    let (text,_,start) ← readControl id
    for w in [65536,65537,16777216] do
      let replace := fun (t : String) => t.replace "16777216" (toString w)
      let x ← IO.ofExcept (Parser.request (replace text) "HOSTSIZE2" (replace start) rs)
      let s := KSort.app "SortM" [.app ("Sort" ++ toString w) []]
      unless Builtin.MInt.semanticWidth? x.signature rs s == some w &&
          (Builtin.MInt.executableWidth? x.signature rs s).isSome == (w == 65536) do
        throw (IO.userError "incorrect MInt allocation bound")
      check id (replace text) "HOSTSIZE2" (replace start) [] fun e =>
        e == .finals [.dv s (n ++ "p" ++ toString w)]
      if w > 65536 then
        let u : Builtin.MInt.Runtime := ⟨x.signature,rs⟩
        unless (u.fromInt s (-1) matches .unknown) do throw (IO.userError "huge negative residue")
        let .value (.dv _ token) := u.fromInt s 0 | throw (IO.userError "missing zero")
        unless token == "0p" ++ toString w do throw (IO.userError token)

def widths : IO Unit := do
  compactWordChecks
  orientation
  let bytes := OctetsModel.request
  let ctx := Exec.Context.make bytes (Backend.runtime.host bytes)
  unless ctx.normalize bytes.start == .dv OctetsModel.num "160000" do
    throw (IO.userError "held byte conversion")
  IO.println "held byte conversion length 160000"
  let (text,root,_) ← readControl "c4262-hoursland5-t441-udiv-instance-total-zero"
  census text root "SortSixtyFour" "7p64" 64 true
  census r#"[]
module TEST
  sort SortS{} []
  hooked-sort SortM{W} [hook{}("MINT.MInt")]
  sort SortW{} []
  symbol Lblgo{}() : SortS{} [constructor{}(), functional{}()]
  axiom{} \equals{SortM{SortW{}},SortS{}}(\dv{SortM{SortW{}}}("1p8"),\bottom{SortM{SortW{}}}()) []
endmodule []"# "TEST" "SortW" "1p8" 8 false
  let (nested,root,start) ← readControl "c6952-mintcensus3-t454-getmint-nested-mint-width"
  let .ok x := Parser.request nested root start (← readings []) | throw (IO.userError "nested index")
  let inner := KSort.app "SortM" [.app "SortW" []]
  let outer := KSort.app "SortM" [inner]
  let ctx := Exec.Context.make x (Backend.runtime.host x)
  unless ctx.wordWidth? inner == none && ctx.wordWidth? outer == some 8 &&
      !ctx.knownToken outer "1p16" do throw (IO.userError "nested width leaked")
  let (text,root,start) ← readControl "c6941-mintcensus-t454-start-literal-unused-alias-argument"
  let .ok x := Parser.request text root start (← readings []) | throw (IO.userError "bad list probe")
  let [rule] := x.signature.rules | throw (IO.userError "missing list rule")
  let ctx := Exec.Context.make x (Backend.runtime.host x)
  unless ctx.resultBound rule.rhs && !ctx.atMostOne rule.rhs && !ctx.inhabited rule.rhs do
    throw (IO.userError "disputed lookup escaped the rule image")
  check "discarded list index" text root start [] (· == .finals [rule.rhs])
  check "disputed list index" (text.replace "boot{}(@X:" "boot{}(X:") root (withWidthMark start) [] fun e =>
    e matches .finals [.app _ [.app ⟨"Lblgm",_⟩ [_,.dv _ "1p8"]]]
  let (text,root,start) ← readControl "c12508-list-getmint-plain-two-suffix"
  let test := fun body => do
    let .ok x := Parser.request body root start (← readings []) | throw (IO.userError "plain lookup")
    let r :: _ := x.signature.rules | throw (IO.userError "missing plain rule")
    let ctx := Exec.Context.make x (Backend.runtime.host x)
    unless (ctx.wordWidth? inner).isNone && !ctx.atMostOne r.rhs && !ctx.inhabited r.rhs do
      throw (IO.userError "disputed index became a value")
    return ctx.resultBound r.rhs
  unless (← test text) && !(← test (text.replace "1p8" "256p8")) &&
      !(← test (text.replace "LIST.getMInt" "OTHER.getMInt")) &&
      !(← test (text.replace "sort SortW{} []" "sort SortW{} [nat{}(\"8\")]")) do
    throw (IO.userError "unlicensed residual index")
  let (text,root,start) ← readControl "c12419-attr-form-width-rule-simplification-sort-parameter"
  check "c12419" text root start [] fun e => e == .undetermined Rulings.splitId
  let (text,root,start) ← readControl "c12436-attr-unread-list-equality-simplification-sort-parameter"
  check "c12436" text root start [] fun e => e == .finals []
  for id in ["c11468-attr-form-claim-sort-parameter","c12405-attr-form-claim-string-not-numeral"] do
    let (text,_,start) ← readControl id
    check id text "M" start [] fun e => e == .finals [.app ⟨"fin",[]⟩ []]
  for args in ["", "\"\"", "\"40\"", "\"\\x34\\x30\"", "\"-1\"", "\"1_0\"", "\"4\",\"0\"", "a{}()"] do
    let .ok p := Parser.pattern ("simplification{}(" ++ args ++ ")") | throw (IO.userError args)
    unless simplificationAttr [p] == (["", "\"\"", "\"40\"", "\"\\x34\\x30\""].contains args) do
      throw (IO.userError s!"simplification form {args}")

open Rulings

def cited (es : List Entry) : End → Bool
  | .noModel ids => (reasons? es).any fun expected => Agreement.agrees (.noModel ids) (.noModel expected)
  | _ => false

def overloadChecks : IO Unit := do
  let decls := r#"  sort I{} []
  sort M{} []
  sort A{} []
  sort B{} []
  sort S{} []
  symbol inj{X,Y}(X) : Y [sortInjection{}()]
  symbol one{}() : I{} [constructor{}(), functional{}()]
  symbol p{}(I{}) : S{} [constructor{}(), functional{}()]
  symbol m{}(M{}) : S{} [constructor{}(), functional{}()]
  symbol a{}(A{}) : S{} [constructor{}(), functional{}()]
  symbol b{}(B{}) : S{} [constructor{}(), functional{}()]
  symbol g{}(S{}) : S{} [constructor{}(), functional{}()]
  axiom{} \top{S{}}() [symbol-overload{}(g{}(),p{}())]
  axiom{} \top{S{}}() [symbol-overload{}(g{}(),a{}())]
  axiom{} \top{S{}}() [symbol-overload{}(g{}(),b{}())]
  axiom{R} \equals{S{},R}(inj{I{},S{}}(one{}()),\top{S{}}()) []
"#
  let edges := [("I","M"),("M","A"),("M","B"),("A","S"),("B","S"),("I","S")]
  let casts := String.join (edges.map fun (i,j) =>
    (r#"  axiom{R} \exists{R}(V:J{}, \equals{J{},R}(V:J{}, inj{I{},J{}}(X:I{}))) [subsort{I{},J{}}()]
"#.replace "I{}" (i ++ "{}")).replace "J{}" (j ++ "{}"))
  let valid := "symbol-overload{}(g{}(),m{}())"
  for attr in ["symbol-overload{S{}}(g{}(),m{}())","",valid,"symbol-overload{}(m{}())",
      "symbol-overload{}(g{}(),m{}(),a{}())",r#"symbol-overload{}(g{}(),"m")"#] do
    for covered in [false,true] do
      let flags := if covered then ["overload-uncovered-arguments=overload-equal-covered-only"] else []
      probe s!"meet {attr} covered-only={covered}"
        (decls ++ casts ++ "  axiom{} \\top{S{}}() [" ++ attr ++ "]") "one{}()" flags
        (if attr == valid && !covered then cited [.overloadUncovered,.writtenFacts]
         else fun e => e == .finals [.app ⟨"one",[]⟩ []])

  let (text,root,start) ← readControl "c4958-ovlfix5-uncovered-member-equated-nomodel"
  check "uncovered argument" text root start [] (cited [.castApart,.overloadUncovered,.writtenFacts])
  check "covered only" text root start ["overload-uncovered-arguments=overload-equal-covered-only"]
    fun e => e == .finals [.app ⟨"fin",[]⟩ []]

def lawChecks : IO Unit := do
  let s := KSort.app "S" []
  let a : SymbolDecl := ⟨"a",[],[],s,false,[]⟩
  for attr in ["unit{}(a{}(a{}()))","unit{}(a{S{}}())","unit{S{}}(a{}())"] do
    let .ok p := Parser.pattern attr | throw (IO.userError attr)
    let d : SymbolDecl := ⟨"d",[],[s,s],s,false,[p]⟩
    let sig := fun d => Signature.ofSentences [.sortDecl ⟨"S",[],false,[]⟩,.symbol a,.symbol d]
    let mixed := {d with attrs := .app ⟨"unit",[]⟩ [.app ⟨"a",[]⟩ []] :: d.attrs}
    unless !lawForm d && injectiveSite d && unopposed (sig d) && (Units.laws (sig d)).isEmpty &&
        (Units.laws (sig mixed)).length == 2 do throw (IO.userError attr)
  let (text,root,start) ← readControl "c5197-lawprobe5-t401-bare-variable-law-rewrite-lhs-nomodel"
  for mark in ["comm{}()","assoc{}()",r#"idem{}("junk")"#] do
    check ("t401 " ++ mark) (text.replace " : SortT{} []" (" : SortT{} [" ++ mark ++ "]"))
      root start [] (cited [.castApart,.writtenFacts])

private theorem heldFrames {q : Held} {x : Request} (valid : P1.refusal x = none)
    (checked : q.checks x = true) (possible : Registry.satisfiable Registry.parameters x.readings = true) :
    let std := Structural.standard (Split.std Registry.parameters (fun _ _ => none))
    ∃ c, (q.fork.frame x std c false).Realizes std x ∧ (q.fork.frame x std c true).Realizes std x := by
  obtain ⟨c,both⟩ := Held.realizations (Held.checked ((P1.refusal_none x).mp valid) checked)
    possible (fun _ _ => none)
  exact ⟨c,both false,both true⟩

def heldChecks : IO Unit := do
  let (text,root,start) ← readControl "c10450-held-dv-sibling-after-step"
  let rs ← readings []
  let .ok x := Parser.request text root start rs | throw (IO.userError root)
  let some q := Held.find? x | throw (IO.userError "no held fork")
  if v : P1.refusal x = none then
    if k : q.checks x = true then
      if p : Registry.satisfiable Registry.parameters x.readings = true then
        have _ := heldFrames v k p
        IO.println "both structural frames checked"
      else throw (IO.userError "no registry completion")
    else throw (IO.userError "unchecked fork")
  else throw (IO.userError "invalid request")
  unless q.output q.make [Loose.encode (-1),0] == none &&
      q.output q.make [Loose.encode 0,0] == some 0 &&
      q.output q.make [Loose.encode 2,0] == some (Held.pack [0,0]) do
    throw (IO.userError "LIST.make range")
  check "held" text root start [] fun e => e == .undetermined splitId
  let total := text.replace "hook{}(\"LIST.make\")" "total{}(),hook{}(\"LIST.make\")"
  check "total make" total root start [] (cited [.partialList,.totalFunction])
  check "total make at rest" total root start ["list-off-range=rest"] fun e => e matches .unsupported _
  let negative := text.replace "Lblmk{}(\\dv{SortN{}}(\"0\")" "Lblmk{}(\\dv{SortN{}}(\"-1\")"
  let laws := ["comm{}()","assoc{}()","idem{}()","unit{}(Lblgo{}())"]
  let extras := laws.map fun mark =>
    text.replace "endmodule" ("symbol h{}(SortN{},SortN{}) : SortN{} [" ++ mark ++ "]\nendmodule")
  for other in negative :: extras do
    check "outside held fragment" other root start [] fun e => e matches .unsupported _
  for other in total :: negative :: extras do
    let .ok y := Parser.request other root start rs | throw (IO.userError root)
    unless (Held.find? y).isNone do throw (IO.userError "incompatible fork")
  let loose := text.replace "\"x\"" "\"1\""
  for add in ["","symbol e{}() : SortL{} [hook{SortN{}}(\"LIST.unit\")]\n"] do
    check "empty list" (loose.replace "endmodule" (add ++ "endmodule")) root start []
      fun e => e matches .unwritable ..

def readingChecks : IO Unit := do
  let (text,root,start) ← readControl "c5105-probe2-no-base-mutual"
  for c in ["stated-laws-only","no-confusion","constructors-unless-equated","constructors-for-sort"] do
    for f in ["generated","one-step"] do
      let enabled := (c == "constructors-unless-equated" || c == "constructors-for-sort") && f == "generated"
      check (c ++ " " ++ f) text root start
        ["constructor-attribute-meaning=" ++ c,"constructor-terms-finite=" ++ f]
        (if enabled then cited [.constructorAlone,.finiteTerms]
         else fun e => e == .finals [.app ⟨"Lblgo",[]⟩ []])
  let cycle := r#"  sort S{} []
  sort T{} []
  sort U{} []
  sort P{} []
  symbol a{}(T{}) : S{} [constructor{}()]
  symbol b{}(U{}) : T{} [constructor{}()]
  symbol c{}(S{}) : U{} [constructor{}()]
  symbol go{}() : P{} [constructor{}()]
"#
  probe "three-sort cycle" cycle "go{}()" [] (cited [.constructorAlone,.finiteTerms])
  probe "cycle with base" (cycle ++ "  symbol z{}() : U{} [constructor{}()]") "go{}()" []
    fun e => e == .finals [.app ⟨"go",[]⟩ []]
  for name in ["c5415-parprobe-nojunk-sort-arg-instance-valued-nomodel",
      "c5416-parprobe-nojunk-sort-arg-instance-nomodel"] do
    let (definition,moduleName,initial) ← readControl name
    check name definition moduleName initial [] (cited [.constructorAlone,.writtenFacts])
  let (text,root,start) ← readControl "c5445-kditeprobe-keqite-instance-total-unjunked"
  for pick in ["hook-carries","dedup","rest"] do
    check pick text root start ["hook-at-declared-sort=" ++ pick]
      (if pick == "rest" then fun e => e matches .finals [.app _ [.dv _ "2"]]
       else cited [.totalFunction])

def citationChecks : IO Unit := do
  let (text,root,start) ← readControl "c4984-wholeinja2-rhs-apart-p-idem-ticket"
  check "idempotent instance" text root start [] (cited [.algebraicLaws,.writtenFacts])
  check "without idempotence" (text.replace ", idem{}()" "") root start []
    fun e => e == .finals [.app ⟨"Lblw",[]⟩ []]
  let (text,root,start) ← readControl "c5296-reach-constructor-attribute-sort-variables-nomodel"
  for mark in ["","injective{}(), "] do
    let head := "c2{}(SortExp{}) : SortT{} ["
    check "disabled injectivity" (text.replace head (head ++ mark)) root start
      ["injective-attribute-meaning=attribute-only"] (cited [.overloadUncovered,.constructorAlone])
  let (text,root,start) ← readControl "c623-keqite-instance-two-params"
  let renamed := String.intercalate "\n" ((text.splitOn "\n").map fun l =>
    if l.contains "axiom{R, SortX" then (l.replace "SortX" "U").replace "SortY" "V" else l)
  unless renamed != text do throw (IO.userError "missing one-value sentence")
  for t in [text,renamed] do
    check "one-value" t root start [] (cited [.totalFunction,.writtenFacts])
  let core := r#"  sort S{} []
  symbol a{}() : S{} [constructor{}()]
  symbol b{}() : S{} [constructor{}()]
  symbol c{}(S{},S{}) : S{} [constructor{}(), comm{}(), injective{}()]
"#
  probe "commutative without injectivity" core "a{}()" ["injective-attribute-meaning=attribute-only"]
    fun e => e == .finals [.app ⟨"a",[]⟩ []]
  for ax in ["","  axiom{} \\top{S{}}() []"] do
    probe "commutative injection" (core ++ ax) "a{}()" ["injective-attribute-meaning=injectivity-axiom"]
      (cited [.algebraicLaws,.injectiveAlone,.constructorAlone])

def comparisonChecks : IO Unit := do
  let floats := r#"  hooked-sort F{} [hook{}("FLOAT.Float")]"#
  let dv := fun t => "\\dv{F{}}(" ++ Printer.quoted t ++ ")"
  for (a,b,eq) in [("1.0e400","10.0e399",true),("1.0e400","Infinity",false),
      ("-0.0","0.0",false),("-NaN","NaN",false),("NaN","NaNp24x8",false),
      ("1.0e-400","0.0",false),("1.0e-400","2.0e-400",false)] do
    compare floats (dv a) (dv b) [] eq true
  let word := r#"  sort W{} []
  hooked-sort M{T} [hook{}("MINT.MInt")]
  claim{} \equals{M{W{}},W{}}(\dv{M{W{}}}("1p8"),\dv{M{W{}}}("1p8")) []"#
  let high := r#"\dv{M{W{}}}("300p8")"#
  let low := r#"\dv{M{W{}}}("44p8")"#
  compare word high low [] true
  let disputed := word ++ r#"
  claim{} \equals{M{W{}},W{}}(\dv{M{W{}}}("1p16"),\dv{M{W{}}}("1p16")) []"#
  compare disputed high low [] false

def stepChecks : IO Unit := do
  let core := r#"  sort S{} []
  sort T{} []
  symbol a{}() : S{} [constructor{}(), functional{}()]
  symbol f{}(S{}) : S{} [constructor{}(), functional{}(), injective{}()]
  symbol g{}(S{}) : S{} [constructor{}(), functional{}(), injective{}()]
  symbol b{U}() : S{} [constructor{}(), functional{}()]
"#
  let finite := core ++ r#"  axiom{U} \rewrites{S{}}(a{}(),b{U}()) []"#
  probe "finite family" finite "a{}()" [] fun e => Agreement.agrees e
    (.finals [.app ⟨"b",[.app "S" []]⟩ [],.app ⟨"b",[.app "T" []]⟩ []])
  let rule := core ++ r#"  axiom{} \rewrites{S{}}(f{}(X:S{}),\exists{S{}}(Y:S{},g{}(X:S{}))) []"#
  let .ok rhs := Parser.pattern "g{}(Y:S{})" | throw (IO.userError "open result")
  probe "capture-free successor" rule "f{}(Y:S{})" [] fun e => e == .finals [rhs]
  probe "colliding variables" rule "f{}(X:S{})" [] fun e => e matches .unsupported _

def citations : IO Unit := do
  overloadChecks
  lawChecks
  heldChecks
  readingChecks
  citationChecks
  comparisonChecks
  stepChecks
