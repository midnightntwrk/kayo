import tools.Readings

open KoreLean KoreLean.Rulings

def contextFor (text root start : String) (flags : List String) : IO Exec.Context := do
  let .ok x := Parser.request text root start (← readings flags)
    | throw (IO.userError s!"bad probe in {root}")
  return Exec.Context.make x (Backend.runtime.host x)

def pairOfCuts : End → Bool
  | .finals [.bin .conj _ _ (.un .neg _ _), .bin .conj _ _ _] => true
  | _ => false

def injectionChecks : IO Unit := do
  let first := "  symbol inj{From, To}(From) : To [sortInjection{}()]"
  let second := first.replace "inj{" "inj2{"
  let marks := first ++ "\n" ++ second
  let diamond := r#"  sort C{} []
  sort A{} []
  sort B{} []
  sort S{} []
  symbol q{}() : C{} [constructor{}(),functional{}()]
"# ++ marks ++ "\n" ++ String.join ([("C","B"),("B","S"),("C","A"),("A","S")].map fun (lo,hi) =>
    "  axiom{R} \\exists{R}(V:" ++ hi ++ "{},\\equals{" ++ hi ++ "{},R}(V:" ++ hi ++
      "{},inj{" ++ lo ++ "{}," ++ hi ++ "{}}(X:" ++ lo ++ "{}))) [subsort{" ++
      lo ++ "{}," ++ hi ++ "{}}()]\n") ++
    r#"  axiom{} \rewrites{S{}}(inj{A{},S{}}(X:A{}),inj{B{},S{}}(inj{C{},B{}}(q{}()))) []"#
  let top := "inj{B{},S{}}(inj{C{},B{}}(q{}()))"
  for order in [marks, second ++ "\n" ++ first] do
    for id in ["c5060-t841-one-way-two-injections","c4138-injapart-two-injections-inj-inj"] do
      let (text,root,start) ← readControl id
      unless text.contains marks do throw (IO.userError "missing injection declarations")
      let body := text.replace marks order
      let ctx ← contextFor body root start []
      let [r] := ctx.sig.rules | throw (IO.userError "missing cast rule")
      let .ok initial := Parser.pattern start | throw (IO.userError start)
      unless !ctx.info.uniqueCast && ctx.singleton initial do throw (IO.userError "written cast lost")
      let s := r.ty
      let expected := End.finals [.bin .conj s initial (.un .neg s r.lhs),
        .bin .conj s r.rhs (.test .ceil s s (.bin .conj s initial r.lhs))]
      check id body root start [] (Agreement.agrees expected)
      if id.startsWith "c5060" then
        let mono := r#"  axiom{} \implies{SortT{}}(
    \and{SortT{}}(inj{SortA{},SortT{}}(X:SortA{}),inj{SortA{},SortT{}}(Y:SortA{})),
    inj{SortA{},SortT{}}(\and{SortA{}}(X:SortA{},Y:SortA{}))) []
endmodule"#
        check "written injectivity" (body.replace "endmodule" mono) root start [] fun e =>
          e == .finals [initial]
    let (text,root,start) ← readControl "c5197-lawprobe5-t401-bare-variable-law-rewrite-lhs-nomodel"
    let body := (text.replace first order).replace "SortT{}, SortT{}) : SortT{} []"
      "SortT{}, SortT{}) : SortT{} [constructor{}()]"
    check "c5197 two injections" body root start [] fun e => e == .finals [.app ⟨"Lblfound",[]⟩ []]
    probe "two-injection diamond" (diamond.replace marks order) top []
      fun e => e matches .finals [.bin .conj _ _ (.un .neg _ (.bind .ex ..))]
  probe "unique diamond" (diamond.replace marks first) top [] fun e => e == .finals []

def coveredChecks : IO Unit := do
  let (text,root,start) ← readControl "c640-ovl-not-meet-closed"
  let closed := text.replace "endmodule" r#"  symbol LblD{}(SortV{}, SortV{}) : SortE{} [constructor{}(), functional{}(), injective{}()]
  axiom{R} \equals{SortE{}, R}(LblL{}(X:SortV{}, inj{SortV{},SortE{}}(Y:SortV{})),LblD{}(X:SortV{},Y:SortV{})) [symbol-overload{}(LblL{}(),LblD{}())]
  axiom{R} \equals{SortE{}, R}(LblR{}(inj{SortV{},SortE{}}(X:SortV{}), Y:SortV{}),LblD{}(X:SortV{},Y:SortV{})) [symbol-overload{}(LblR{}(),LblD{}())]
endmodule"#
  let ctx ← contextFor text root start []
  let [rule] := ctx.sig.rules | throw (IO.userError "missing overload rule")
  unless OverloadPolicy.classify? ctx.sig "LblQ" == some ("overload-equal-covered-only",false) &&
      ctx.injective ⟨"LblQ",[]⟩ && ctx.generalizeCall rule.ty rule.lhs != rule.lhs do
    throw (IO.userError "lost covered equality or t493 law")
  for flags in [[],["overload-uncovered-arguments=overload-equal-covered-only"],
      ["injective-attribute-meaning=attribute-only"]] do
    check "covered c640" text root start flags pairOfCuts
  let unmarked := text.replace "anywhere{}(), functional{}(), injective{}()" "anywhere{}(), functional{}()"
  check "c640 unmarked Q" unmarked root start [] pairOfCuts
  let full ← contextFor closed root start []
  unless OverloadPolicy.classify? full.sig "LblQ" == some ("overload-equal",false) do
    throw (IO.userError "missing overload meet")
  let .ok initial := Parser.pattern start | throw (IO.userError start)
  check "c640 completed" closed root start [] fun e => e == .finals [initial]

def attributeChecks : IO Unit := do
  let core := r#"  sort S{} []
  symbol a{}() : S{} [constructor{}(),functional{}()]
  symbol b{}() : S{} [constructor{}(),functional{}()]
  symbol f{}(S{}) : S{} [function{}(),functional{}(),injective{}()]
  axiom{} \rewrites{S{}}(f{}(a{}()),b{}()) []
"#
  let gloss := "injective-function-symbol-meaning=injective-gloss"
  for extra in ["", "  axiom{} \\top{S{}}() []"] do
    probe "t801 gloss" (core ++ extra) "f{}(b{}())" [gloss] pairOfCuts
  let equation := r#"  axiom{} \equals{S{},S{}}(f{}(a{}()),f{}(b{}())) []"#
  probe "t801 written equality" (core ++ equation) "f{}(b{}())"
    [gloss,"injective-attribute-meaning=injectivity-axiom"] fun e =>
      e matches .finals [.bin .conj _ (.app ⟨"b",[]⟩ []) (.un .neg _ _)]
  for (hook,owner) in [("",Entry.injectiveFunction),(",hook{}(\"RANGEMAP.elementRng\")",.rangeElement)] do
    let text := (core ++ equation).replace "injective{}()" ("injective{}()" ++ hook)
    probe "injectivity provenance" text "f{}(b{}())" ["injective-attribute-meaning=attribute-only"]
      (cited [.constructorAlone,owner])
  let matrix := r#"[]
module TEST
  sort S{} []
  symbol p{}(S{}) : S{} [injective{}(),anywhere{}()]
  symbol q{}(S{}) : S{} [injective{}(),function{}(),anywhere{}()]
  symbol f{}(S{}) : S{} [injective{}(),function{}()]
  symbol r{}(S{}) : S{} [injective{}(),function{}(),hook{}("RANGEMAP.elementRng")]
endmodule []"#
  for t in ["attribute-only","injectivity-axiom","unique-output","injectivity-unless-equated"] do
    for f in ["injective-word","injective-gloss","unique-output","injectivity-unless-equated","rest"] do
      for r in ["injective-word","injective-gloss","injectivity-unless-equated","rest"] do
        for extra in ["","  axiom{} \\top{S{}}() []\n"] do
          let flags := [Point.injectivity.key ++ "=" ++ t, Point.injectiveFunction.key ++ "=" ++ f,
            Point.rangeElement.key ++ "=" ++ r]
          let ctx ← contextFor (matrix.replace "endmodule" (extra ++ "endmodule")) "TEST" "X:S{}" flags
          for (name,reading) in [("p",t),("q",t),("f",f),("r",r)] do
            let h : Head := ⟨name,[]⟩
            let mono := ["injectivity-axiom","injective-word","injectivity-unless-equated"].contains reading
            unless ctx.injective h == mono && ctx.functional h == (reading == "unique-output") do
              throw (IO.userError s!"wrong owner {name} {flags}")
  IO.println "injective ownership 160 signatures"

def convergenceChecks : IO Unit := do
  for (id,root) in [("c9462-growing-equation-doubling","M"),
      ("c9463-growing-equation-branching","M"),("c9465-growing-equality-many-equations","MAIN")] do
    let (text,_,start) ← readControl id
    let initial ← IO.ofExcept (Parser.pattern start)
    check id text root start [] fun e => e == .finals [initial]
  let (text,_,start) ← readControl "c9107-r12fix-union-total"
  check "total singleton image" text "MAIN" start [] fun e =>
    e == .finals [.dv (.app "SortI" []) "9"]
  let once := r#"  sort S{} []
  symbol a{}() : S{} [constructor{}(),functional{}()]
  symbol s{}(S{}) : S{} [constructor{}(),functional{}()]
  symbol f{}(S{}) : S{} [function{}()]
  axiom{R} \equals{S{},R}(f{}(a{}()),f{}(s{}(a{}()))) []
  axiom{R} \equals{S{},R}(f{}(s{}(a{}())),a{}()) []"#
  probe "one expansion before contraction" once "f{}(a{}())" [] fun e =>
    e == .finals [.app ⟨"a",[]⟩ []]
  let (text,_,start) ← readControl "c9459-growing-rule-doubling"
  check "doubling" text "M" start [] fun e => e == .finals []
  let escape := text.replace "endmodule" r#"  axiom{} \rewrites{S{}}(c{}(d{}(X:S{},Y:S{}),Z:S{}),a{}()) [priority{}("10")]
endmodule"#
  check "escape after one step" escape "M" start [] fun e => e == .finals [.app ⟨"a",[]⟩ []]
  let core := r#"  sort S{} []
  symbol a{}() : S{} [constructor{}(),functional{}()]
  symbol b{}() : S{} [constructor{}(),functional{}()]
  symbol c{}() : S{} [constructor{}(),functional{}()]
  symbol d{}() : S{} [constructor{}(),functional{}()]
  symbol guard{}() : S{} [function{}()]
"#
  let winners := core ++ r#"  axiom{} \rewrites{S{}}(\and{S{}}(a{}(),\ceil{S{},S{}}(guard{}())),b{}()) [priority{}("-1")]
  axiom{} \rewrites{S{}}(a{}(),c{}()) []
"#
  let together := winners ++ r#"  axiom{} \rewrites{S{}}(b{}(),d{}()) []
  axiom{} \rewrites{S{}}(c{}(),d{}()) []
"#
  let unresolved := fun e => e == End.unsupported "unsupported:prio-pair"
  probe "divergent winners" winners "a{}()" [] unresolved
  probe "convergent winners" together "a{}()" [] fun e => e == .finals [.app ⟨"d",[]⟩ []]
  probe "unresolved self-loop" (together ++ r#"  axiom{} \rewrites{S{}}(a{}(),a{}()) [priority{}("-2")]"#)
    "a{}()" [] unresolved
  let empty := core ++ r#"  axiom{} \rewrites{S{}}(a{}(),\bottom{S{}}()) [priority{}("10")]
  axiom{} \rewrites{S{}}(a{}(),b{}()) []"#
  probe "empty winner blocks" empty "a{}()" [] fun e => e == .finals []
  probe "empty winner skipped" empty "a{}()" ["rule-blocks-with-undefined-result=undefined-rhs-does-not-block"]
    fun e => e == .finals [.app ⟨"b",[]⟩ []]

private def equationSelectionChecks : IO Unit := do
  let s := KSort.app "S" []
  let a := Pat.app ⟨"a",[]⟩ []
  let b := Pat.app ⟨"b",[]⟩ []
  let bot := Pat.bot s
  let select := fun (rows : List (Int × Option Pat)) =>
    Exec.Equation.uniqueMatch id (fun row => some row.1) rows Prod.snd
  unless select [(1,some a),(1,some b),(1,some bot)] == .Unique bot &&
      select [(1,some bot),(1,some a)] == .Unique bot &&
      select [(1,some a),(2,some bot)] == .Unique a &&
      select [(1,none),(2,some bot)] == .Unique bot &&
      select [(1,some a),(1,none),(1,some b),(2,some bot)] == .Conflict do
    throw (IO.userError "wrong winning rank or bottom selection")
  for id in ["c9404-thin-literal-equation-members","c9405-thin-literal-equation-members-swapped"] do
    let (text,_,start) ← readControl id
    let row := (text.splitOn "\n").find? (·.contains "10.0e-1")
    let some line := row | throw (IO.userError id)
    let duplicate := text.replace line (line ++ "\n" ++ line)
    check id duplicate "MAIN" start [] fun e =>
      e matches .finals [.app ⟨"Lblk",_⟩ [.dv _ "1.0p1x8"]]

private def normalized (x : Request) (e : End) : IO End := do
  let some out := Comparison.normalizeEnd? x e
    | throw (IO.userError s!"refused normal form for {repr e}")
  unless Comparison.normalizeEnd? x out == some out && Comparison.agrees? x e out == some true do
    throw (IO.userError s!"unstable normal form {repr out}")
  return out

private def checkRename (x : Request) (p q : Pat) : IO End := do
  let a := End.finals [p]
  let b := End.finals [q]
  let l ← normalized x a
  let r ← normalized x b
  unless l == r && Comparison.agrees? x a b == some true do
    throw (IO.userError s!"binder-dependent order {repr l} vs {repr r}")
  return l

private def binderOrderChecks : IO Unit := do
  let text := r#"[]
module ORDER
  sort S{} []
  symbol st{}(S{},S{}) : S{} []
  symbol f{}(S{}) : S{} []
  sort SortKItem{} []
  hooked-sort C{} [hook{}("SET.Set"), concat{}(cat{}()), element{}(el{}()), unit{}(nil{}())]
  hooked-symbol cat{}(C{},C{}) : C{} [function{}(), hook{}("SET.concat")]
  hooked-symbol el{}(SortKItem{}) : C{} [function{}(), hook{}("SET.element")]
  hooked-symbol nil{}() : C{} [function{}(), hook{}("SET.unit")]
endmodule []"#
  let x ← IO.ofExcept (Parser.request text "ORDER" "M:S{}" (← readings []))
  unless (P1.refusal x).isNone do throw (IO.userError "invalid comparison fixture")
  let s := KSort.app "S" []
  let v := fun n => Var.mk n s false
  let var := fun n => Pat.var (v n)
  let bind := fun n => Pat.bind .ex s (v n)
  let st := fun a b => Pat.app ⟨"st",[]⟩ [var a,var b]
  let f := fun a => Pat.app ⟨"f",[]⟩ [var a]
  let both := Pat.bin .conj s
  let eq := Pat.cmp .eq s s
  let pair := fun a b => bind a (bind b (both (st a b) (eq (f a) (f b))))
  let single := fun a => bind a (both (var a) (eq (var a) (var "M")))
  let _ ← checkRename x (pair "X" "Y") (pair "Y" "X")
  let _ ← checkRename x (single "A") (single "Z")
  let ceil := Pat.test .ceil s s
  let nested := fun a b => bind a (both (var a) (ceil (bind b (eq (var b) (var "M")))))
  let _ ← checkRename x (nested "A" "A") (nested "X" "Z")
  let conditions := fun a => both (eq (f a) (var "M")) (eq (f "M") (var a))
  let _ ← checkRename x (bind "A" (both (var "A") (conditions "A")))
    (bind "Z" (both (var "Z") (conditions "Z")))
  let tied := fun a => ceil (bind a (f a))
  let ties ← normalized x (.finals [both (var "M") (both (tied "Z") (tied "A"))])
  unless ties == .finals [both (var "M") (both (tied "VarAlpha0") (tied "VarAlpha1"))] do
    throw (IO.userError "alpha-equivalent operands lost multiplicity")
  let reserved := { x with start := st "M" "VarAlpha0" }
  let .finals [.bind _ _ fresh _] ← checkRename reserved (single "A") (single "Z")
    | throw (IO.userError "missing outer binder")
  unless fresh.name == "VarAlpha1" &&
      Comparison.agrees? reserved (.finals [var "M"]) (.finals [var "VarAlpha0"]) == some false do
    throw (IO.userError "free start variable captured or renamed")
  let item := KSort.app "SortKItem" []
  let set := KSort.app "C" []
  let el := fun n => Pat.app ⟨"el",[]⟩ [.var ⟨n,item,false⟩]
  let cat := fun a b => Pat.app ⟨"cat",[]⟩ [a,b]
  let collection := fun a b => Pat.bind .ex set ⟨a,item,false⟩
    (.bind .ex set ⟨b,item,false⟩ (cat (el a) (cat (el b) (el a))))
  let sets := { x with start := Pat.app ⟨"nil",[]⟩ [] }
  let out ← checkRename sets (collection "A" "Z") (collection "Z" "A")
  let expected := cat (el "VarAlpha1") (cat (el "VarAlpha0") (el "VarAlpha0"))
  unless out == .finals [.bind .ex set ⟨"VarAlpha0",item,false⟩
      (.bind .ex set ⟨"VarAlpha1",item,false⟩ expected)] do
    throw (IO.userError "incorrect set order or multiplicity")

def normalizationChecks : IO Unit := do
  binderOrderChecks
  equationSelectionChecks
  let (text,root,start) ← readControl "c794-resid-dropped-by-ite"
  check "partial dropped operand" text root start [] fun e =>
    e matches .finals [.bin .conj _ (.app _ [.app ⟨"Lbla",_⟩ []])
      (.test .ceil _ _ (.app ⟨"Lblf",_⟩ [_]))]
  let (text,_,start) ← readControl "c11736-premise-rederive-nested-splits-a"
  for variant in [text,((text.replace "X0:SortS{}" "C:SortS{}").replace "X1:SortS{}" "A:SortS{}").replace
      "X2:SortM{}" "E:SortM{}"] do
    check "nested sibling" variant "M" start [] fun e => e == .finals [.app ⟨"Lbltwo",[]⟩ []]
  let bare := "  sort S{} []\n  sort T{} []\n"
  let universal := r#"\forall{S{}}(X:T{},\bottom{S{}}())"#
  let .ok pat := Parser.pattern universal | throw (IO.userError "bad quantifier")
  for witness in ["", "  symbol w{}() : T{} [function{}()]", "  symbol w{}() : T{} [functional{}()]"] do
    let ctx ← contextFor ("[]\nmodule TEST\n" ++ bare ++ witness ++ "\nendmodule []") "TEST" universal []
    unless (ctx.emptyAll pat == .bot (.app "S" [])) == witness.contains "functional" do
      throw (IO.userError "unchecked universal witness")
  let partialEq := r#"  sort S{} []
  symbol a{}() : S{} [constructor{}(),functional{}()]
  symbol b{}() : S{} [constructor{}(),functional{}()]
  symbol p{}() : S{} [function{}()]
  symbol f{}(S{}) : S{} [function{}()]
  axiom{R} \implies{R}(\ceil{S{},R}(p{}()),\equals{S{},R}(f{}(X:S{}),b{}())) [priority{}("40")]"#
  let .ok call := Parser.pattern "f{}(a{}())" | throw (IO.userError "bad call")
  probe "incomplete premise coverage" partialEq "f{}(a{}())" [] fun e => e == .finals [call]
  let complete := partialEq ++ r#"
  axiom{R} \implies{R}(\top{R}(),\equals{S{},R}(f{}(Y:S{}),a{}())) [priority{}("50")]"#
  probe "complete premise coverage" complete "f{}(a{}())" [] fun e =>
    e matches .finals [.bin .conj ..,.bin .conj ..]

def floatBudgetChecks : IO Unit := do
  let rs ← readings []
  let rest ← readings ["float-thin-format-finite-data=rest"]
  let key := Exec.Context.floatKey? rs
  for t in ["1.0p1x1","0.49999p1x2","0.5p1x2","1.5p1x2","1.0p1x19"] do
    unless (key t).isNone do throw (IO.userError s!"unexpected thin key {t}")
  for (t,v) in [("0.50001p1x2","1.0p1x2"),("1.49999p1x2","1.0p1x2"),
      ("1.50001p1x2","2.0p1x2"),("1.0p1x18","1.0p1x18")] do
    unless key t == some v && (Exec.Context.floatKey? rest t).isNone do
      throw (IO.userError s!"thin interval {t}")
  let loose ← readings ["float-zero-literal-sign=rest","float-nan-literal-identity=rest"]
  for t in ["0.0p1x2","-0.0p1x2","NaNp1x2"] do
    unless (Exec.Context.floatKey? loose t).isNone && (key t).isSome do
      throw (IO.userError s!"disputed float {t}")
  for id in ["c6315-survkill-t141-thin-pair-apart","c8940-burnmisc-thin-same"] do
    let (text,_,start) ← readControl id
    let .ok initial := Parser.pattern start | throw (IO.userError start)
    check id text "C-T141-THIN-PAIR-APART" start [] fun e =>
      e == .finals [if id.startsWith "c6315" then initial else .app ⟨"Lblb",[]⟩ []]
  for (id,result) in [("c10152-t90-infinity-spelling-sort-variable","-Infinity"),
      ("c10153-t90-nan-spelling-sort-variable","1.0")] do
    let (text,root,start) ← readControl id
    check id text root start [] fun e => e == .finals [.dv (.app "SortF" []) result]
  let (text,root,start) ← readControl "c7136-readord3-claim-dv-no-occurrence"
  check "integer-only claim" text root start [] fun e => e == .undetermined Rulings.splitId
  let (text,_,start) ← readControl "c7323-readord-two-covers-long-first"
  let covers := (text.splitOn "\n").filter (·.contains "\\or{")
  let [a,b] := covers | throw (IO.userError "expected two covers")
  let reversed := (text.replace a "%cover%").replace b a |>.replace "%cover%" b
  for source in [text, reversed] do
    check "two covers" source "L3-06-B" start [] fun e => e == .finals [.app ⟨"Lblb",[]⟩ []]
    let tied := source.replace a (b.replace "Lbla" "Lblc")
    let ctx ← contextFor tied "L3-06-B" start []
    unless ctx.enumerate? (.app "SortS" []) == some [.app ⟨"Lbla",[]⟩ [],.app ⟨"Lblb",[]⟩ []] do
      throw (IO.userError "unstable cover tie")

def looseChecks : IO Unit := do
  let (text,root,start) ← readControl "c5500-kdmemprobe-wtonto-member-args-omitted-apart-nomodel"
  check "ordinary outside constructor" text root start [] (cited [.overloadUncovered,.writtenFacts])
  for attr in ["comm","assoc","idem"] do
    let decl := "symbol Lbla{}(SortS{}, SortS{}) : SortS{} [constructor{}(), " ++ attr ++ "{}()]"
    let app := "Lbla{}(X:SortS{}, Y:SortS{})"
    let cover := "\\exists{SortS{}}(X:SortS{},\\exists{SortS{}}(Y:SortS{}," ++ app ++ "))"
    let source := ((text.replace "symbol Lbla{}() : SortS{} [constructor{}()]" decl).replace
      "Lbla{}()))" (app ++ "))")).replace "Lbla{}(), \\bottom" (cover ++ ", \\bottom")
    for flags in [[],["constructor-terms-finite=one-step"],
        ["overload-uncovered-arguments=overload-equal-covered-only"]] do
      check attr source root "Lble{}()" flags fun e => e == .finals [.app ⟨"Lble",[]⟩ []]

def arityChecks : IO Unit := do
  let (text,root,start) ← readControl "c5905-krules2-t207-world-off-sort-none"
  check "unary getc" text root start [] fun e => e == .finals []
  let unary := r#"Lblg{}(\dv{SortN{}}("5"))"#
  for (key,call,source) in [("nullary getc","Lblg{}()",
      (text.replace "Lblg{}(SortN{})" "Lblg{}()").replace unary "Lblg{}()"),
      ("unary time",unary,text.replace "IO.getc" "IO.time")] do
    let written := "  axiom{R} \\exists{R}(V:SortR{},\\equals{SortR{},R}(V:SortR{}," ++ call ++ ")) []\n"
    let .ok result := Parser.pattern ("Lblc{}(" ++ call ++ ")") | throw (IO.userError key)
    for variant in [source,source.replace "endmodule" (written ++ "endmodule")] do
      check key variant root start [] fun e => e == .finals [result]

def provenanceChecks : IO Unit := do
  let (text,root,start) ← readControl "c5623-q31-wholeinje-injective-shared-value-nomodel"
  check "cast needed" text root start [] (cited [.coherence,.injectiveAlone,.writtenFacts])
  let extra := r#"  symbol inj2{From, To}(From) : To [sortInjection{}()]
  symbol z2{}() : SortT{} []
  axiom{R} \exists{R}(Val:SortT{},\equals{SortT{},R}(Val:SortT{},z2{}())) []
  axiom{} \not{SortT{}} (\and{SortT{}} (Lblz{}(), z2{}())) []"#
  let source := (text.replace r#"  axiom{} \not{SortV{}} (\and{SortV{}} (Lblu{}(), Lblv{}())) []"# extra).replace
    "LblL{}(Lblv{}(), Lblz{}())" "LblL{}(Lblv{}(), z2{}())"
  for variant in [source,source.replace "[subsort{SortV{}, SortT{}}()]" "[]"] do
    let ctx ← contextFor variant root start []
    unless !uniqueInjection ctx.sig do throw (IO.userError "duplicate injection missed")
    check "second argument" variant root start [] (cited [.injectiveAlone,.writtenFacts])
    check "second argument, injective function" (variant.replace "anywhere{}()" "function{}()")
      root start [] (cited [.injectiveFunction,.writtenFacts])
  let (text,root,start) ← readControl "c4570-multisort-h2-related-nomodel"
  check "String outputs" text root start [] (cited [.hookAttribute,.writtenFacts])
  let premise := r#"symbol Lbls2j{}(SortString{}) : SortJSON{} [function{}()]
  axiom{R} \exists{R}(V:SortJSON{},\equals{SortJSON{},R}(V:SortJSON{},Lbls2j{}(X:SortString{}))) []"#
  let written := text.replace
    r#"hooked-symbol Lbls2j{}(SortString{}) : SortJSON{} [function{}(), hook{}("JSON.string2json")]"# premise
  check "written premise, String outputs" written root start [] (cited [.hookAttribute,.writtenFacts])
  let ordinary := (((written.replace "(SortJSON{}) : SortString{}" "(SortJSON{}) : SortS{}").replace
    "\\equals{SortString{}, R}" "\\equals{SortS{}, R}").replace
    r#"\and{SortString{}} (\dv{SortString{}}("1"), \top{SortString{}} ())"# "\\and{SortS{}} (Lblgo{}(), \\top{SortS{}} ())").replace
    r#"\and{SortString{}} (\dv{SortString{}}("2"), \top{SortString{}} ())"# "\\and{SortS{}} (Lbld{}(), \\top{SortS{}} ())"
  let tagged := ordinary.replace premise ("hooked-" ++ premise.replace "[function{}()]"
    r#"[function{}(), hook{}("UNRELATED.hook")]"#)
  for source in [ordinary,tagged] do
    check "ordinary outputs" source root start [] (cited [.writtenFacts])

def substRun (ctx : Exec.Context) (p : Pat) : IO Builtin.Result := do
  let .app h ps := p | throw (IO.userError "expected application")
  let some call := Builtin.call? ctx.sig h ps | throw (IO.userError "ill-sorted substitution")
  unless Builtin.Substitution.ready ctx.sig h call.op.result ps do
    throw (IO.userError "substitution not ready")
  return Builtin.Substitution.host ctx.sig ctx.readings call

def substChecks : IO Unit := do
  let (text,root,start) ← readControl "c1490-kdsubst-t476-substone"
  let ctx ← contextFor text root start []
  let v := KSort.app "SortKVar" []
  let val := KSort.app "SortVal" []
  let exp := KSort.app "SortExp" []
  let item := Builtin.Collections.item
  let cast := fun a b p => Pat.app (injection a b).head [p]
  let lit := Pat.dv v
  let up := fun n => cast v item (lit n)
  let variableAt := fun n => cast v exp (lit n)
  let sub := fun s p u => Pat.app ⟨"Lblsubst",[s]⟩ [p,u,up "x"]
  let direct := sub v (lit "x") (up "y")
  let chain := sub v (lit "x") (cast exp item (variableAt "y"))
  unless (← substRun ctx direct) == .singleton (lit "y") && (← substRun ctx chain) == .unknown &&
      ctx.normalize direct == lit "y" && ctx.normalize chain == lit "y" do
    throw (IO.userError "incoherent substitution graph")
  let lam := fun n p => cast val exp (.app ⟨"Lbllambda",[]⟩ [lit n,p])
  let app := fun a b => Pat.app ⟨"Lblapp",[]⟩ [a,b]
  let nested := lam "z" (lam "x" (variableAt "x"))
  let capture := sub exp (lam "y" (variableAt "x")) (up "y")
  unless (← substRun ctx (sub exp nested (up "y"))) == .singleton nested &&
      (← substRun ctx capture) == .singleton capture && ctx.normalize capture == capture do
    throw (IO.userError "shadowing or capture")
  for attr in ["binder{SortExp{}}()",r#"binder{}("payload")"#] do
    let malformed ← contextFor (text.replace "binder{}()" attr) root start []
    unless (← substRun malformed (sub exp (lam "x" (variableAt "x")) (up "y"))) ==
        .singleton (lam "y" (variableAt "y")) do throw (IO.userError attr)
  unless ctx.singleton (lit "_x1") do throw (IO.userError "valid KVar missed")
  for n in ["","0x","a-b","x ","x'"] do
    unless !ctx.knownToken v n && !ctx.singleton (lit n) &&
        (← substRun ctx (sub v (lit n) (up "y"))) == .unknown do
      throw (IO.userError s!"invalid KVar accepted {n}")
  let (many,modName,initial) ← readControl "c1493-kdsubst-t476-substmany"
  let mc ← contextFor many modName initial []
  let bind := fun a b => Pat.app ⟨"Lblbind",[]⟩ [up a,up b]
  let map := Pat.app ⟨"Lblmerge",[]⟩ [bind "x" "y",bind "y" "z"]
  let simultaneous := Pat.app ⟨"Lblsubsts",[exp]⟩ [app (variableAt "x") (variableAt "y"),map]
  unless mc.normalize simultaneous == app (variableAt "y") (variableAt "z") do
    throw (IO.userError "recursive substitution of a replacement")
  let extra := r#"  sort U{} []
  symbol a{}() : U{} [constructor{}(), functional{}()]
  axiom{R} \exists{R}(V:SortKItem{},\equals{SortKItem{},R}(V:SortKItem{},inj{U{},SortKItem{}}(X:U{}))) [subsort{U{},SortKItem{}}()]
  axiom{} \or{U{}}(a{}(),\bottom{U{}}()) [constructor{}()]
  axiom{} \exists{U{}}(X:U{},\exists{U{}}(Y:U{},\not{U{}}(\equals{U{},U{}}(X:U{},Y:U{})))) []
endmodule"#
  let weak ← contextFor (text.replace "endmodule" extra) root start
    ["functional-attribute-meaning=stated-laws-only","constructor-term-value-count=at-least-one"]
  let u := KSort.app "U" []
  let a := Pat.app ⟨"a",[]⟩ []
  unless !weak.singleton a && (← substRun weak (sub u a (up "y"))) == .unknown &&
      (← substRun weak (sub exp (variableAt "x") (cast u item a))) == .unknown do
    throw (IO.userError "multivalued constructor treated as a singleton")
  IO.println "substitution coherence, binders and cardinality checked"

def stuckChecks : IO Unit := do
  let source := r#"[]
module TEST
  sort S{} []
  symbol a{}() : S{} [constructor{}(),functional{}()]
  symbol b{}() : S{} [constructor{}(),functional{}()]
  symbol p{}() : S{} [function{}()]
  symbol f{}(S{}) : S{} [function{}()]
  symbol wrap{}(S{}) : S{} [function{}(),total{}()]
  symbol pair{}(S{},S{}) : S{} [constructor{}(),functional{}()]
  axiom{R} \implies{R}(\equals{S{},R}(p{}(),a{}()),\equals{S{},R}(f{}(X:S{}),b{}())) []
endmodule []"#
  let s := KSort.app "S" []
  let term := fun n => Pat.app ⟨n,[]⟩ []
  let f := fun x => Pat.app ⟨"f",[]⟩ [x]
  let wrap := fun x => Pat.app ⟨"wrap",[]⟩ [x]
  let pair := fun x y => Pat.app ⟨"pair",[]⟩ [x,y]
  let p := term "p"
  let nested := wrap (wrap p)
  let fa := f (term "a")
  let distinct := pair fa (f (term "b"))
  let repeated := pair fa fa
  for mode in ["applied-blocks","undefined-rhs-does-not-block"] do
    let ctx ← contextFor source "TEST" "a{}()" ["rule-blocks-with-undefined-result=" ++ mode]
    let parts := ctx.caseParts s repeated
    unless parts.map (fun q => (Exec.splitConditions q).1) == [pair (term "b") (term "b"),repeated] do
      throw (IO.userError s!"inconsistent repeated calls {repr parts}")
    for q in [distinct,f p,f nested,f (.var ⟨"X",s,false⟩)] do
      unless ctx.caseParts s q == [q] do throw (IO.userError "invalid case split")
    let .ok guardPat := ctx.blocker s nested | throw (IO.userError "missing blocker")
    unless guardPat == (if mode == "applied-blocks" then .top s else .test .ceil s s p) do
      throw (IO.userError s!"wrong blocker {mode}")
  IO.println "stuck calls and both blocker readings checked"

private def reuseChecks : IO Unit := do
  let s := KSort.app "S" []
  let leaf := Pat.dv s "a"
  let tail := Pat.app ⟨"wrap",[]⟩ [.bin .conj s leaf leaf]
  let repeated := Pat.app ⟨"pair",[]⟩ [tail,tail]
  let some cached := Exec.Context.SizeTree.measure [] tail tail.nodeCount
    | throw (IO.userError "failed to size term at exact cap")
  for p in [tail,repeated,.bin .conj s tail repeated] do
    for limit in [0,p.nodeCount - 1,p.nodeCount,p.nodeCount + 1] do
      let measured := Exec.Context.SizeTree.measure [cached.val] p limit
      unless measured.isSome == p.fits limit do
        throw (IO.userError "cache changed the expansion budget")
  for (input,expected) in [("aBCd","BC"),("あß🌍z","ß🌍")] do
    let some out := Builtin.Text.sliceAnswer [] (input,1,3,())
      | throw (IO.userError "missing substring")
    unless out.val == some expected do throw (IO.userError "incorrect substring offsets")

def evalModeChecks : IO Unit := do
  reuseChecks
  let text ← IO.FS.readFile "tools/recursive.kore"
  let start := "peel{}(" ++ String.join (List.replicate 40 "succ{}(") ++ "zero{}()" ++
    String.ofList (List.replicate 41 ')')
  let flags := ["functional-attribute-meaning=functional-axiom", "constructor-attribute-meaning=no-confusion"]
  let (_,rs,_,mode) ← IO.ofExcept (CLI.options ("--eval-mode=cbv" :: flags))
  let x ← IO.ofExcept (Parser.request text "RECURSIVE" start rs)
  let host := Backend.runtime.host x
  let ctx := Exec.Context.make { x with evalMode := mode } host
  let zero := Pat.app ⟨"zero",[]⟩ []
  unless ctx.info.equations.size == 1 && ctx.groundMode && ctx.normalize x.start == zero do
    throw (IO.userError "single-head recursion did not reach zero")
  let .answer (.finals [p]) true := CLI.evaluate text "RECURSIVE" start rs (some 2) true mode
    | throw (IO.userError "single-head replay failed")
  unless p == zero do throw (IO.userError "unexpected replay result")
  let many : Exec.Equation.Index := (List.range 257).foldl (fun m i => m.insert (toString i) []) {}
  let large := fun m => { ctx with info := { ctx.info with evalMode := m, equationTable := .mk fun _ => many } }
  unless !(Exec.Context.make x host).groundMode && (large .auto).groundMode &&
      (large .cbv).groundMode && !(large .step).groundMode do
    throw (IO.userError "incorrect evaluation mode selection")
  IO.println "evaluation modes and recursive replay checked"

def collectionIndexChecks : IO Unit := do
  let text := r#"[]
module KEYS
  sort K{} [hasDomainValues{}()]
  sort SortKItem{} []
  symbol wrap{}(K{}) : SortKItem{} [constructor{}(),functional{}(),injective{}()]
endmodule []"#
  let rs ← readings ["hookless-token-literal=distinct-elements"]
  let .ok req := Parser.request text "KEYS" "X:K{}" rs | throw (IO.userError "bad token probe")
  let sig := req.signature
  let cache := Builtin.Equality.prepare sig rs
  let reader := Builtin.Equality.nestedReader cache 1
  let u : Builtin.Collections.Runtime :=
    ⟨sig,rs,reader.accept sig rs,reader.compare sig rs,reader.index sig rs⟩
  let row := fun x =>
    let k := Pat.app ⟨"wrap",[]⟩ [.dv (.app "K" []) x]
    (k,k)
  let some index := u.index (row "a").1 | throw (IO.userError "missing token index")
  let keys := ["a","b","c"].map row
  let dup := keys ++ [row "b"]
  let mixed := keys ++ [(.var ⟨"V",Builtin.Collections.item,false⟩,(row "b").1)]
  unless index.distinct {} keys && !index.distinct {} dup && !index.distinct {} mixed &&
      u.checkKeys .set keys == some true && u.checkKeys .map dup == some false &&
      u.checkKeys .map mixed == none && u.checkKeys .list dup == some true do
    throw (IO.userError "incorrect collection key classification")
  IO.println "collection keys, duplicate and undecided comparisons checked"
