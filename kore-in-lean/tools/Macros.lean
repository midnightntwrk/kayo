import tools.Elaboration

open KoreLean KoreLean.Rulings

namespace Elaboration

def removed (x : Request) (n : String) : Bool :=
  let ss := x.signature.sentences
  !x.signature.symbols.contains n && !(Parser.RuleAliases.aliases ss).contains n &&
    !Parser.RuleAliases.mentions [n] x.start &&
    ss.all (fun sent => !(Parser.RuleAliases.sentencePatterns sent).any (Parser.RuleAliases.mentions [n])) &&
    Parser.RuleAliases.surviving x

def aliasCycles : IO Unit := do
  let rs ← readings []
  for id in ["c92-alias-recursive","c96-alias-recursive-unread","c650-alias-recursive-start",
      "c651-alias-recursive-beside-fixpoint",
      "c12610-alias-siblings-over-recursive-eighteen","c12611-alias-diamonds-over-recursive-eighteen"] do
    let (text,root,start) ← control id
    let raw ← written text root start rs
    let refusal := "kk:t481-recursive-alias"
    expect id (P1.refusal raw == some refusal && (← answer id text root start rs) == .refused refusal)
  let (literal,modName,initial) ← control "c3506-alias-rec-literal-axiom"
  expect "c3506 precedence" ((← answer "c3506" literal modName initial rs) ==
    .refused "kk:t751-string-literal-pattern")
  let recursive ← mutate literal r#"axiom{} "abc" []"# ""
  expect "c3506 without literal" ((← answer "c3506 without literal" recursive modName initial rs) ==
    .refused "kk:t481-recursive-alias")
  for (id,n,result) in [("c1921-kdt691alias-assoc-one-operand-alias-unapplied","rec",b),
      ("c7606-endkind-ref-t481-claim-only","loop",a)] do
    let (text,root,start) ← control id
    let raw ← written text root start rs
    expect id (Parser.RuleAliases.elaborate raw matches .error (.unsupported "unsupported:alias"))
    let y ← elaborated text root start rs
    expect id (removed y n && (← answer id text root start rs) == .finals [result])
  let (text,root,start) ← control "c91-alias-applied"
  let mixed := r#"  alias ghost{}(SortS{}) : SortS{} where ghost{}(@X:SortS{}) := \not{SortS{}}(loop{}(@X:SortS{})) []
  alias loop{}(SortS{}) : SortS{} where loop{}(X:SortS{}) := ghost{}(X:SortS{}) []"#
  let self := "  alias self{}(SortS{}) : SortS{} where self{}(X:SortS{}) := self{}(X:SortS{}) []"
  let mutualSet := r#"  alias ping{}(SortS{}) : SortS{} where ping{}(@X:SortS{}) := pong{}(@X:SortS{}) []
  alias pong{}(SortS{}) : SortS{} where pong{}(@X:SortS{}) := ping{}(@X:SortS{}) []"#
  let other := text ++ "\nmodule OTHER\n  import " ++ root ++ " []\n" ++ mixed ++ "\nendmodule []"
  for (label,body) in [("mixed",← extend text mixed),("self",← extend text self),
      ("self set",← extend text (self.replace "X:" "@X:")),("mutual set",← extend text mutualSet),
      ("mutual",← extend text (mutualSet.replace "@X:" "X:")),("other module",other)] do
    let x ← written body root start rs
    expect label ((P1.refusal x).isNone && !Parser.RuleAliases.acyclic (x.definition.modules.flatMap KModule.sentences))
    expect label ((← answer ("alias cycles " ++ label) body root start rs) == Parser.RuleAliases.ticket)

def aliasChains : IO Unit := do
  let (text,root,start) ← control "c91-alias-applied"
  let rs ← readings []
  let drop := "  alias drop{}(SortS{}) : SortS{} where drop{}(X:SortS{}) := Lbla{}() []"
  let nonlinear := "  symbol pair{}(SortS{},SortS{}) : SortS{} []\n" ++
    "  alias dup{}(SortS{}) : SortS{} where dup{}(X:SortS{}) := pair{}(X:SortS{},X:SortS{}) []"
  let dup ← elaborated (← extend text nonlinear) root "dup{}(Lbla{}())" rs
  expect "nonlinear element formal" (removed dup "dup" && dup.start == .app ⟨"pair",[]⟩ [a,a])
  let modules := "[]\nmodule MAIN\n  sort SortS{} []\n  symbol Lbla{}() : SortS{} []\n" ++
    "endmodule []\nmodule OTHER\n  import MAIN []\n"
  for decl in [drop,nonlinear] do
    let body := modules ++ decl ++ "\nendmodule []"
    let x ← written body "MAIN" "Lbla{}()" rs
    expect "other module macro" ((P1.refusal x).isNone && Parser.RuleAliases.acyclic
      (x.definition.modules.flatMap KModule.sentences))
    expect "other module macro" ((← answer "alias chains other module" body "MAIN" "Lbla{}()" rs) ==
      Parser.RuleAliases.ticket)
  for (n,actual,arg) in [("cut",r#"\not{SortS{}}(@X:SortS{})"#,r#"\top{SortS{}}()"#),
      ("via","@X:SortS{}",r#"\bottom{SortS{}}()"#)] do
    let body ← extend text (drop ++ "\n  alias " ++ n ++ "{}(SortS{}) : SortS{} where " ++ n ++
      "{}(@X:SortS{}) := drop{}(" ++ actual ++ ") []")
    let initial := n ++ "{}(" ++ arg ++ ")"
    let y ← elaborated body root initial rs
    expect n (removed y n && removed y "drop" && y.start == a &&
      Parser.RuleAliases.aliases y.signature.sentences == ["fwd","back","id"])
    expect n ((← answer ("alias chains " ++ n) body root initial rs) == .finals [b])
  let capture := r#"  alias inner{}(SortS{}) : SortS{} where inner{}(X:SortS{}) := \exists{SortS{}}(Y:SortS{},X:SortS{}) []
  alias cap{}(SortS{}) : SortS{} where cap{}(@X:SortS{}) := inner{}(@X:SortS{}) []"#
  for sentence in [r#"  axiom{} \equals{SortS{},SortS{}}(cap{}(Y:SortS{}),cap{}(Y:SortS{})) []"#,
      r#"  axiom{} \rewrites{SortS{}}(Lbla{}(),cap{}(Y:SortS{})) []"#] do
    let body ← extend text (capture ++ "\n" ++ sentence)
    let x ← written body root start rs
    let ss := x.signature.sentences
    expect "alias containment macros" ((P1.refusal x).isNone &&
      Parser.RuleAliases.macros ss x (Parser.RuleAliases.hot ss) == ["inner","cap"])
    expect "alias containment" ((← answer "alias containment" body root start rs) == Parser.RuleAliases.ticket)

def aliasContainment : IO Unit := do
  let (text,root,start) ← control "c91-alias-applied"
  let rs ← readings []
  let broken := r#"  alias broken{}(SortS{},SortS{}) : SortS{} where broken{}(@U:SortS{}, Y:SortS{}) := \rewrites{SortS{}}(@U:SortS{}, Y:SortS{}) []"#
  let discarded := r#"  alias broken{}(SortS{},SortS{}) : SortS{} where broken{}(@U:SortS{}, Y:SortS{}) := Y:SortS{} []"#
  let eq := fun (p : String) => "\n  axiom{} \\equals{SortS{},SortS{}}(" ++ p ++ ", " ++ p ++ ") []"
  let zero := r#"  alias zero{}() : SortS{} where zero{}() := \rewrites{SortS{}}(Lbla{}(),Lblb{}()) []"#
  let neg := r#"  alias bad{}(SortS{}) : SortS{} where bad{}(@X:SortS{}) := \not{SortS{}}(@X:SortS{}) []"#
  let indirect := r#"  alias neg{}(SortS{}) : SortS{} where neg{}(X:SortS{}) := \not{SortS{}}(X:SortS{}) []
  alias bad{}(SortS{}) : SortS{} where bad{}(@X:SortS{}) := neg{}(@X:SortS{}) []"#
  let capture := r#"  alias capture{}(SortS{}) : SortS{} where capture{}(@X:SortS{}) := \exists{SortS{}}(Y:SortS{},@X:SortS{}) []"#
  let hidden := r#"  alias wrap{}(SortS{}) : SortS{} where wrap{}(@X:SortS{}) := broken{}(@X:SortS{},Lbla{}()) []"#
  for (label,extra) in [("unused",broken),("tautology",broken ++ eq "broken{}(Lbla{}(),Lblb{}())"),
      ("capture",capture ++ eq "capture{}(Y:SortS{})"),
      ("recursive claim",r#"  alias loop{}(SortS{}) : SortS{} where loop{}(@X:SortS{}) := \not{SortS{}}(loop{}(@X:SortS{})) []
  claim{} loop{}(Lbla{}()) []"#),
      ("attribute",discarded ++ "\n  claim{} Lbla{}() [broken{}(Lbla{}(),Lblb{}())]"),
      ("hidden rewrite",discarded ++ eq "broken{}(back{SortS{}}(Lbla{}(),Lblb{}()),Lbla{}())"),
      ("nested nullary",third ++ "\n" ++ zero ++ "\n  axiom{} fwd{SortS{}}(Lblc{}(),zero{}()) []"),
      ("nested supported",eq "fwd{SortS{}}(Lbla{}(),Lblb{}())"),
      ("nested forward","  axiom{} fwd{SortS{}}(Lbla{}(),back{SortS{}}(Lbla{}(),Lblb{}())) []")] do
    let body ← extend text extra
    let x ← written body root start rs
    expect label ((P1.refusal x).isNone)
    expect label ((← answer ("aliasContainment " ++ label) body root start rs) == Parser.RuleAliases.ticket)

  let bottom := r#"broken{}(\bottom{SortS{}}(),Lbla{}())"#
  let chain := r#"  alias inner{T}(T,T) : T where inner{T}(@X:T,Y:T) := Y:T []
  alias outer{T}(T,T) : T where outer{T}(@X:T,Y:T) := inner{T}(Y:T,Y:T) []
  alias via{T}(T) : T where via{T}(X:T) := outer{T}(\bottom{T}(),X:T) []
  claim{} \equals{SortS{},SortS{}}(outer{SortS{}}(Lblb{}(),Lbla{}()),via{SortS{}}(Lbla{}())) []"#
  for (label,n,extra,initial) in [
      ("dependent macro","wrap",discarded ++ "\n" ++ hidden,start),
      ("discarded unused","broken",discarded,start),
      ("discarded tautology","broken",discarded ++ eq "broken{}(Lbla{}(),Lblb{}())",start),
      ("discarded bottom","broken",discarded ++ eq bottom,bottom),
      ("negation unused","bad",neg,start),
      ("negation tautology","bad",neg ++ eq "bad{}(Lbla{}())",start),
      ("indirect negation","bad",indirect,start),
      ("nested macros","inner",chain,"outer{SortS{}}(Lbla{}(),Lbla{}())")] do
    let body ← extend text extra
    let y ← elaborated body root initial rs
    expect label (removed y n && y.start == a)
    if n == "inner" then
      expect "expanded dependencies" (removed y "outer" && removed y "via")
      expect "expanded claim" (y.signature.sentences.contains (.claim ⟨[],.cmp .eq s s a a,[]⟩))
    let compile := Backend.runtimeCompiler
    let some report := Exec.runValid compile y 200 | fail label
    expect (label ++ " graph") (report.answer == .finals [b] && Exec.verify compile y report)
    expect label ((← answer label body root initial rs) == .finals [b])
  let multi := (← extend text discarded) ++ "\nmodule OTHER\nendmodule []"
  expect "multiple modules" ((← answer "multiple modules" multi root start rs) == Parser.RuleAliases.ticket)

def mintMacros : IO Unit := do
  let rs ← readings []
  for (id,key,marks) in [
      ("c6941-mintcensus-t454-start-literal-unused-alias-argument","SortW",[16,8]),
      ("c6944-mintcensus3-t454-dropped-marks-axiom-and-start","SortEight",[16,8]),
      ("c6945-mintcensus3-t454-axiom-literal-unused-alias-argument","SortW",[16,8]),
      ("c6948-mintcensus3-t454-alias-right-side-literal","SortW",[16,8]),
      ("c6953-mintcensus3-t823-dropped-non-literal-string","SortEight",[])] do
    let (text,root,start) ← control id
    let x ← written text root start rs
    let y ← elaborated text root start rs
    let t := word "SortM" key
    expect (id ++ " census") (removed y "boot" && y.start == name "Lblgo" &&
      y.signature.writtenCensus == x.start :: Builtin.MInt.written x.signature &&
      Builtin.MInt.census y.signature t == marks && (Builtin.MInt.width? y.signature rs t).isNone)
    let [rule] := x.signature.rules | fail id
    expect id ((← answer id text root start rs) == .finals [rule.rhs])

def mintRoots : IO Unit := do
  let (text,root,start) ← control "c3650-param5-t823-no-width"
  let rs ← readings []
  let t := word "SortMInt" "SortW"
  let lit := r#"  alias lit{W}() : SortMInt{W} where lit{W}() := \dv{SortMInt{W}}("0p16") []"#
  let eq := r#"{} \equals{SortMInt{SortW{}},SortS{}}(lit{SortW{}}(), lit{SortW{}}()) "#
  let forward := "alias via{}() : SortMInt{SortW{}} where via{}() := lit{SortW{}}() []"
  let base ← elaborated text root start rs
  let [rule] := base.signature.rules | fail "mintRoots base"
  expect "c3650" ((Builtin.MInt.census base.signature t).isEmpty &&
    (Builtin.MInt.width? base.signature rs t).isNone &&
    (← answer "c3650" text root start rs) == .finals [rule.rhs])
  let int := KSort.app "SortInt" []
  let concrete := End.finals [.app ⟨"Lblc",[]⟩
    [.dv t "5p16",.dv t "5p16",.dv (word "SortMInt" "Sort8") "5p8",.dv int "16"]]
  let boot := "  alias boot{}(SortS{}) : SortS{} where boot{}(@X:SortS{}) := Lblgo{}() []"
  let unrelated := r#"  alias boot{}(SortS{}) : SortS{} where boot{}(X:SortS{}) := Lblgo{}() []
  axiom{} \equals{SortS{},SortS{}}(boot{}(Lblgo{}()),boot{}(Lblgo{}())) []
  claim{} \equals{SortMInt{SortW{}},SortS{}}(\dv{SortMInt{SortW{}}}("0p16"),\dv{SortMInt{SortW{}}}("0p16")) []"#
  let extra := boot.replace "boot" "extra"
  for extraMacro in ["",extra] do
    for unused in ["",lit.replace "0p16" "0p8"] do
      let body ← extend text (String.intercalate "\n" [unrelated,extraMacro,unused])
      let raw ← written body root start rs
      let y ← elaborated body root start rs
      expect "word census written" (Builtin.MInt.census raw.signature t == [16,16] &&
        Builtin.MInt.width? raw.signature rs t == some 16)
      expect "word census expanded" (removed y "boot" && removed y "extra" &&
        Builtin.MInt.census y.signature t == [16] && Builtin.MInt.width? y.signature rs t == some 16)
      expect "word census" ((← answer "word census" body root start rs) == concrete)
  for (label,extra,active) in [("unused","",false),("claim","claim" ++ eq ++ "[]",false),
      ("simplification","axiom" ++ eq ++ "[simplification{}()]",false),("forward",forward,false),
      ("unused argument","alias drop{}(SortS{}) : SortMInt{SortW{}} where drop{}(X:SortS{}) := lit{SortW{}}() []",false),
      ("axiom","axiom" ++ eq ++ "[]",true)] do
    let body ← extend text (lit ++ "\n  " ++ extra)
    let x ← elaborated body root start rs
    let width := if active then some 16 else none
    expect ("mintRoots census " ++ label) (Builtin.MInt.census x.signature t == width.toList &&
      Builtin.MInt.width? x.signature rs t == width)
    let expected := if active then concrete else .finals [rule.rhs]
    expect ("mintRoots " ++ label) ((← answer ("mintRoots " ++ label) body root start rs) == expected)

  let saved ← elaborated (← extend text (lit ++ "\n" ++ boot)) root "boot{}(Lblgo{}())" rs
  expect "mintRoots unused after elimination" (removed saved "boot" &&
    (Builtin.MInt.census saved.signature t).isEmpty && (Builtin.MInt.width? saved.signature rs t).isNone)
  let drop := r#"  alias drop{W}(SortS{}) : SortMInt{W} where drop{W}(@X:SortS{}) := \dv{SortMInt{W}}("0p16") []"#
  let use := eq.replace "lit{SortW{}}()" "drop{SortW{}}(Lblgo{}())"
  for (kind,marks) in [("claim",[]),("axiom",[16])] do
    let y ← elaborated (← extend text (drop ++ "\n  " ++ kind ++ use ++ "[]")) root start rs
    expect ("mintRoots macro " ++ kind) (removed y "drop" && Builtin.MInt.census y.signature t == marks)
  let source ← elaborated (← extend text lit) root "lit{SortW{}}()" rs
  expect "mintRoots start" (Builtin.MInt.census source.signature t == [16])
  let writtenLit := r#"  claim{} \equals{SortMInt{SortW{}},SortS{}}(lit{SortW{}}(), \dv{SortMInt{SortW{}}}("0p8")) []"#
  let claim ← elaborated (← extend text (lit ++ "\n" ++ writtenLit)) root start rs
  expect "mintRoots written claim" (Builtin.MInt.census claim.signature t == [8])

def diagonalAliases : IO Unit := do
  let (text,root,start) ← control "c91-alias-applied"
  let rs ← readings []
  let diag := r#"  alias diag{}(SortS{},SortS{}) : SortS{} where diag{}(X:SortS{},Y:SortS{}) :=
    \exists{SortS{}}(Z:SortS{},\and{SortS{}}(\in{SortS{},SortS{}}(X:SortS{},Z:SortS{}),
      \equals{SortS{},SortS{}}(Z:SortS{},Y:SortS{}))) []"#
  let cap := r#"  alias cap{}(SortS{}) : SortS{} where cap{}(@X:SortS{}) := diag{}(@X:SortS{},@X:SortS{}) []"#
  let wrapped := diag ++ "\n" ++ cap
  for (label,decl,call) in [("direct",diag,r#"diag{}(\top{SortS{}}(),\top{SortS{}}())"#),
      ("wrapped",wrapped,r#"cap{}(\top{SortS{}}())"#)] do
    let body ← extend text (decl ++ "\n  axiom{} \\not{SortS{}}(" ++ call ++ ") []")
    let y ← elaborated body root start rs
    let k := if label == "direct" then RuleAliasModel.Probe.direct else .wrapped
    expect (label ++ " model fixture") ((← written body root start rs) == RuleAliasModel.rawFor k &&
      y == RuleAliasModel.reqFor k)
    expect label (removed y "diag" && removed y "cap")
    expect label ((← answer ("diagonal aliases " ++ label) body root start rs) == .finals [b])
  for sentence in [r#"  axiom{} \equals{SortS{},SortS{}}(cap{}(Z:SortS{}),cap{}(Z:SortS{})) []"#,
      r#"  axiom{} \rewrites{SortS{}}(Lbla{}(),cap{}(Z:SortS{})) []"#] do
    let body ← extend text (wrapped ++ "\n" ++ sentence)
    let x ← written body root start rs
    let ss := x.signature.sentences
    expect "alias isolation macros" ((P1.refusal x).isNone &&
      Parser.RuleAliases.macros ss x (Parser.RuleAliases.hot ss) == ["diag","cap"])
    expect "alias isolation" ((← answer "alias isolation" body root start rs) == Parser.RuleAliases.ticket)
  let isolated ← extend text diag
  let attrs := r#"[note{}(diag{}(\top{SortS{}}(),\top{SortS{}}()))]"#
  for (label,body) in [
      ("definition",← mutate isolated "[]\nmodule" (attrs ++ "\nmodule")),
      ("module",← mutate isolated "endmodule []" ("endmodule " ++ attrs)),
      ("sentence",← mutate isolated "sort SortS{} []" ("sort SortS{} " ++ attrs)),
      ("other module",isolated ++ "\nmodule OTHER\nendmodule " ++ attrs)] do
    let x ← written body root start rs
    let ss := x.signature.sentences
    expect label (!Parser.RuleAliases.diagonalUses ss x "diag" &&
      Parser.RuleAliases.macros ss x (Parser.RuleAliases.hot ss) == ["diag"])
    expect label ((← answer ("diagonal metadata " ++ label) body root start rs) == Parser.RuleAliases.ticket)
  for value in ["\\top{SortS{}}()","\\bottom{SortS{}}()","Lbla{}()","@X:SortS{}",
      "\\not{SortS{}}(X:SortS{})"] do
    let call := "diag{}(X:SortS{}," ++ value ++ ")"
    let x ← written isolated root call rs
    let ss := x.signature.sentences
    let y ← elaborated isolated root call rs
    expect "non-element start" (Parser.RuleAliases.macros ss x (Parser.RuleAliases.hot ss) == ["diag"] &&
      removed y "diag")
  let wrap := r#"  alias wrap{}(SortS{}) : SortS{} where wrap{}(X:SortS{}) := diag{}(X:SortS{},X:SortS{}) []"#
  let y ← elaborated (← extend isolated wrap) root start rs
  expect "element wrapper" (removed y "diag" && removed y "wrap")
  let (source,m,input) ← control "c4022-smalli3-alias-binder-renamed"
  let y ← elaborated source m input rs
  expect "isolated diagonal" ((Parser.RuleAliases.aliases y.signature.sentences).contains "eqv")

end Elaboration
