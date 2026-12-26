import tools.CLIFixtures
import tools.Deployment
import tools.Explicit
import tools.Resources
import tools.Predicates
import tools.Exclusion

open KoreLean KoreLean.Rulings

def main : IO Unit := do
  CLIFixtures.run
  resourceChecks
  explicitChecks
  deploymentChecks
  exclusionChecks
  lookupChecks
  localCoverChecks
  vacantChecks
  cycleChecks
  constructorChecks
  familyChecks
  hookImageChecks
  ruleAliasChecks
  listFrameChecks
  descentChecks
  factorChecks
  aliasGuardChecks
  setCutChecks
  wordRuleChecks
  cutChecks
  heldImageChecks
  setImageChecks
  postChecks
  Elaboration.run
  Witnesses.run
  Algebra.run
  substChecks
  stuckChecks
  looseChecks
  arityChecks
  provenanceChecks
  injectionChecks
  coveredChecks
  attributeChecks
  convergenceChecks
  normalizationChecks
  evalModeChecks
  collectionIndexChecks
  floatBudgetChecks
  citations
  widths
  let declared := r#"  hooked-sort I{} [hook{}("INT.Int")]
  hooked-sort B{} [hook{}("BYTES.Bytes")]
  sort O{} []
  symbol ord{}() : O{} [function{}(), functional{}()]
  hooked-symbol put{}(I{},I{},O{}) : B{} [function{}(), hook{}("BYTES.int2bytes")]"# ++ "\n"
  let bytes := declared ++ r#"  axiom{R} \equals{O{},R}(ord{}(),\bottom{O{}}()) []"#
  let app := r#"put{}(\dv{I{}}("1"),\dv{I{}}("65"),ord{}())"#
  let empty := "\n  axiom{R} \\equals{B{},R}(" ++ app ++ ",\\bottom{B{}}()) []"
  let weak := ["functional-attribute-meaning=stated-laws-only"]
  probe "empty enum" bytes app weak fun e => e matches .finals []
  probe "empty application" (bytes ++ empty) app weak fun e => e matches .finals []
  let written := declared ++
    r#"  axiom{R} \exists{R}(X:O{},\equals{O{},R}(X:O{},ord{}())) [functional{}()]"#
  let stated := fun e => match e with
    | End.finals [.dv _ "A"] => true
    | _ => false
  probe "functional reading" declared app [] stated
  probe "written existence" written app weak stated
  probe "constructor without uniqueness"
    (declared.replace "function{}(), functional{}()" "constructor{}()") app
    ["constructor-term-value-count=at-least-one"] fun e => e matches .finals [.app ..]
  let floats := r#"  hooked-sort F{} [hook{}("FLOAT.Float")]
  hooked-sort S{} [hook{}("STRING.String")]
  hooked-symbol fmt{}(F{},S{}) : S{} [function{}(), hook{}("STRING.floatFormat")]
  hooked-symbol parse{}(S{}) : F{} [function{}(), hook{}("STRING.string2float")]"#
  let fmt := r#"fmt{}(\dv{F{}}("-0.0"),\dv{S{}}("%Re"))"#
  let same := "\n  axiom{R} \\equals{S{},R}(" ++ fmt ++ "," ++ fmt.replace "-" "" ++ ") []"
  let rest := ["float-zero-literal-sign=rest"]
  probe "zero format" (floats ++ same) fmt rest fun e => e matches .finals [.app ..]
  probe "written zero sign" (floats ++ same) fmt [] fun e => e matches .noModel _
  for key in ["STRING.floatFormat","STRING.string2float"] do
    unless Builtin.hookName? [CellCollection.hook "unknown",CellCollection.hook key] == some key do
      throw (IO.userError key)
  for t in ["-0.000","-1.0e-400","0.000"] do
    let call := "parse{}(\\dv{S{}}(" ++ Printer.quoted t ++ "))"
    let .ok initial := Parser.pattern call | throw (IO.userError call)
    probe t floats call rest fun e => e == .finals [initial]
  let one := r#"\dv{F{}}("1.0")"#
  let guarded := "\\and{F{}}(" ++ one ++ r#",\equals{F{},F{}}(\dv{F{}}("-0.0"),\dv{F{}}("-0.00")))"#
  compare floats guarded one rest false
  compare floats guarded one [] true
  compare floats ((guarded.replace "-0.00" "-1.00e-400").replace "-0.0" "-1.0e-400") one rest false
  let foreign := ["hook-at-declared-sort=rest"]
  let list := r#"  hooked-sort SortKItem{} [hook{}("INT.Int")]
  hooked-sort L{} [hook{}("LIST.List")]
  hooked-symbol el{}(SortKItem{}) : L{} [function{}(),hook{}("LIST.element")]
  hooked-symbol size{}(L{}) : SortKItem{} [function{}(),hook{}("LIST.size")]"#
  let el := r#"el{}(\dv{SortKItem{}}("1"))"#
  let assertion := fun p => "\n  axiom{R} \\equals{SortKItem{},R}(" ++ p ++ r#",\dv{SortKItem{}}("2")) []"#
  let len := "size{}(" ++ el ++ ")"
  probe "unmarked list" (list ++ assertion len) len foreign fun e => e matches .finals [.dv _ "2"]
  let marked := fun (s : String) => s.replace "L{} [hook" "L{} [element{}(el{}()),hook"
  probe "marked list" (marked list ++ assertion len) len foreign fun e => e matches .noModel _
  let set := ((list.replace "LIST" "SET").replace ".List" ".Set") ++
    "\n  hooked-symbol diff{}(L{},L{}) : L{} [function{}(),hook{}(\"SET.difference\")]"
  let diff := "size{}(diff{}(" ++ el ++ "," ++ el ++ "))"
  probe "unmarked set" (set ++ assertion diff) diff foreign fun e => e matches .finals [.dv _ "2"]
  probe "marked set" (marked set ++ assertion diff) diff foreign fun e => e matches .noModel _
  let wrong := (list.replace "[hook{}(\"LIST.List\")]" "[element{}(bad{}()),hook{}(\"LIST.List\")]") ++
    r#"
  sort T{} []
  hooked-symbol bad{}(T{}) : L{} [hook{}("LIST.element")]
  hooked-symbol unit{}() : L{} [hook{}("LIST.unit")]
  hooked-symbol cat{}(L{},L{}) : L{} [hook{}("LIST.concat")]"#
  compare wrong "cat{}(unit{}(),X:L{})" "X:L{}" foreign false
  compare (wrong.replace "element{}(bad" "element{}(el") "cat{}(unit{}(),X:L{})" "X:L{}" foreign true
  let (text,root,start) ← readControl "c1619-hookeqc-t34-list-unit-false-kept"
  check "c1619 marked" text root start foreign fun e => e matches .noModel _
  check "c1619" (text.replace "element{}(Lblelem{}()), " "") root start foreign fun e =>
    e matches .finals (_ :: _)
  let (text,root,start) ← readControl "c460-floatslice-suffix-no-x"
  for t in ["1.0e00000000","1.0e000000000"] do
    check t (text.replace "1.0p24" t) root start [] fun e => e matches .finals [.app _ [.dv _ "1.0p53x11"]]
  check "exponent bound" (text.replace "1.0p24" "1.0e100001") root start [] fun e =>
    e matches .unsupported _
  check "c460 not-valid" text root start ["dv-outside-domain=not-valid"] fun e =>
    e == .refused "kk:t815-dv-outside-domain"
  check "c460 default" text root start [] fun e => e matches .undetermined _
