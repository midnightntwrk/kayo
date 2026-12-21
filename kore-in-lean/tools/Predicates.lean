import tools.Macros

open KoreLean KoreLean.Rulings

namespace Elaboration

def mixedGuards : IO Unit := do
  let (text,root,start) ← control "c1721-kddefgaps-t307-top-at-bool"
  let text ← extend text r#"  hooked-sort SortD{} [hasDomainValues{}(),hook{}("STRING.String")]"#
  let rs ← readings []
  let unset := rs.filter fun (key,_) => key != Point.requires.key
  let weakRs ← readings weak
  let d := KSort.app "SortD" []
  let bool := KSort.app "SortB" []
  for (ty,nested) in [(d,true),(d,false),(bool,true)] do
    let label := "mixed guards " ++ (if ty == d then "String" else "Bool") ++ (if nested then " nested" else " top")
    let test := if ty == d then topEqTrueGuard.replace "SortB" "SortD" else topEqTrueGuard
    let other := if nested then "\\or{SortS{}}(" ++ test ++ ",\\equals{SortS{},SortS{}}(Lblb{}(),Lblc{}()))" else test
    let body ← mutate text topEqTrueGuard ("\\and{SortS{}}(" ++ topEqTrueGuard ++ "," ++ other ++ ")")
    for mode in [rs,weakRs] do
      let y ← elaborated body root start mode
      let r :: _ := y.signature.rules | fail label
      let eq := Pat.cmp .eq ty s (.top ty) (.dv ty "true")
      let mem := Pat.cmp .mem bool s (.top bool) (.dv bool "true")
      let rest := if nested then Pat.bin .disj s eq (.cmp .eq s s b (name "Lblc")) else eq
      let cs := conjuncts r.lhs
      expect label (Builtin.domainName? y.signature d == some "STRING.String" &&
        y.signature.guard r.writtenLeft == .conjunct && cs.contains mem &&
        cs.contains (y.signature.condition rest))
      let ctx := Exec.Context.make y (Backend.runtime.host y)
      for (v,w) in [("true","false"),("false","true")] do
        let neg := Pat.un .neg bool (.dv bool v)
        expect "Bool complement" (y.signature.condition neg == .dv bool w && ctx.normalize neg == .dv bool w)
      for (t,v) in [(d,"false"),(bool,"bad")] do
        let neg := Pat.un .neg t (.dv t v)
        expect "literal unchanged" (y.signature.condition neg == neg && ctx.normalize neg == neg)
      expect label ((← answer label body root start mode) == .finals [name "Lblc"])
    expect label ((← answer (label ++ " unset") body root start unset) == .openPoints ⟨Point.requires.entry,[]⟩)

def reassociatedGuards : IO Unit := do
  let (text,root,start) ← control "c1721-kddefgaps-t307-top-at-bool"
  let fixed ← readings []
  let unset := fixed.filter fun (key,_) => key != Point.requires.key
  let modes := [("fixed",fixed),("weak",← readings weak),("unset",unset)]
  let bool := KSort.app "SortB" []
  let go := Pat.app ⟨"Lblgo",[]⟩ [.var ⟨"X",.app "SortN" [],false⟩]
  let conj := Pat.bin .conj s
  let disj := Pat.bin .disj s
  let e := Pat.cmp .eq bool s (.top bool) (.dv bool "true")
  let mem := Pat.cmp .mem bool s (.top bool) (.dv bool "true")
  let p := Pat.cmp .eq s s b b
  let c := name "Lblc"
  let f := Pat.cmp .eq s s b c
  let q := disj (conj e p) f
  let grouped := fun test => conj go (conj q (conj test p))
  let nested := fun test => conj go (conj (disj (conj e f) e) test)
  for (label,probe,expected,final) in [
      ("left",conj (conj e p) q,grouped,c),
      ("right",conj e (conj p q),grouped,c),
      ("permuted",conj p (conj q e),grouped,c),
      ("disjunction",conj e (disj e (conj e f)),nested,c),
      ("idempotence",conj e (disj e e),conj go,b)] do
    let body ← mutate text topEqTrueGuard (Printer.pattern probe)
    for (mode,rs) in modes do
      let tag := "reassociation " ++ label ++ " " ++ mode
      let y ← elaborated body root start rs
      let r :: _ := y.signature.rules | fail tag
      let selected := mode != "unset"
      let req := if selected then some (expected mem) else none
      expect (tag ++ " AST") (r.writtenLeft == conj go probe &&
        y.signature.condition r.writtenLeft == expected e && y.signature.guard r.writtenLeft == .conjunct &&
        requirement y.signature r.writtenLeft == req && r.requiresLeft == req)
      let want := if selected then End.finals [final] else .openPoints ⟨Point.requires.entry,[]⟩
      let result ← answer tag body root start rs
      expect tag (result == want && Comparison.agrees y result want)

def boolOperands : IO Unit := do
  let rs ← readings []
  let unset := rs.filter fun (key,_) => key != Point.requires.key
  let weakRs ← readings weak
  let literal := r#"\dv{SortB{}}("true")"#
  let f := r#"\dv{SortB{}}("false")"#
  let bot := "\\bottom{SortB{}}()"
  let join := fun (op a b : String) => "\\" ++ op ++ "{SortB{}}(" ++ a ++ "," ++ b ++ ")"
  let complements := [join "iff" bot f,join "iff" f bot,"\\not{SortB{}}(" ++ f ++ ")",join "implies" f bot]
  let absorption := [("and","or"),("or","and")].flatMap fun (outer,inner) =>
    [join outer literal (join inner literal f),join outer (join inner literal f) literal,
      join outer literal (join inner f literal)]
  let bool := KSort.app "SortB" []
  let t := Pat.dv bool "true"
  let falseVal := Pat.dv bool "false"
  let top := Pat.top bool
  let eq := Pat.cmp .eq bool bool
  let conj := Pat.bin .conj bool
  let disj := Pat.bin .disj bool
  let p := eq t t
  let q := eq falseVal falseVal
  let e := eq top t
  let condition := plainWith (fun _ => false) (fun _ => false)
  let r := eq top top
  let h := eq t falseVal
  let a := disj p (conj q r)
  let full := conj a (disj a h)
  let dual := conj p (disj q r)
  let mut probes := [("complements",literal,complements),("absorption",literal,absorption)]
  for (gate,cases) in [
      ("distributivity",[(conj,disj,disj p q,t),(disj,conj,conj p q,t),(conj,disj,disj p e,t)]),
      ("subsumption",[(conj,disj,full,disj q t),(conj,disj,a,disj q t),(disj,conj,dual,conj q t)])] do
    let mut predicates := []
    let mut values := []
    for (outer,inner,x,z) in cases do
      let y := outer x (inner x z)
      let v := conj t (.bin .iff bool y x)
      expect (gate ++ " modes " ++ Printer.pattern y)
        (KoreLean.plain y == KoreLean.plain x && KoreLean.plain v == t &&
          condition y != condition x && condition (eq y t) == condition (eq x t))
      predicates := Printer.pattern x :: Printer.pattern y :: predicates
      values := Printer.pattern v :: values
    probes := probes ++ [(gate,literal,values),(gate,Printer.pattern top,predicates)]
  let negated := fun (v : Var) => Pat.un .neg bool (.bind .ex bool v (eq (.var v) top))
  let x := negated ⟨"A",bool,false⟩
  let z := negated ⟨"B",bool,false⟩
  let mut values := []
  for (outer,inner) in [(conj,disj),(disj,conj)] do
    for (lhs,rhs) in [(x,z),(z,x)] do
      let y := outer lhs (inner lhs rhs)
      expect "representatives representative" (KoreLean.plain y == x &&
        Plain.alpha (· == ·) (KoreLean.plain lhs) (KoreLean.plain y))
      for op in [Binary.iff,.imp] do
        let test := Pat.bin op bool y lhs
        let v := conj t test
        expect ("representatives " ++ Printer.pattern test)
          (KoreLean.plain test == top && KoreLean.plain v == t && condition (eq top v) == eq top t)
        values := Printer.pattern v :: values
  probes := probes ++ [("representatives",literal,values)]
  let va : Var := ⟨"A",bool,false⟩
  let vm : Var := ⟨"M",bool,false⟩
  let vz : Var := ⟨"Z",bool,false⟩
  let bind := Pat.bind .ex bool
  let shadow := bind vz (bind vz (.var vz))
  let outerRef := bind vz (bind vm (.var vz))
  let primary := PatternOrder.alphaKey []
  expect "shadowing shadowing" (primary shadow == primary (bind vz (bind vm (.var vm))) &&
    primary shadow != primary outerRef && PatternOrder.orderKey shadow != PatternOrder.orderKey outerRef &&
    !Plain.alpha (· == ·) shadow outerRef)
  for w in [vm,{vz with isSet := true},{vz with ty := .app "SortN" []}] do
    let free := bind vz (.var w)
    expect "shadowing free identity" (primary free != primary (bind vz (.var vz)) &&
      primary free == primary (bind va (.var w)) &&
      PatternOrder.orderKey (.var w) != PatternOrder.orderKey (.var vz))
  let under := fun v => bind v (conj (.var v) (.var vm))
  expect "shadowing enclosing binder" (Plain.alpha (· == ·) (under vz) (under va) &&
    Plain.alpha (· == ·) (KoreLean.plain (under vz)) (KoreLean.plain (under va)))
  let g := Pat.un .neg bool (bind vm (eq (.var vm) (.bot bool)))
  let fa := negated va
  let fz := negated vz
  expect "shadowing sorted representatives" (primary fa == primary fz &&
    PatternOrder.orderKey fa != PatternOrder.orderKey fz &&
    PatternOrder.le fa g == PatternOrder.le fz g &&
    Plain.unique ([fz,g,fa,fz].mergeSort PatternOrder.le) == [fa,g].mergeSort PatternOrder.le)
  let mut compound := []
  for (outer,inner) in [(conj,disj),(disj,conj)] do
    let x := outer fz g
    for v in [vz,va] do
      let fv := negated v
      let y := outer x (inner x fv)
      expect "shadowing deferred absorption" (condition y != condition x &&
        Plain.alpha (· == ·) (KoreLean.plain y) (KoreLean.plain x))
      for lhs in [y,outer fv g] do
        for op in [Binary.iff,.imp] do
          let test := Pat.bin op bool lhs x
          let value := conj t test
          expect ("shadowing " ++ Printer.pattern test)
            (KoreLean.plain test == top && KoreLean.plain value == t && condition (eq top value) == eq top t)
          compound := Printer.pattern value :: compound
  probes := probes ++ [("shadowing",literal,compound)]
  for (id,requires) in [("c1721-kddefgaps-t307-top-at-bool",true),
      ("c12721-ensures-conjunct-written-twice",false)] do
    let (text,root,start) ← control id
    for (mode,flags) in [("fixed",rs),("weak",weakRs),("unset",unset)] do
      let original ← answer id text root start flags
      let want := if !requires then End.finals [image "Lblb" "1"]
        else if mode == "unset" then .openPoints ⟨Point.requires.entry,[]⟩ else .finals [b]
      expect (id ++ " " ++ mode) (original == want)
      for (gate,target,operands) in probes do
        if !requires && target != literal then continue
        for operand in operands do
          let label := s!"{gate} {id} {mode} {operand}"
          let body := text.replace target operand
          let y ← elaborated body root start flags
          if requires then
            let r :: _ := y.signature.rules | fail label
            expect label (y.signature.guard r.writtenLeft == .conjunct && r.existentialTest == (mode != "unset"))
          else
            expect label ((y.signature.rules.map (·.post)).getLast? == some (some true))
          let e ← answer label body root start flags
          expect label (body != text && e == want && Comparison.agrees y e original)

def wideSubsumption : IO Unit := do
  let (text,root,start) ← control "c1721-kddefgaps-t307-top-at-bool"
  let rs ← readings []
  let bool := KSort.app "SortB" []
  let int := KSort.app "SortN" []
  let atom := fun (i : Nat) =>
    let d := Pat.dv int (toString i)
    Pat.cmp .eq int bool d d
  for width in [13,16] do
    let ps := (List.range width).map atom
    let qs := (List.range width).map (fun i => atom (width + i))
    let p := Plain.nest .conj bool ps
    let q := Plain.nest .disj bool qs
    let label := s!"subsumption width {width}"
    expect label (!Plain.subsumes bool 256 p q &&
      Plain.subsumes bool 3 p (Plain.nest .disj bool (qs ++ [atom (width - 1)])))
    let body ← mutate text "\\top{SortB{}}()" (Printer.pattern (.bin .conj bool p q))
    let y ← elaborated body root start rs
    let e ← answer label body root start rs
    expect label (Comparison.agrees y e (.finals [b]))

def conditionOperands : IO Unit := do
  let (req,root,start) ← control "c1721-kddefgaps-t307-top-at-bool"
  let (post,postRoot,postStart) ← control "c12721-ensures-conjunct-written-twice"
  let rs ← readings []
  let unset := rs.filter fun (key,_) => key != Point.requires.key
  let weakRs ← readings weak
  let literal := r#"\dv{SortB{}}("true")"#
  let top := "\\top{SortB{}}()"
  let bot := "\\bottom{SortB{}}()"
  let join := fun (op a b : String) => "\\" ++ op ++ "{SortB{}}(" ++ a ++ ", " ++ b ++ ")"
  let neg := fun (p : String) => "\\not{SortB{}}(" ++ p ++ ")"
  let decl := "  alias unitB{}() : SortB{} where unitB{}() := " ++ top ++ " []"
  let original ← answer "original requires" req root start rs
  let originalWeak ← answer "original weak requires" req root start weakRs
  let originalPost ← answer "original ensures" post postRoot postStart weakRs
  for (label,body) in [
      ("guard implication implies",← mutate req topEqTrueGuard ("\\implies{SortS{}}(\\top{SortS{}}()," ++ topEqTrueGuard ++ ")")),
      ("guard implication double negation",← mutate req topEqTrueGuard ("\\not{SortS{}}(\\not{SortS{}}(" ++ topEqTrueGuard ++ "))")),
      ("guard equivalence left",← mutate req literal (join "iff" top literal)),
      ("guard equivalence right",← mutate req literal (join "iff" literal top))] do
    for (mode,expected) in [(rs,original),(weakRs,originalWeak)] do
      let y ← elaborated body root start mode
      let first :: _ := y.signature.rules | fail label
      let e ← answer label body root start mode
      expect label (first.requiresLeft == some first.lhs &&
        first.lhs == meetTrue y.signature (y.signature.condition first.writtenLeft) &&
        e == .finals [b] && Comparison.agrees y e expected)
    expect label ((← answer (label ++ " unselected") body root start unset) ==
      .openPoints ⟨Point.requires.entry,[]⟩)
  for operand in [join "iff" top literal,join "iff" literal top] do
    let body := post.replace literal operand
    let y ← elaborated body postRoot postStart weakRs
    let e ← answer "guard equivalence ensures" body postRoot postStart weakRs
    expect "guard equivalence ensures" (body != post && e == .finals [image "Lblb" "1"] &&
      Comparison.agrees y e originalPost)
  let requiresCheck := fun (label body : String) => do
    let x ← elaborated body root start rs
    let boolSort := KSort.app "SortB" []
    expect (label ++ " recognition") (x.signature.boolSort boolSort &&
      Builtin.domainName? x.signature boolSort == some "BOOL.Bool" &&
      x.signature.rules.map (·.existentialTest) == [true,false])
    expect label ((← answer ("requires " ++ label) body root start rs) == .finals [b])
    expect label ((← answer ("unselected " ++ label) body root start unset) ==
      .openPoints ⟨Point.requires.entry,[]⟩)
  for (label,operand) in [("or",join "or" literal literal),("and",join "and" literal literal),
      ("right unit",join "and" literal top),("left unit",join "and" top literal),
      ("right bottom",join "or" literal bot),("left bottom",join "or" bot literal),
      ("nested",join "or" bot (join "and" top (join "or" literal literal))),
      ("absorbing top",join "and" literal (join "or" literal top)),
      ("absorbing bottom",join "or" literal (join "and" literal bot)),
      ("complement",join "and" literal (neg bot)),
      ("implication",join "implies" top literal),
      ("alias",join "and" literal "unitB{}()")] do
    let requiresBody := req.replace literal operand
    let ensuresBody := post.replace literal operand
    requiresCheck label (← if label == "alias" then extend requiresBody decl else pure requiresBody)
    let body ← if label == "alias" then extend ensuresBody decl else pure ensuresBody
    let x ← elaborated body postRoot postStart weakRs
    expect (label ++ " post") ((x.signature.rules.map (·.post)).getLast? == some (some true))
    expect label ((← answer ("ensures " ++ label) body postRoot postStart weakRs) ==
      .finals [image "Lblb" "1"])
  requiresCheck "predicate alias" (← extend (← mutate req top "unitB{}()") decl)
  requiresCheck "foreign hook" (← mutate req r#"hook{}("BOOL.Bool")"# r#"hook{}("FOREIGN.X"),hook{}("BOOL.Bool")"#)
  let unsupported ← extend (← mutate req top ("wrap{}(" ++ top ++ ")"))
    "  alias wrap{}(SortB{}) : SortB{} where wrap{}(X:SortB{}) := X:SortB{} []"
  expect "condition alias ticket" ((← answer "condition alias ticket" unsupported root start rs) ==
    Parser.RuleAliases.ticket)

  let hidden ← extend (← mutate unsupported ("wrap{}(" ++ top ++ ")")
    ("drop{}(wrap{}(" ++ top ++ "))"))
    ("  alias drop{}(SortB{}) : SortB{} where drop{}(X:SortB{}) := " ++ top ++ " []")
  expect "unresolved inner alias" ((← answer "inner alias" hidden root start rs) ==
    Parser.RuleAliases.ticket)
  let wrap := fun (text side aliasName : String) => do
    let call := aliasName ++ "{}(X:SortN{})"
    extend (← mutate text side call) ("  alias " ++ aliasName ++
      "{}(SortN{}) : SortS{} where " ++ call ++ " := " ++ side ++ " []")
  let lhs ← wrap req guardedGoLhs "lhs"
  requiresCheck "unary lhs" lhs
  let rhs ← wrap post ("\\and{SortS{}} (" ++ twice ++ ", Lblb{}(X:SortN{}))") "rhs"
  expect "unary rhs" ((← answer "unary rhs" rhs postRoot postStart weakRs) ==
    .finals [image "Lblb" "1"])

def malformedDomain : IO Unit := do
  let (text,root,start) ← control "c9200-r13sound-set-image"
  for attr in [r#"hasDomainValues{}("x")"#,"hasDomainValues{SortN{}}()"] do
    let decl := "sort SortN{} [" ++ attr ++ "]"
    let body ← mutate text r#"hooked-sort SortN{} [hook{}("INT.Int")]"# decl
    heldRefused attr body root start
    let stationary := "[]\nmodule MAIN\n  " ++ decl ++ "\nendmodule []"
    expect attr ((← answer ("stationary " ++ attr) stationary "MAIN" r#"\dv{SortN{}}("7.0")"#
      (← readings held)) == refusal815)

  let (text,root,start) ← control "c2198-finfollow-no-base-plain-sort"
  for sort in ["SortT","SortP"] do
    for attr in [r#"hasDomainValues{}("x")"#,"hasDomainValues{SortT{}}()"] do
      let decl := "sort " ++ sort ++ "{} "
      let body ← mutate text (decl ++ "[]") (decl ++ "[" ++ attr ++ "]")
      for flags in [[],held] do
        let rs ← readings flags
        let label := s!"{sort} {attr} {flags}"
        let x ← elaborated body root start rs
        expect label (Generation.plain x.signature &&
          (Structural.detect (Backend.runtime.host x) x matches some (.noModel _)))
        expect label ((← answer label body root start rs) matches .noModel _)

def invalidPriorClash : IO Unit := do
  let (text,root,start) ← control "c10450-held-dv-sibling-after-step"
  let total ← mutate text r#"hook{}("LIST.make")"# r#"total{}(),hook{}("LIST.make")"#
  let body ← extend total r#"  claim{} \equals{SortS{},SortS{}}(\dv{SortS{}}("x"),\dv{SortS{}}("x")) []"#
  let rs ← readings held
  let x ← written body root start rs
  let host := Backend.runtime.host x
  expect "invalidPriorClash" (P1.refusal x == some Point.outside.entry &&
    (Structural.priorClash host x).isSome && (Structural.beforeSearch Backend.runtimeCompiler x).isNone)
  expect "invalidPriorClash CLI" ((← answer "invalidPriorClash" body root start rs) == refusal815)

example := @DisputedWords.expansion_root_iff
example := @Builtin.MInt.reached_irrelevant
example := @Parser.RuleAliases.cycle_rejected
example := @Parser.RuleAliases.Elaborates.acyclic_written
example := @Parser.RuleAliases.Elaborates.acyclic_surviving
example := @Model.Sorted.condition_eq
example := @Rule.lhs_of_guard
example := @Rule.lhs_typed
example := @Parser.RuleAliases.Elaborates.written_containment
example := @Parser.RuleAliases.Elaborates.containment
example := @Parser.RuleAliases.set_formal_rejected
example := @Parser.RuleAliases.Elaborates.discarded_absent
example := @Parser.RuleAliases.Elaborates.surviving_additive
example := @Parser.RuleAliases.accepted
example := @RuleAliasModel.diagonal_hasModel
example := @Parser.RuleAliases.Elaborates.surviving_diagonal_elemVars
example := @Parser.RuleAliases.elementUse_args
example := @Parser.RuleAliases.diagonal_defines
example := @meetTrue_denote
example := @Parser.RuleAliases.diagonal_elemVars
example := @meetTrue_conjuncts
example := @PatternOrder.orderKey_injective
example := @Plain.alphaKey_eq_iff_alpha
example := @Plain.normalize_alpha_compat
example := @plainWith_alpha_compat
example := @plain_alpha_compat
example := @Signature.condition_alpha_compat
example := @Plain.unique_sorted_alpha_distinct
example := @Signature.guard_alpha_compat
example := @ensuresForm_alpha_compat
example := @isEnsures_alpha_compat
example := @Signature.condition_conj_assoc
example := @Signature.condition_conj_comm
example := @Signature.guard_conj_assoc
example := @Signature.guard_conj_comm
example := @requirement_conj_assoc
example := @requirement_conj_comm
example := @Plain.bool_complement
example := @RuleAliasModel.discarded_hasModel
example := @Parser.RuleAliases.Elaborates.strict
example := @Model.Sorted.plain_eq
example := @P1.Spec.unhooked_domain_iff
example := @Structural.beforeSearch_invalid

/-- The theorems behind the assertions above. -/
example := @Parser.RuleAliases.Elaborates.complete
example := @Parser.RuleAliases.element_formals_denote
example := @Parser.RuleAliases.reversed_formals_denote
example := @Parser.RuleAliases.set_formal_no_model
example := @Parser.RuleAliases.graph
example := @Parser.RuleAliases.structural
example := @Parser.RuleAliases.settled
example := @RuleAliasModel.realizes
example := @Rulings.Structural.replay_sound
example := @Rulings.WordRule.frames_of_checks
example := @Builtin.BinaryFloat.literal_eq
example := @Builtin.BinaryFloat.readable
example := @Exec.Diagnostic.gate_error
example := @P1.Spec.refusal_some_iff

def run : IO Unit := do
  aliasNestedCycle
  aliasLabel
  aliasUnusedSortParameter
  aliasPriorityRefusal
  aliasSetFormal
  aliasMixedExpansion
  strictFormals
  propositional
  aliasContainment
  aliasCycles
  aliasChains
  mintMacros
  mintRoots
  conditionOperands
  diagonalAliases
  mixedGuards
  reassociatedGuards
  boolOperands
  wideSubsumption
  malformedDomain
  invalidPriorClash
  mintInstantiatedAlias
  mintNumericCompound
  mintSharedParameter
  mintCompoundIsolation
  requiresCommuted
  requiresUnselected
  ensuresIdempotentOr
  ensuresDistinctPredicates
  heldInvalidFloat
  heldInvalidPlain
  wordRuleBothFrames
  structuralVersusGraphReplay

end Elaboration
