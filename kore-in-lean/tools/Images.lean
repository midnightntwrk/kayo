import tools.Witnesses

open KoreLean KoreLean.Rulings

def postChecks : IO Unit := do
  let (text,root,start) ← readControl "c1721-kddefgaps-t307-top-at-bool"
  check "predicate requirement" text root start [] fun e => e == .finals [.app ⟨"Lblb",[]⟩ []]
  let .ok literal := Parser.request text root start
      (← readings ["requires-predicate-at-bool=evaluates-to-true"])
    | throw (IO.userError "predicate source")
  unless literal.signature.rules.all (fun r => r.lhs == r.writtenLeft) do
    throw (IO.userError "literal equality reading changed")
  let b := KSort.app "SortBool" []
  let d : SortDecl := ⟨"SortBool",[],false,[]⟩
  let test := Pat.cmp .eq b b (.dv b "true") (.app ⟨"f",[]⟩ [])
  let rhs := Pat.bin .conj b test (.app ⟨"c",[]⟩ [])
  let hooked := {d with attrs := [.app ⟨"hook",[]⟩ [.lit "BOOL.Bool"]]}
  unless (postSide (.ofSentences [.sortDecl d]) rhs).isNone &&
      postSide (.ofSentences [.sortDecl hooked]) rhs == some true do
    throw (IO.userError "ensures must follow the hook")
  let predicates := Pat.bin .conj b (.cmp .eq b b (.dv b "true") (.top b)) (.bot b)
  unless (postSide (.ofSentences [.sortDecl hooked]) predicates).isNone do
    throw (IO.userError "two predicates have no ensures")

def setImageChecks : IO Unit := do
  let (text,root,start) ← readControl "c7600-endkind-und-setvar-hooked-sort"
  check "Bool image" text root start [] fun e => e matches .finals [.bind .ex ..]
  let rejected := fun body flags => do
    let .ok x := Parser.request body root start (← readings flags)
      | throw (IO.userError "set image probe")
    unless (SetImage.detect (Backend.runtime.host x) x).isNone do
      throw (IO.userError "unsupported image certificate")
  rejected text ["rewrite-free-set-variable=outside-step"]
  rejected text ["rule-blocks-with-undefined-result=undefined-rhs-does-not-block"]
  rejected (text.replace "hook{}(\"BOOL.Bool\")" "") []
  let (text,root,start) ← readControl "c9200-r13sound-set-image"
  let .ok x := Parser.request (text.replace "@X:SortS{}" "\\top{SortS{}}()") root start (← readings [])
    | throw (IO.userError "set slice probe")
  unless (SetImage.sliced (Backend.runtime.host x) x).isNone do
    throw (IO.userError "unrestricted RHS treated as a singleton slice")

def heldImageChecks : IO Unit := do
  let (text,root,start) ← readControl "c10807-held-dv-sibling-constant-argument"
  check "remainder image" text root start [] fun e => e matches .finals [.bin .conj ..]
  for body in [text.replace "INT.emod" "INT.ediv",text.replace "\"1\"" "\"2\""] do
    let .ok x := Parser.request body root start (← readings [])
      | throw (IO.userError "held argument probe")
    unless (HeldImage.detect (Backend.runtime.host x) x).isNone do
      throw (IO.userError "nonconstant operation treated as constant")
  let (text,root,start) ← readControl "c10806-held-dv-sibling-rule-at-head"
  let .ok x := Parser.request text root start (← readings ["rule-blocks-with-undefined-result=undefined-rhs-does-not-block"])
    | throw (IO.userError "held path probe")
  unless (HeldImage.detect (Backend.runtime.host x) x).isNone do
    throw (IO.userError "empty held image incorrectly blocks the source")

  let (text,root,start) ← readControl "c10800-unwritable-range-held-element-after-step"
  let drop := fun body => do
    let .ok x := Parser.request body root start (← readings []) | throw (IO.userError "range probe")
    return (HeldImage.dropped (Backend.runtime.host x) x).isSome
  unless (← drop text) && !(← drop (text.replace "LIST.range" "OTHER.range")) &&
    !(← drop (text.replace "\"1\"" "\"0\"")) do
    throw (IO.userError "range cardinality requires a graph dropping the entire element")

def lookupChecks : IO Unit := do
  let (text,root,start) ← readControl "c6298-k224f-hooked-lookup-oneway-collapse-over-make"
  let hasBound := fun body => do
    let .ok x := Parser.request body root start (← readings [])
      | throw (IO.userError "lookup graph probe")
    return x.signature.declarations.any
      (Collapse.lookupBound (Exec.Context.make x (Backend.runtime.host x)))
  unless (← hasBound text) && !(← hasBound (text.replace "MAP.lookup" "OTHER.lookup")) &&
      !(← hasBound (text.replace "MAP.element" "OTHER.element")) do
    throw (IO.userError "lookup collapse requires both graph roles")

def ruleAliasChecks : IO Unit := do
  let reached := match Parser.RuleAliases.elaborate RuleAliasModel.raw with
    | .ok y => y == RuleAliasModel.req
    | .error _ => false
  unless (P1.refusal RuleAliasModel.raw).isNone && reached do
    throw (IO.userError "alias model must be reached from its checked source")
  let (text,root,start) ← readControl "c91-alias-applied"
  let a := End.finals [.app ⟨"Lbla",[]⟩ []]
  let b := End.finals [.app ⟨"Lblb",[]⟩ []]
  check "instantiated alias" text root start [] (· == b)
  let forward := text.replace "fwd{B}(Y:B, X:B)" "fwd{B}(X:B, Y:B)"
  check "argument order" forward root start [] (· == a)
  check "alias in reverse" forward root (start.replace "Lbla" "Lblb") [] (· == a)
  let inactive := text.replace "Lblb{}(), Lbla{}()) []" "Lblb{}(), Lbla{}()) [simplification{}()]"
  check "simplification stays inactive" inactive root start [] (· == a)
  check "check arity before expanding" text root "id{SortS{}}(Lbla{}(),Lblb{}())" []
    (fun e => e matches .refused _)

def listFrameChecks : IO Unit := do
  let (text,_,start) ← readControl "c6600-survctl-kdinjstep-empty-frame-conditioned"
  let root := "N1C-KDINJSTEP-EMPTY-FRAME-CONDITIONED"
  let pair : End → Bool := fun
    | .finals [.app d [], .bin .conj _ (.app e [.app u []]) (.test .ceil _ _ _)] =>
      d.name == "Lbld" && e.name == "Lble" && u.name == "Lblunit"
    | _ => false
  check "conditioned list frame" text root start [] pair
  let proj := "axiom{} \\implies{SortS{}} (\\and{SortS{}} (Lble"
  let weak := (text.replace "Lble{}(SortT{}) : SortS{} [constructor{}(), functional{}(), injective{}()]"
    "Lble{}(SortT{}) : SortS{} [functional{}()]").replace proj (proj.replace "axiom" "claim")
  check "noninjective wrapper" weak root start [] (fun e => !pair e)
  check "missing unit graph" (text.replace "LIST.unit" "OTHER.unit") root start [] (fun e => !pair e)

def descentChecks : IO Unit := do
  let (text,root,start) ← readControl "c5970-latent5b-nojunk-joint-cut-decides"
  let found := End.finals [.app ⟨"Lblu",[]⟩ []]
  check "joint descent" text root start [] (· == found)
  for name in ["SortA","SortB"] do
    let cover := "axiom{} \\or{" ++ name
    let cut := text.replace cover ("claim{} \\or{" ++ name)
    if cut == text then throw (IO.userError "missing descent cover")
    check "one cover" cut root start [] (· != found)
  check "no decrease" (text.replace "\"1\"" "\"0\"") root start [] (· != found)

def hookImageChecks : IO Unit := do
  let (text,root,start) ← readControl "c2105-kdt741print-dropped"
  let final := End.finals [.app ⟨"Lbld",[]⟩ []]
  check "print image" text root start [] (· == final)
  check "unspecified print" text root start ["unparsekore-results=rest"] (· != final)
  check "unrelated hook" (text.replace "KREFLECTION.printKORE" "KREFLECTION.other")
    root start [] (· != final)
  let (text,_,start) ← readControl "c9204-r13sound-foreign-unit"
  check "foreign unit" text "MAIN" start [] (· == .finals [])
  check "foreign rest" text "MAIN" start ["hook-at-declared-sort=rest"] (· != .finals [])
  check "foreign unit under negation" text "MAIN" "\\not{B{}}(bad{}())" [] (· != .finals [])

def familyChecks : IO Unit := do
  for id in ["c446-inj-ctor-overload","c7146-keeps4-t407-complete-nojunk-narrows-nongenerator",
      "c5000-krustport-clean-family-uncovered-start"] do
    let (text,root,start) ← readControl id
    let .ok x := Parser.request text root start (← readings []) | throw (IO.userError "family probe")
    let final := End.finals [x.start]
    check "uncovered" text root start [] (· == final)
    check "covered only" text root start ["overload-uncovered-arguments=overload-equal-covered-only"]
      (· != final)
  let (text,root,start) ← readControl "c5000-krustport-clean-family-uncovered-start"
  let .ok x := Parser.request text root start (← readings []) | throw (IO.userError "overload probe")
  check "function member" (text.replace "anywhere{}(), functional{}()" "anywhere{}(), function{}(), functional{}()")
    root start [] (· != .finals [x.start])
  let covered := start.replace "SortKey{}, SortExp{}}(key{}()" "SortInt{}, SortExp{}}(one{}()"
  let .ok y := Parser.request text root covered (← readings []) | throw (IO.userError "covered probe")
  if x.start == y.start then throw (IO.userError "covered probe did not change argument")
  check "covered injection" text root covered [] (· != .finals [y.start])

def constructorChecks : IO Unit := do
  let (text,root,start) ← readControl "c5492-kdcycmem-function-member-ctor-cycle-conditioned"
  let winner := End.finals [.app ⟨"Lblother",[]⟩ []]
  check "function family height" text root start [] (· == winner)
  check "one layer" text root start ["constructor-terms-finite=one-step"] (· != winner)
  check "generating family" (text.replace "function{}(), " "") root start [] (· != winner)
  let (text,_,start) ← readControl "c8003-ctlland-t100-unit-shape-no-form-law-cell"
  let probeUnit := fun body => do
    let .ok x := Parser.request body "T100-UNIT-SHAPE-NO-FORM-LAW-CELL" start (← readings [])
      | throw (IO.userError "unit shape probe")
    return (Exec.Context.make x (Backend.runtime.host x)).injectiveEvidence ⟨"Lblc",[]⟩
  unless (← probeUnit text) && !(← probeUnit (text.replace "unit{}(Lble" "unit{}(Lblk")) &&
      !(← probeUnit (text.replace "unit{}(Lble" "comm{}(), unit{}(Lble")) do
    throw (IO.userError "only a unit with no eligible operand is inert")

def cycleChecks : IO Unit := do
  let (text,_,start) ← readControl "c8113-naming4-overload-cycle"
  check "mutual subsorts" text "M" start [] fun e => e == .finals []
  let cut := fun body => do
    let .ok x := Parser.request body "M" start (← readings [])
      | throw (IO.userError "mutual subsort probe")
    let s := KSort.app "E" []
    let t := KSort.app "P" [s]
    let v := Var.mk "X" t false
    let img := Pat.bind .ex s v (.app (injection t s).head [.var v])
    return CyclicCast.erase (Exec.Context.make x (Backend.runtime.host x))
      [.bin .conj s x.start (.un .neg s img)]
  unless (← cut text) && !(← cut (text.replace "subsort{E{}, P{X}}()" "")) &&
      !(← cut (text.replace "axiom{X,R}" "claim{X,R}")) &&
      !(← cut (text.replace "sortInjection{}()" "")) do
    throw (IO.userError "round trip requires both written directions and a unique injection")

def factorChecks : IO Unit := do
  let (text,root,start) ← readControl "c1940-kdv2-t332-odd-terms-only"
  let picked := fun e => e == End.finals [.app ⟨"Lbldone",[]⟩ [.dv (.app "SortInt" []) "1"]]
  check "odd generated" text root start [] picked
  check "odd rest" text root start ["overloading-constructor-in-left-side=rest"]
    fun e => e matches .finals [_,_]
  check "odd one layer" text root start ["constructor-terms-finite=one-step"]
    fun e => e matches .finals [_,_]
  let rejects := fun body => do
    let .ok x := Parser.request body root start (← readings []) | throw (IO.userError "factor probe")
    let ctx := Exec.Context.make x (Backend.runtime.host x)
    let .app _ [p] := x.start | throw (IO.userError "factor start")
    return !(Factor.misses ctx (.app "SortExp" []) ⟨"LbldblExp",[]⟩ p)
  unless (← rejects (text.replace "endmodule" "  symbol extra{}() : SortExp{} [constructor{}()]\nendmodule")) &&
      (← rejects (text.replace "INT.mul" "INT.add")) &&
      (← rejects (text.replace "sortInjection{}()" "sortInjection{}(), constructor{}()")) &&
      (← rejects (text.replace "symbol-overload" "other")) &&
      (← rejects (text.replace "\"2\"" "\"3\"")) do
    throw (IO.userError "unlicensed inverse factor")
  let (identity,_,a) ← readControl "c8991-r11fix-anywhere-left"
  check "missing identity" (identity.replace "Lblid{}(Z:SortS{}), Z:SortS{}" "Lblid{}(Z:SortS{}), Lblu{}()")
    "LOOP" a [] fun e => e matches .finals (_::_)

def aliasGuardChecks : IO Unit := do
  let (text,root,start) ← readControl "c4022-smalli3-alias-binder-renamed"
  let fires := fun body input => do
    let .ok x := Parser.request body root input (← readings [])
      | throw (IO.userError "alias guard probe")
    return (AliasGuard.reduce (Exec.Context.make x (Backend.runtime.host x)) x.start).isSome
  unless (← fires text start) && !(← fires text (start.replace "Lblb" "Lbla")) &&
      !(← fires (text.replace "Y:SortS{}, W2:SortS{}" "Y:SortS{}, W1:SortS{}") start) do
    throw (IO.userError "alias guard must distinguish the two arguments and its bound variable")

def setCutChecks : IO Unit := do
  for id in ["c10510-listhole-nojunk-set-constants-decide","c10511-listhole-nojunk-set-inj-decides"] do
    let (text,root,start) ← readControl id
    let cut := fun body => do
      let .ok x := Parser.request body root start (← readings [])
        | throw (IO.userError "set cover probe")
      let ctx := Exec.Context.make x (Backend.runtime.host x)
      let a := x.start
      let r :: rest := x.signature.rules | throw (IO.userError "set cover rules")
      let s := r.ty
      let fs := match rest with
        | [] => [.bin .conj s a (.un .neg s r.lhs), .bin .conj s r.rhs (Cut.overlap s a r.lhs)]
        | q::_ => Cut.partition s a r.lhs q.lhs r.rhs
      return (SetCut.reduce ctx fs).isSome
    let omitLine := fun key => String.intercalate "\n" ((text.splitOn "\n").filter fun l =>
      !l.contains (key : String))
    let premise := if id.startsWith "c10510" then "Lbls2{}(), Lblunit" else "Lblg{}(inj"
    unless (← cut text) && !(← cut (omitLine "\\or{SortKItem")) && !(← cut (omitLine premise)) &&
        !(← cut (text.replace "SET.element" "OTHER.element")) do
      throw (IO.userError "set cover lost a premise")

def wordRuleChecks : IO Unit := do
  let (text,_,start) ← readControl "c9432-mint-literal-sort-variable-rule"
  check "sort variable under marks-width" text "MAIN" start [] fun e => e == .undetermined splitId
  let split := fun body flags => do
    let .ok x := Parser.request body "MAIN" start (← readings flags)
      | throw (IO.userError "parametric word probe")
    return (WordRule.find? x).isSome
  unless !(← split (text.replace "4p8" "4p16") []) &&
      !(← split (text.replace "4p8" "003P8") []) &&
      !(← split text ["mint-literal-suffix-against-marks=literal-width"]) do
    throw (IO.userError "parametric independence lost a premise")

def vacantChecks : IO Unit := do
  let (text,root,start) ← readControl "c6943-mintcensus-t423-held-start-subsort-attribute"
  let empty := fun body => do
    let .ok x := Parser.request body root start (← readings []) | throw (IO.userError "triangle probe")
    return (VacantCast.detect (Backend.runtime.host x) x).isSome
  unless (← empty text) && !(← empty (text.replace "subsort{B{}, C{}}()" "")) &&
      !(← empty (text.replace "idem{}()" "comm{}()")) &&
      !(← empty (text.replace "total{}(), " "")) do
    throw (IO.userError "vacant triangle lost a premise")

def localCoverChecks : IO Unit := do
  let (text,root,start) ← readControl "c11467-attr-form-constructor-payload-kept"
  let covered := fun body => do
    let .ok x := Parser.request body root start (← readings [])
      | throw (IO.userError "local cover probe")
    return x.signature.declarations.any
      (Collapse.localBound (Exec.Context.make x (Backend.runtime.host x)) (.app "SortT" []))
  unless (← covered text) && !(← covered (text.replace "constructor{}(\"x\")" "constructor{}()")) &&
      !(← covered (text.replace "sort SortT{} []" "sort SortT{} [hasDomainValues{}()]")) do
    throw (IO.userError "local cover must exclude other generators and tokens")

def cutChecks : IO Unit := do
  let (text,root,start) ← readControl "c5671-p3cut4-gen-dv-plain"
  let missing := String.intercalate "\n" ((text.splitOn "\n").filter fun line =>
    !line.contains "Lblr{}()" || !line.contains "Lbltt{}()")
  unless missing != text do throw (IO.userError "missing conflicting equation probe")
  check "unconstrained token" missing root start [] fun e => e matches .finals [_,_]
  let (text,root,start) ← readControl "c21-t409-equation"
  let extra := text.replace "endmodule"
    "axiom{R} \\implies{R}(\\top{R}(),\\equals{SortS{},R}(Lblf{}(X:SortS{}),Lbld{}())) []\nendmodule"
  let .ok x := Parser.request extra root start (← readings [])
    | throw (IO.userError "priority peer probe")
  let .ok p := Parser.pattern "\\and{SortS{}}(Lblf{}(Lbla{}()),\\not{SortS{}}(Lbld{}()))"
    | throw (IO.userError "priority peer residual")
  unless (Peers.reduce (Exec.Context.make x (Backend.runtime.host x)) p).isNone do
    throw (IO.userError "ignored competing equation")
  let (text,root,start) ← readControl "c10300-nojunk-inj-unwritten-two-generators"
  let incomplete := String.intercalate "\n" ((text.splitOn "\n").filter fun line => !line.contains "\\or{SortS{}}")
  unless incomplete != text do throw (IO.userError "missing cover probe")
  check "incomplete cover" incomplete root start [] fun e =>
    match e with
    | .finals (_ :: _ :: _) => true
    | _ => false
  let (text,_,start) ← readControl "c9107-r12fix-union-total"
  let .ok x := Parser.request (text.replace ", total{}()" "") "MAIN" start (← readings [])
    | throw (IO.userError "partial image probe")
  unless (Cut.range (Exec.Context.make x (Backend.runtime.host x)) x.start).isNone do
    throw (IO.userError "partial member of total union treated as inhabited")
