import tools.Normalization

open KoreLean KoreLean.Rulings

-- Check model existence together with the activation certificates.
open Models in
example : P3 LibraryModel.standard Binders.x ∧ P3 LibraryModel.standard Views.x ∧
    P3 LibraryModel.standard Models.Float.x ∧
    P3 {LibraryModel.standard with conventions := Separation.Laws} Overload.x :=
  ⟨Binders.realizes,Views.realizes,Models.Float.realizes,Overload.realizes⟩

example := @Models.Binders.effects
example := @Models.Binders.chained
example := @Builtin.Substitution.no_chain_graph
example := @Models.Views.active
example := @Models.Views.operations
example := @Models.Float.observes
example := @Models.Float.distinct
example := @Models.Overload.active
example := @Models.Overload.disjoint


namespace Algebra
open Models
open Builtin (call?)
open Builtin.Equality

example := Models.AnywhereAlgebra.anywhere_root_class_apart_model
example := Models.AnywhereAlgebra.recursiveLaws
example := Models.AnywhereAlgebra.active
example := HookImageModel.active
example := HookImageModel.realizes
example := FamilyModel.active
example := FamilyModel.realizes
example := Models.AnywhereAlgebra.extendedLaws

private def writtenOnly := ["kore-anywhere-apart=written-only"]
private def explicitInj := "injective-attribute-meaning=injectivity-axiom"

private def parse (text root start : String) (flags : List String) : IO Request := do
  let .ok req := Parser.request text root start (← readings flags) | throw (IO.userError root)
  unless (P1.refusal req).isNone do throw (IO.userError s!"invalid variant of {root}")
  return req

private def identityChecks : IO Unit := do
  for id in ["c11789-anywhere-identity-plain-variable-first","c11816-anywhere-identity-bound-side-second"] do
    let (text,_,start) ← readControl id
    let root := "ANYWHERE-EXTRA"
    let h := head "Lblk"
    let ps := [mark "Lbla"]
    let qs := [mark "Lblb"]
    for flags in [[],writtenOnly] do
      let ctx ← contextFor text root start flags
      let cache := Builtin.Equality.prepare ctx.sig ctx.readings
      unless !ctx.injectiveMark h && !cache.injectiveEvidence h &&
          cache.injectiveOn h ps qs == flags.isEmpty &&
          ctx.apart (.app h ps) (.app h qs) == flags.isEmpty &&
          !cache.injectiveOn h [.var ⟨"X",sort "SortS",false⟩] qs &&
          !cache.injectiveOn h [mark "Lbldone"] qs && !cache.injectiveOn h [] qs do
        throw (IO.userError s!"{id} mis-scoped identity")
    check id text root start writtenOnly pairOfCuts
    check id text root start [] fun e =>
      e == .finals [.app (head "Lblg") [.app h ps,.app h qs]]
  let core := r#"  sort S{} []
  symbol a{}() : S{} [constructor{}(),functional{}()]
  symbol b{}() : S{} [constructor{}(),functional{}()]
  symbol k{}(S{}) : S{} [anywhere{}(),injective{}(),functional{}()]
  axiom{R} \exists{R}(V:S{},\equals{S{},R}(V:S{},a{}())) []
  axiom{R} \exists{R}(V:S{},\equals{S{},R}(V:S{},b{}())) []
  axiom{} \not{S{}}(\and{S{}}(a{}(),b{}())) []
  axiom{R} \implies{R}(\in{S{},R}(X:S{},a{}()),\equals{S{},R}(k{}(X:S{}),k{}(a{}()))) [anywhere{}()]
  axiom{R} \equals{S{},R}(k{}(a{}()),k{}(b{}())) []"#
  probe "constant k" core "k{}(a{}())" writtenOnly fun e => e matches .finals [_]
  probe "explicit k" core "k{}(a{}())" (explicitInj :: writtenOnly) fun e => e matches .noModel _

private def pluginChecks : IO Unit := do
  let source := r#"[]
module TEST
  sort A{} []
  hooked-sort Bool{} [hook{}("BOOL.Bool")]
  hooked-sort M{} [hook{}("MAP.Map"),element{}(entry{}()),unit{}(nil{}()),concat{}(cat{}())]
  symbol a{}() : A{} [constructor{}(),functional{}()]
  symbol b{}() : A{} [constructor{}(),functional{}()]
  symbol partial{}() : A{} [function{}()]
  symbol many{}() : A{} [anywhere{}()]
  symbol k{}(A{}) : A{} [anywhere{}(),injective{}(),functional{}()]
  hooked-symbol eq{}(A{},A{}) : Bool{} [function{}(),hook{}("KEQUAL.eq")]
  hooked-symbol entry{}(A{},A{}) : M{} [function{}(),hook{}("MAP.element")]
  hooked-symbol nil{}() : M{} [function{}(),hook{}("MAP.unit")]
  hooked-symbol cat{}(M{},M{}) : M{} [function{}(),hook{}("MAP.concat")]
  hooked-symbol get{}(M{},A{}) : A{} [function{}(),hook{}("MAP.lookup")]
  axiom{R} \exists{R}(V:A{},\equals{A{},R}(V:A{},a{}())) []
  axiom{R} \implies{R}(\in{A{},R}(X:A{},a{}()),\equals{A{},R}(k{}(X:A{}),k{}(a{}()))) [anywhere{}()]
endmodule []"#
  for mode in ["rest","dedup","hook-carries"] do
    for strict in [false,true] do
      let flags := ("hook-at-declared-sort=" ++ mode) :: writtenOnly ++ (if strict then [explicitInj] else [])
      for isMap in [false,true] do
        let name := if isMap then "SortKItem" else "SortK"
        let text := source.replace "A{}" (name ++ "{}")
        let req ← parse text "TEST" "a{}()" flags
        let u : Runtime := ⟨req.signature,req.readings,Builtin.Equality.prepare req.signature req.readings⟩
        let a := mark "a"
        let b := mark "b"
        let wrap := fun p => Pat.app (head "k") [p]
        for arg in [b,mark "partial",mark "many"] do
          let p := wrap a
          let q := wrap arg
          let rows := Pat.app (head "cat") [.app (head "entry") [p,a],.app (head "entry") [q,b]]
          let some call := if isMap then call? u.sig (head "get") [rows,p] else call? u.sig (head "eq") [p,q]
            | throw (IO.userError "invalid plugin call")
          let result := if isMap then KeyAsk.lookup u call else Ask.ask u false call
          let expected := strict && arg == b
          unless (result matches .value _) == expected &&
              (expected || result == .unknown) && (Ask.meet? u p q).isSome == expected do
            throw (IO.userError s!"{call.key} {mode} {strict} {repr arg} {repr result}")
  IO.println "KEQUAL and MAP wrapper and partial-key checks passed"

private def coverChecks : IO Unit := do
  let (text,root,start) ← readControl "c5787-anywhere2-t818-root-class-apart"
  let req ← parse text root start []
  unless req == Models.AnywhereAlgebra.exampleRequest .anywhere do throw (IO.userError "c5787 witness source mismatch")
  check "c5787" text root start [] (· == .finals [req.start])
  check "c5787 written" text root start writtenOnly pairOfCuts
  let unmarked := text.replace "Lblf{}(SortS{}) : SortS{} [anywhere{}()]" "Lblf{}(SortS{}) : SortS{} []"
  let bareHead ← contextFor unmarked root start []
  unless unmarked != text && !bareHead.generatedCover (sort "SortS") do
    throw (IO.userError "anywhere equation with unmarked head")
  let extra := "  symbol h{}(SortS{}) : SortS{} [function{}()]\n" ++
    String.join (["Lbla","Lblb","Lblc"].map fun n =>
      "  axiom{R} \\implies{R}(\\in{SortS{},R}(X:SortS{}," ++ n ++
      "{}()),\\equals{SortS{},R}(h{}(X:SortS{}),\\bottom{SortS{}}())) []\n")
  let body := text.replace "endmodule" (extra ++ "endmodule")
  let initial := "Lblst{}(h{}(Lblf{}(Lblb{}())))"
  let x ← parse body root initial []
  let ctx := Exec.Context.make x (Backend.runtime.host x)
  let s := sort "SortS"
  let some eqs := ctx.info.equations["h"]? | throw (IO.userError "missing h")
  let .app _ [arg] := x.start | throw (IO.userError initial)
  unless !ctx.generatedCover s && !Generation.covered ctx.sig s && ctx.emptyCall arg == arg &&
      (ctx.generatorList s).length == 3 &&
      (ctx.generatorList s).all (fun h => eqs.any (ctx.emptyAt (head "h") s h)) do
    throw (IO.userError "incomplete anywhere cover")
  check "partial h" body root initial [] pairOfCuts

private def structuralChecks : IO Unit := do
  let (text,root,start) ← readControl "c10883-function-constructor-symbol-against-constructor"
  check "c10883" text root start [] (· == .finals [mark "Lbldone"])
  check "c10883 with no junk disabled" text root start ["constructor-attribute-meaning=no-confusion"] pairOfCuts
  let ctx ← contextFor text root start []
  unless ctx.functional (head "Lblb") && !ctx.injective (head "Lblb") &&
      !ctx.separated (head "Lblb") (head "Lblc") do throw (IO.userError "lost written evidence")
  let (ls,lr,init) ← readControl "c4505-listhole2-nojunk-list-exists-nomodel"
  let body := String.intercalate "\n" ((ls.splitOn "\n").filter fun l =>
    !(l.contains "\\exists{R} (Val:SortT{}"))
  let body := (body.replace "Lblb{}() : SortT{} []" "Lblb{}() : SortT{} [function{}(),constructor{}()]").replace
    "Lblc{}() : SortT{} []" "Lblc{}() : SortT{} [function{}()]"
  let flags := ["constructor-attribute-meaning=no-confusion"]
  let x ← parse body lr init flags
  let lc := Exec.Context.make x (Backend.runtime.host x)
  unless lc.isFunction (head "Lblb") && !lc.total (head "Lblb") && !lc.total (head "Lblc") &&
      (ListImages.citations lc).isNone && (Structural.detect lc.host x).isNone do
    throw (IO.userError "function list-image clash")
  check "partial list images" body lr init flags fun e => e matches .finals [_]
  let withArgs := body.replace "function{}(),constructor{}()" r#"function{}("x"),constructor{}()"#
  for mode in ["by-name","exact-pattern"] do
    let rc ← contextFor withArgs lr init (("function-attribute-with-arguments=" ++ mode) :: flags)
    let cache := Builtin.Equality.prepare rc.sig rc.readings
    let b := head "Lblb"
    let eligible := mode == "exact-pattern"
    unless rc.isFunction b != eligible && rc.constructorHead b == eligible &&
        rc.total b == eligible && cache.injectiveEvidence b == eligible do
      throw (IO.userError s!"t811 {mode}")
  let (ps,pr,initial) ← readControl "c5092-ovlfix8-projection-narrower-domain-nomodel"
  let change := fun arg => ps.replace "(I:SortK{}, kseq" ("(" ++ arg ++ ", kseq")
  let variant := (change "b{}(I:SortK{})").replace "endmodule"
    "  symbol b{}(SortK{}) : SortK{} [function{}(),constructor{}(),functional{}()]\nendmodule"
  let y ← parse variant pr initial []
  let pc := Exec.Context.make y (Backend.runtime.host y)
  unless pc.functional (head "b") && !pc.injective (head "b") && !pc.separated (head "b") (head "kseq") &&
      (Structural.detect pc.host y).isNone do throw (IO.userError "projection clash")
  check "constant projection operand" variant pr initial [] fun e => e matches .finals _
  for (src,es) in [(ps,[Entry.coherence,.overloadUncovered,.writtenFacts]),(change "dotk{}()",[.writtenFacts])] do
    let z ← parse src pr initial []
    let c := Exec.Context.make z (Backend.runtime.host z)
    unless ProjectionDomain.citations c == some es && (Structural.detect c.host z).any (cited es) do
      throw (IO.userError s!"projection dependencies {repr (ProjectionDomain.citations c)}")
    check "projection domain" src pr initial [] (cited es)

private def collisionChecks : IO Unit := do
  let (text,root,start) ← readControl "c10609-law-general-injective-leaf"
  for mode in ["no-confusion","constructors-for-sort","constructors-unless-equated"] do
    let flags := ["constructor-attribute-meaning=" ++ mode]
    let ctx ← contextFor text root start flags
    unless !ctx.injective (head "g") && !ctx.injective (head "p") do throw (IO.userError mode)
    check mode text root start flags (· == .finals [mark "fin"])
    check (mode ++ " explicit") text root start (explicitInj :: flags)
      (cited [.algebraicLaws,.writtenFacts,.injectiveAlone,.constructorAlone])
  for mode in ["attribute-only","unique-output"] do
    check mode text root start ["injective-attribute-meaning=" ++ mode] (· == .finals [mark "fin"])

private def scopeChecks : IO Unit := do
  let (text,root,start) ← readControl "c2091-nonground-t711-occurs-inj"
  let dup := text.replace "endmodule" "  symbol other{A,B}(A) : B [sortInjection{}()]\nendmodule"
  for (src,flags) in [(text,[]),(dup,[]),(text,["constructor-terms-finite=one-step"]),
      (text,["constructor-cycle-through-injection=injection-leaf"])] do
    let req ← parse src root start flags
    let ctx := Exec.Context.make req (Backend.runtime.host req)
    let .app h qs := req.start | throw (IO.userError start)
    let x := Pat.var ⟨"X",sort "SortA",false⟩
    unless ctx.apart (.app h [x,x]) req.start == (src == text && flags.isEmpty) &&
        (src == text || !ctx.info.uniqueCast) && qs.length == 2 do throw (IO.userError "cycle scope")
  let source := r#"[]
module TEST
  sort S{} []
  symbol a{}() : S{} [constructor{}()]
  symbol b{}() : S{} [constructor{}()]
  symbol pair{}(S{},S{}) : S{} [constructor{}()]
endmodule []"#
  let ctx ← contextFor source "TEST" "a{}()" []
  let s := sort "S"
  let v : Var := ⟨"X",s,false⟩
  let a := mark "a"
  let b := mark "b"
  let pair := fun l r => Pat.app (head "pair") [l,r]
  let cond := Pat.test .ceil s s (.bin .conj s a b)
  let held := Pat.bin .disj s (.bin .conj s a cond) (.bin .conj s b (.un .neg s cond))
  let parts := ctx.heldParts s (pair held held)
  let nonStrict := Pat.bin .disj s (pair held held) a
  let notExclusive := Pat.bin .disj s (.bin .conj s a cond) (.bin .conj s b cond)
  unless parts == [.bin .conj s (pair a a) cond,.bin .conj s (pair b b) (.un .neg s cond)] &&
      ctx.heldParts s nonStrict == [nonStrict] && (Exec.Context.heldValues notExclusive).isNone do
    throw (IO.userError "repeated held calls diverged")
  let binder := Pat.bind .ex s v (.bin .conj s (.var v) cond)
  let outside := Pat.bin .conj s (pair (.var v) a) binder
  let inside := Pat.bind .ex s v (pair (.bin .conj s (.var v) cond) a)
  let shadow := Pat.bin .conj s (pair (.var v) a) (.bind .ex s v binder)
  unless Exec.Arrange.inward s outside == outside && outside.freeVars.contains v &&
      Exec.Arrange.inward s shadow == shadow && shadow.freeVars.contains v &&
      ctx.heldParts s inside == [inside] && ctx.heldParts s outside == [outside] do
    throw (IO.userError "existential capture")
  IO.println "cycle, repeated held calls and binder scope checked"

def run : IO Unit := do
  identityChecks
  pluginChecks
  coverChecks
  structuralChecks
  collisionChecks
  scopeChecks

end Algebra
