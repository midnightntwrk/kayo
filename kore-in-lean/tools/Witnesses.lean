import tools.Algebra

open KoreLean KoreLean.Rulings

namespace Witnesses

private def ffi := "c3660-ffifree-t778-free-unwritable"
private def direct := "c7000-survmiss-t356-make-in-range-after-step"
private def nested := "c6287-k224c-projection-free-over-make"
private def below := "c3661-ffifree-t207-below-kitem-unwritable"

private def add (text extra : String) := text.replace "endmodule" (extra ++ "\nendmodule")

private def request (text root start : String) (flags : List String := []) : IO Request := do
  let .ok x := Parser.request text root start (← readings flags) | throw (IO.userError root)
  unless (P1.refusal x).isNone do throw (IO.userError s!"invalid request {root}")
  return x

private def alternatives : IO Unit := do
  let mk := r#"Lblmk{}(\dv{SortN{}}("0"),Lblk{}(\dv{SortN{}}("0")))"#
  let inj := r#"  axiom{} \implies{SortT{}}(\and{SortT{}}(Lblc{}(X:SortL{}),Lblc{}(Y:SortL{})),Lblc{}(\and{SortL{}}(X:SortL{},Y:SortL{}))) []
  axiom{} \implies{SortU{}}(\and{SortU{}}(Lbld{}(X:SortT{}),Lbld{}(Y:SortT{})),Lbld{}(\and{SortT{}}(X:SortT{},Y:SortT{}))) []"#
  for (id,ty,rhs) in [(ffi,"SortK{}","Lblfr{}(Lbla{}())"),(direct,"SortL{}",mk),
      (nested,"SortT{}","Lblc{}(" ++ mk ++ ")"),(ffi,"SortK{}","X:SortK{}")] do
    let (text,root,start) ← readControl id
    let decl := if id == nested then inj else "  symbol w{}() : " ++ ty ++ " [function{}()]"
    let lhs := if id == nested then "Lbla{}()" else "w{}()"
    let eq := "\\equals{" ++ ty ++ ",R}(" ++ lhs ++ "," ++ rhs ++ ")"
    for body in [eq,"\\not{R}(\\not{R}(" ++ eq ++ "))"] do
      let src := add text (decl ++ "\n  axiom{R} " ++ body ++ " []")
      let x ← request src root start
      let [rule] := x.signature.rules | throw (IO.userError root)
      unless (Backend.detect x [rule.rhs]).isNone do throw (IO.userError body)
      check body src root start [] fun e => e matches .finals [_]

private def noEdge (src root start a b : String) : IO Request := do
  let x ← request src root start
  let ctx := Exec.Context.make x (Backend.runtime.host x)
  let s := KSort.app a []
  let t := KSort.app b []
  let h := (injection s t).head
  let cache := Backend.cache x
  unless ctx.info.subsorts.isEmpty && !ctx.strictlyBelow s t && !cache.below s t &&
      !ctx.injective h && !cache.injectiveEvidence h && writtenCast x.signature s t &&
      ctx.functional h && cache.one h && !Entry.bears x.signature .castApart &&
      !Entry.bears x.signature .coherence do throw (IO.userError s!"claim convention in {root}")
  return x

private def claims : IO Unit := do
  let (src,root,start) ← readControl "c7135-readord3-claim-subsort-no-link"
  let x ← noEdge src root start "SortS" "SortT"
  let extra := add src r#"  axiom{} \top{SortS{}}() [simplification{}(),symbol-overload{}(Lbla{}(),Lblb{}())]"#
  let y ← noEdge extra root start "SortS" "SortT"
  unless (Exec.familyIndex y.signature).isEmpty && !Entry.bears y.signature .overloadUncovered do
    throw (IO.userError "claim-only overload")
  let [r] := x.signature.rules | throw (IO.userError root)
  check "claim-only edge" src root start [] fun e =>
    e == .finals [.bin .conj r.ty r.rhs (.un .neg r.ty x.start)]
  let (src,root,start) ← readControl "c6285-k224c-supersort-collapse-over-make"
  let claim := add (src.replace "[subsort{SortT{}, SortU{}}()]" "[]")
    r#"  axiom{} \top{SortU{}}() [simplification{}(),subsort{SortT{}, SortU{}}()]"#
  let x ← noEdge claim root start "SortT" "SortU"
  check "claim-only supersort" claim root start [] (· == .finals [x.start])
  -- Keep the frozen answer while distinguishing the t401 scope of b.
  for fn in [false,true] do
    let body := if fn then src.replace "Lblb{}() : SortU{} []" "Lblb{}() : SortU{} [function{}()]" else src
    let y ← request body root start
    let some b := y.signature.symbols["Lblb"]? | throw (IO.userError root)
    unless castScope (OverloadPolicy.edges y.signature) b != fn do throw (IO.userError "t401 scope")
    check s!"supersort function={fn}" body root start [] (· == .finals [.app ⟨"Lbla",[]⟩ []])

private def world : IO Unit := do
  let rm := r#"  sort Z{} []
  hooked-symbol rm{}(SortKItem{}) : Z{} [function{}(),total{}(),hook{}("IO.remove")]"#
  for id in [ffi,direct] do
    let (text,root,start) ← readControl id
    let src := add text rm
    let x ← request src root start
    let host := Backend.runtime.host x
    let [rule] := x.signature.rules | throw (IO.userError root)
    unless (Structural.priorClash host x).any (cited [.hookResult]) &&
        (Structural.detector ⟨src, start⟩ (Backend.cache x) host x [rule.rhs]).any (cited [.hookResult]) do
      throw (IO.userError "masked World contradiction")
    check id src root start [] (cited [.hookResult])
  let (src,root,start) ← readControl "c996-kdworld-t771-remove-unnamed"
  let (exactText,fr,fs) ← readControl ffi
  let (extText,er,es) ← readControl below
  for mode in ["hook-carries","dedup","rest"] do
    let flags := ["hook-at-declared-sort=" ++ mode]
    let residual := fun e => e matches End.finals [_]
    let emptySeq := fun e => e == End.unwritable Builtin.World.k ffiFree
    check ("t207 " ++ mode) src root start flags
      (if mode == "rest" then residual else cited [.hookResult])
    check ("settled FFI " ++ mode) exactText fr fs flags emptySeq
    check ("extended FFI " ++ mode) extText er es flags (if mode == "rest" then residual else emptySeq)
    let dot := add exactText "  symbol dotk{}() : SortK{} [function{}(),functional{}()]"
    check ("written FFI " ++ mode) dot fr fs flags
      (· == .finals [.app ⟨"Lblc",[]⟩ [.app Builtin.World.dot []]])
    for bad in [rm.replace "(SortKItem{})" "()", rm.replace "(SortKItem{})" "(SortKItem{},SortKItem{})",
        rm.replace "hook{}" "hook{Z{}}",rm.replace "\"IO.remove\"" "inert{}()"] do
      let text := add exactText bad
      let x ← request text fr fs flags
      unless (Structural.detect (Backend.runtime.host x) x).isNone do throw (IO.userError bad)
      check ("inert World " ++ mode) text fr fs flags residual

private def witnesses : IO Unit := do
  let ffiCases := [ffi,below,"c12828-hook-form-param-fn-writer-payload","c12829-hook-form-param-fn-writer-twin"]
  let lists := [direct,nested,"c12904-kept-free-macro-payload","c12915-kept-free-macro-root",
    "c6289-k224d-nojunk-every-symbol-listed-over-make","c6293-k224e-hooked-total-facts-free-over-make",
    "c6296-k224f-bool-oneway-no-apart-free-over-make","c6319-k224g-ctor-nojunk-whole-free-over-make",
    "c7306-readord-nojunk-list-flat","c7307-readord-nojunk-list-nested","c7685-endkind4-param-element-no-unit"]
  for id in ffiCases ++ lists do
    let (src,_,start) ← readControl id
    let some line := (src.splitOn "\n").find? (·.startsWith "module ") | throw (IO.userError id)
    let root := (line.drop 7).trimAscii.toString
    let x ← request src root start
    let host := Backend.runtime.host x
    let source : Gaps.GapSource := ⟨src, start⟩
    let detect := Structural.detector source (Backend.cache x) host
    let some ⟨.unwritable s entry,e⟩ := Exec.concludeValid detect Backend.runtimeCompiler x 200
      | throw (IO.userError s!"missing unwritable end for {id}")
    let expected := if ffiCases.contains id then (Builtin.World.k,ffiFree)
      else (KSort.app "SortL" [],offRange)
    unless (s,entry) == expected do throw (IO.userError s!"wrong citation for {id}")
    if ok : Exec.confirm detect Backend.runtimeCompiler x ⟨.unwritable s entry,e⟩ = true then
      have _ := fun (priority : Choice → Formula → Option Nat) (rules : Judgments) =>
        (Exec.confirmed_structural_unwritable priority (text := source) (x := x)
          (s := s) (id := entry) (e := e) rules ok).2
      IO.println s!"P3 {id}  {entry}"
    else throw (IO.userError s!"failed replay for {id}")

private def variables : IO Unit := do
  let text := r#"[]
module TEST
  sort S{} []
  symbol a{}() : S{} [functional{}()]
  symbol partial{}() : S{} [function{}()]
  symbol f{}(S{}) : S{} [function{}()]
  axiom{} \equals{S{},S{}}(a{}(),f{}(X:S{})) []
endmodule []"#
  let s := KSort.app "S" []
  let x : Var := ⟨"X",s,false⟩
  let a := Pat.app ⟨"a",[]⟩ []
  let f : Head := ⟨"f",[]⟩
  let ctx ← contextFor text "TEST" "f{}(partial{}())" []
  let arg := Pat.app ⟨"partial",[]⟩ []
  let call := Pat.app f [arg]
  unless ctx.constantHead? f == some (a,s) && !ctx.inhabited arg && !ctx.singleton call &&
      ctx.fixedCall call == call && ctx.normalize call != a do throw (IO.userError "partial argument")
  let eq := Pat.cmp .eq s s (.var x) a
  let inner := Pat.bind .ex s x eq
  let shadow := Pat.bind .ex s x inner
  let y : Var := ⟨"Y",s,false⟩
  let capture := Pat.bind .ex s x (.bin .conj s (.cmp .eq s s (.var x) (.var y)) (.bind .ex s y eq))
  unless ctx.instantiateWitness 64 shadow == shadow && ctx.openWitness 64 capture == capture &&
      inner.subst KSort.var (fun _ => some a) == inner &&
      (Exec.simpleVars? [.var x,.var x]).isNone do throw (IO.userError "binder scope")
  for args in ["X:S{},X:S{}","@X:S{},@Y:S{}","X:S{},Y:S{}"] do
    let body := "\\equals{S{},S{}}(" ++ args ++ ")"
    let .ok pat := Parser.pattern body | throw (IO.userError body)
    let c ← contextFor (add text ("  axiom{} " ++ body ++ " []")) "TEST" "a{}()" []
    let distinct := args == "X:S{},Y:S{}"
    unless (Exec.writtenOneSort? pat).isSome == distinct && c.equalSeed s == distinct &&
        c.oneSort 4 s == distinct do throw (IO.userError body)
  IO.println "partial calls, shadowed binders and variable equalities checked"

-- Check the definitions as well as the certificate. A discarded speculative
-- traversal would be invisible in the output rows of the second search.
open Lean in
run_cmd do
  let env ← getEnv
  let some (.defnInfo cli) := env.find? ``CLI.evaluate | throwError "missing CLI"
  let sites ← IO.mkRef 0
  cli.value.forEach fun e => do
    if e.isAppOfArity ``Exec.concludeValid 4 then sites.modify (· + 1)
    if e.isConstOf ``Exec.runValid || e.isConstOf ``Exec.explore then
      throwError "CLI bypasses ordinary settlement"
  unless (← sites.get) == 1 do throwError "expected one ordinary search"
  let mut todo := [``Structural.beforeSearch, ``Structural.detector]
  let mut seen := NameSet.empty
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    if name == ``Exec.runValid || name == ``Exec.explore then
      throwError "search reachable from a structural reader"
    let some (.defnInfo d) := env.find? name | continue
    for dep in d.value.getUsedConstants do
      if (`KoreLean).isPrefixOf dep then todo := dep :: todo

-- Ordinary settlement consumes the single completed search. In particular,
-- the finals reader has no separate exploration or budget of its own.
example (compile : Exec.HostCompiler) (x : Request) (budget : Nat) (detect : Exec.Detector) :
    Exec.concludeValid detect compile x budget =
      (Exec.runValid compile x budget).map (Exec.settle detect x) := rfl

private def mapGraph : IO Unit := do
  let dir := "../semantics/kore/cases/c20-map-key-fixed/"
  let text ← IO.FS.readFile (dir ++ "definition.kompile-7.1.337-haskell.kore")
  let start ← IO.FS.readFile (dir ++ "start.kore")
  let x ← request text "CASE" start
  let cache := Backend.cache x
  let host := (Backend.runtimePlugin x cache).host
  let ctx := Exec.Context.make x host
  unless !ctx.info.collapsible && (Structural.beforeSearch Backend.runtimeCompiler x).isNone &&
      ctx.info.covers.any (fun (_,hs) => match hs with
        | [h] => (ctx.sig.profile? h).any (fun (args,_) => !args.isEmpty)
        | _ => false) do throw (IO.userError "c20 collapse gate")
  let detect := Structural.detector ⟨text, start⟩ cache host
  let some report := Exec.concludeValid detect Backend.runtimeCompiler x 200 | throw (IO.userError "c20 exhausted")
  let ⟨.finals fs,.graph rows⟩ := report | throw (IO.userError "missing c20 graph")
  unless rows.length == 9 && fs.length == 5 && fs == Exec.outputs rows &&
      Exec.confirm detect Backend.runtimeCompiler x report do throw (IO.userError "c20 replay")
  IO.println "c20 completed and replayed nine rows with five outputs"

def run : IO Unit := do
  alternatives
  claims
  world
  witnesses
  variables
  mapGraph

end Witnesses
