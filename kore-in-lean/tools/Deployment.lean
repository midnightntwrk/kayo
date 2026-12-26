import KoreLean.ModelCheck

open KoreLean

private def deployment (label decls start : String) (rs : Readings) (expected : Option Bool) : IO Unit := do
  let text := "[]\nmodule TEST\n" ++ decls ++ "\nendmodule []"
  let .ok report := ModelCheck.readDeployed (fun _ _ => none) text "TEST" start rs
    | throw (IO.userError s!"{label} did not elaborate")
  let actual := report.decision.map ModelCheck.DeploymentDecision.positive
  unless actual == expected do throw (IO.userError s!"{label}: got {actual}, expected {expected}")

def deploymentChecks : IO Unit := do
  let base := "sort S{} []\n"
  let strict := [(Point.constructorMeaning.key, "constructors-for-sort"),
    (Point.finiteTerms.key, "generated")]
  deployment "no constructors" (base ++ "symbol a{}() : S{} []") "a{}()" [] (some true)
  let seed := "symbol a{}() : S{} [constructor{}()]\n"
  let step := "symbol f{}(S{}) : S{} [constructor{}()]"
  deployment "finite" (base ++ seed ++ step) "f{}(a{}())" strict (some true)
  deployment "one step" (base ++ step) "X:S{}"
    [(Point.constructorMeaning.key,"constructors-for-sort"),(Point.finiteTerms.key,"one-step")] (some true)
  deployment "missing seed" (base ++ step) "X:S{}" strict (some false)
  let tokens := "sort S{} [hasDomainValues{}()]\n"
  let literal := r#"\dv{S{}}("text")"#
  deployment "token" tokens literal [("hookless-token-literal","distinct-elements")] (some true)
  deployment "covered token" (tokens ++ seed) literal strict none
  deployment "free token" (tokens ++ seed) literal
    [(Point.constructorMeaning.key,"no-confusion")] (some true)
  let family := r#"sort Pair{A,B} []
symbol empty{X,Y}() : Pair{X,Y} [constructor{}()]
symbol pair{X,Y}(X,Y) : Pair{X,Y} [constructor{}()]"#
  deployment "parametric seed" (base ++ seed ++ family)
    "pair{S{},Pair{S{},S{}}}(a{}(),empty{S{},S{}}())" strict (some true)
  deployment "nonuniform seed" (base ++ seed ++ family.replace "empty{X,Y}() : Pair{X,Y}"
    "empty{X,Y}() : Pair{X,X}") "empty{S{},S{}}()" strict none
  let packet := r#"hooked-sort I{} [hook{}("INT.Int")]
hooked-sort B{} [hook{}("BOOL.Bool")]
hooked-sort T{} [hook{}("STRING.String")]
symbol pack{}(I{},B{},T{}) : S{} [constructor{}()]"#
  let value := r#"pack{}(\dv{I{}}("2"),\dv{B{}}("true"),\dv{T{}}("ok"))"#
  deployment "packet" (base ++ packet) value strict (some true)
  deployment "foreign domain" (base ++ packet.replace "STRING.String" "BYTES.Bytes") value strict none
  deployment "packet contradiction" (base ++ packet ++ "\naxiom{} \\bottom{S{}}() []")
    value strict (some false)
  let pick := r#"hooked-symbol pick{X,Y}(B{},X,Y) : X [function{}(),total{}(),hook{}("KEQUAL.ite")]"#
  deployment "packet conditional" (base ++ packet ++ "\n" ++ pick) value
    [("hook-at-declared-sort","hook-carries")] none
  let aliasDecl := "alias main{}() : S{} where main{}() := "
  deployment "data alias" (base ++ "symbol a{}() : S{} []\n" ++ aliasDecl ++ "a{}() []")
    "main{}()" [] (some true)
  let text := "[] module TEST " ++ base ++ aliasDecl ++ "\\bottom{S{}}() [] endmodule []"
  let .ok written := Parser.request text "TEST" "main{}()" [] | throw (IO.userError "empty alias")
  if ModelCheck.stationaryAliases written then throw (IO.userError "accepted non-data alias")
  deployment "alias contradiction" (base ++ "symbol a{}() : S{} []\n" ++ aliasDecl ++
    "a{}() []\naxiom{} \\bottom{S{}}() []") "main{}()" [] (some false)

#print axioms ModelCheck.packet_deployed
#print axioms ModelCheck.constructor_deployed
#print axioms ModelCheck.deployed_sound
