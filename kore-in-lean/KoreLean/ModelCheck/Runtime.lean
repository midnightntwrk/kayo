import KoreLean.ModelCheck.Profiles
import KoreLean.ModelCheck.Token
import KoreLean.Backend.Runtime
import KoreLean.Rulings.Conditional
import KoreLean.Parser.CellSource
import KoreLean.Parser.RuleAliases
import KoreLean.Interpreter.Refute
import KoreLean.Registry.Snapshot

namespace KoreLean.Backend

/-- Each construction can decide the same model-existence question.
    Stop at the first answer. Declining every test is inconclusive.
    No default reading is inserted. -/
def runtimeModel? (ps : Registry.Table) (x : Request) : Option Bool :=
  constructorModel? ps x <|> BooleanModel.model? ps x <|> IntegerModel.model? ps x <|>
    MixedModel.model? ps x <|> PacketModel.model? ps x <|> TokenModel.model? ps x

end KoreLean.Backend

namespace KoreLean.ModelCheck
open CellErratum.Source Rulings

def primitiveSupported (x : Request) : Bool :=
  BooleanModel.supports x || IntegerModel.supports x ||
    (MixedModel.supports x && MixedModel.conditionalSafe x.signature x.readings)

def deploymentSupported (x : Request) : Bool :=
  primitiveSupported x ||
    (Builtin.noDomains x.signature && (SingletonModel.supports x || GeneratedModel.supports x)) ||
    PacketModel.supports x || TokenModel.supports Registry.parameters x

private structure Profiles where
  checks : Checks
  singleton : Thunk Bool
  generated : Thunk Bool
  boolean : Thunk Bool
  integer : Thunk Bool
  mixed : Thunk Bool
  packet : Thunk Bool
  token : Thunk Bool
  satisfiable : Thunk Bool

private def Profiles.prepare (ps : Registry.Table) (x : Request) : Profiles :=
  let c := Checks.ofRequest x
  { checks := c
    singleton := .mk fun _ => SingletonModel.supportsWith c
    generated := .mk fun _ => GeneratedModel.supportsWith c
    boolean := .mk fun _ => BooleanModel.supportsWith c
    integer := .mk fun _ => IntegerModel.supportsWith c
    mixed := .mk fun _ => MixedModel.supportsWith c
    packet := .mk fun _ => PacketModel.supportsWith c
    token := .mk fun _ => TokenModel.supportsWith ps c
    satisfiable := .mk fun _ => Registry.satisfiable ps c.readings }

private def Profiles.constructorModel? (p : Profiles) : Option Bool :=
  if p.checks.noDomains.get then
    if p.singleton.get then some p.satisfiable.get
    else if p.generated.get then some p.satisfiable.get
    else if p.checks.refusal.get = none ∧ GeneratedModel.seedConflictWith p.checks = true then
      some false
    else none
  else none

private def Profiles.runtimeModel? (p : Profiles) : Option Bool :=
  let answer := fun (test : Thunk Bool) => if test.get then some p.satisfiable.get else none
  p.constructorModel? <|> answer p.boolean <|> answer p.integer <|>
    answer p.mixed <|> answer p.packet <|> answer p.token

private def Profiles.primitiveSupported (p : Profiles) : Bool :=
  let c := p.checks
  p.boolean.get || p.integer.get ||
    (p.mixed.get && MixedModel.conditionalSafe c.signature.get c.readings)

private def Profiles.deploymentSupported (p : Profiles) : Bool :=
  p.primitiveSupported || (p.checks.noDomains.get && (p.singleton.get || p.generated.get)) ||
    p.packet.get || p.token.get

private def runtimeModelShared? (ps : Registry.Table) (x : Request) : Option Bool :=
  (Profiles.prepare ps x).runtimeModel?

@[csimp] theorem runtimeModel?_eq_shared : Backend.runtimeModel? = runtimeModelShared? := rfl

private def primitiveSupportedShared (x : Request) : Bool :=
  (Profiles.prepare Registry.parameters x).primitiveSupported

@[csimp] theorem primitiveSupported_eq_shared :
    primitiveSupported = primitiveSupportedShared := rfl

private def deploymentSupportedShared (x : Request) : Bool :=
  (Profiles.prepare Registry.parameters x).deploymentSupported

@[csimp] theorem deploymentSupported_eq_shared :
    deploymentSupported = deploymentSupportedShared := rfl

inductive Finding where
  | realized
  | inconsistentProfile
  | emptyAxiom (f : Formula)
  | clash (why : Exec.Conflict.Witness)
  deriving Repr, Inhabited

def Finding.positive : Finding → Bool
  | .realized => true
  | _ => false

def find (i : Input) : Option Finding :=
  match Exec.inconsistent? i.request.signature with
  | some f => some (.emptyAxiom f)
  | none =>
    match Backend.runtimeModel? Registry.parameters i.request with
    | some true => if i.views.additions = [] then some .realized else none
    | some false => some .inconsistentProfile
    | none => (Exec.Conflict.audit (Backend.runtimeCompiler i.request) i.request
        (Exec.Refute.queries i.request)).map Finding.clash

private def findShared (i : Input) : Option Finding :=
  let p := Profiles.prepare Registry.parameters i.request
  match Exec.inconsistent? p.checks.signature.get with
  | some f => some (.emptyAxiom f)
  | none =>
    match p.runtimeModel? with
    | some true => if i.views.additions = [] then some .realized else none
    | some false => some .inconsistentProfile
    | none => (Exec.Conflict.audit (Backend.runtimeCompiler i.request) i.request
        (Exec.Refute.queries i.request)).map Finding.clash

@[csimp] theorem find_eq_shared : find = findShared := rfl

def deployed (x : Request) : Option Bool :=
  match Exec.inconsistent? x.signature with
  | some _ => some false
  | none => if stationaryAliases x then some true else
    match Backend.runtimeModel? Registry.parameters x with
    | none => none
    | some false => some false
    | some true =>
      match Conditional.citations (Exec.Context.make x (Backend.runtimeCompiler x)) with
      | some _ => some false
      | none => if deploymentSupported x then some true else none

private def deployedShared (x : Request) : Option Bool :=
  let p := Profiles.prepare Registry.parameters x
  match Exec.inconsistent? p.checks.signature.get with
  | some _ => some false
  | none => if stationaryAliasesWith p.checks then some true else
    match p.runtimeModel? with
    | none => none
    | some false => some false
    | some true =>
      match Conditional.citations (Exec.Context.make x (Backend.runtimeCompiler x)) with
      | some _ => some false
      | none => if p.deploymentSupported then some true else none

@[csimp] theorem deployed_eq_shared : deployed = deployedShared := rfl

def parseDeployed (text root initial : String) (rs : Readings) :
    Except String {p : Request × Request //
      Parser.RuleAliases.read text root initial rs = .ok (.accepted p.1 p.2)} :=
  match Parser.RuleAliases.read text root initial rs with
  | .error msg => .error msg
  | .ok (.accepted written x) => .ok ⟨(written, x), rfl⟩
  | .ok (.halted ..) => .error "no interpreted request"
  | .ok (.refused id) => .error id
  | .ok (.unsupported why) => .error why

end KoreLean.ModelCheck
