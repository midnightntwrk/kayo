import KoreLean.ModelCheck.Profiles
import KoreLean.ModelCheck.Token
import KoreLean.Proofs.Generated.PlainRuntime
import KoreLean.Proofs.Mixed.Conditional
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

def dataNode : Pat → Bool
  | .app .. | .dv .. => true
  | _ => false

def aliasData (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .ax _ => false
    | .symbol d => d.attrs.isEmpty
    | .aliasDecl d l r => !d.hooked && l.checkTree dataNode && r.checkTree dataNode
    | _ => true

def stationaryAliases (x : Request) : Bool :=
  decide ((x.signature.sentences.any (· matches .aliasDecl ..)) = true ∧ aliasData x.signature = true ∧
    Builtin.noDomains x.signature = true ∧ P1.refusal x = none ∧
    Registry.accepts Registry.parameters x.readings = true)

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
