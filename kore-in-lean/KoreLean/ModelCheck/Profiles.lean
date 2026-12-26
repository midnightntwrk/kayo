import KoreLean.Proofs.Generated.Finite
import KoreLean.Proofs.Boolean.Profile
import KoreLean.Proofs.Integer.Algebra
import KoreLean.Proofs.Mixed.Carrier
import KoreLean.Proofs.Packet.Seeds

namespace KoreLean.IntegerModel

def presentedSorts (sig : Signature) : List KSort :=
  sig.sentences.filterMap fun
    | .sortDecl d => some (.app d.name [])
    | _ => none

def active (sig : Signature) : Bool :=
  (presentedSorts sig).any fun s =>
    Builtin.domainName? sig s == some Builtin.integers.hook

def supports (x : Request) : Bool :=
  decide (active x.signature = true ∧ P1.refusal x = none ∧ declarationShape x.signature = true ∧
    GeneratedModel.staticRules x.signature = true ∧
    (x.signature.axioms.all fun f => !asserted f) = true)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.IntegerModel

namespace KoreLean.MixedModel

def active (sig : Signature) : Bool :=
  IntegerModel.active sig && (IntegerModel.presentedSorts sig).any fun s =>
    Builtin.domainName? sig s == some Builtin.booleans.hook

def supports (x : Request) : Bool :=
  decide (active x.signature = true ∧ P1.refusal x = none ∧ declarationShape x.signature = true ∧
    GeneratedModel.staticRules x.signature = true ∧
    (x.signature.axioms.all fun f => !asserted f) = true)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.MixedModel

namespace KoreLean.BooleanModel

def supports (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ shape x.signature = true ∧
    GeneratedModel.staticRules x.signature = true)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.BooleanModel

namespace KoreLean.PacketModel

def supports (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ unopposed x.signature = true ∧
    shape x.signature = true ∧ seeds x.signature = true ∧
    GeneratedModel.staticRules x.signature = true)

/-- A failed profile or seed check makes no claim about model existence. -/
def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.PacketModel
