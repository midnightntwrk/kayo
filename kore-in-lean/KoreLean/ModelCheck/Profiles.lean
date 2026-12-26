import KoreLean.ModelCheck.Packet
import KoreLean.Proofs.Primitive.Profile
import KoreLean.Builtins.Collections.Operations

namespace KoreLean.IntegerModel

abbrev declarationShape := Primitive.declarationShape .integer

def presentedSorts (sig : Signature) : List KSort :=
  sig.sentences.filterMap fun
    | .sortDecl d => some (.app d.name [])
    | _ => none

def active (sig : Signature) : Bool :=
  (presentedSorts sig).any fun s =>
    Builtin.domainName? sig s == some Builtin.integers.hook

def supportsWith (c : ModelCheck.Checks) : Bool :=
  decide (active c.signature.get = true ∧ c.refusal.get = none ∧
    declarationShape c.signature.get = true ∧ c.staticRules.get = true ∧
    (c.signature.get.axioms.all fun f => !asserted f) = true)

def supports (x : Request) : Bool :=
  supportsWith (.ofRequest x)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.IntegerModel

namespace KoreLean.MixedModel

abbrev declarationShape := Primitive.declarationShape .mixed

open Builtin

def safeBranch (d : SymbolDecl) : Bool :=
  match d.args with
  | [_,l,r] => decide (l = d.result ∧ r = d.result)
  | _ => true

def conditionalSafe (sig : Signature) (rs : Readings) : Bool :=
  rs.any (fun kv => kv.1 == Collections.declaredSort.key &&
    kv.2 != "hook-carries" && kv.2 != "dedup") ||
  sig.declarations.all fun d => hookName? d.attrs != some "KEQUAL.ite" || safeBranch d

def active (sig : Signature) : Bool :=
  IntegerModel.active sig && (IntegerModel.presentedSorts sig).any fun s =>
    Builtin.domainName? sig s == some Builtin.booleans.hook

def supportsWith (c : ModelCheck.Checks) : Bool :=
  decide (active c.signature.get = true ∧ c.refusal.get = none ∧
    declarationShape c.signature.get = true ∧ c.staticRules.get = true ∧
    (c.signature.get.axioms.all fun f => !asserted f) = true)

def supports (x : Request) : Bool :=
  supportsWith (.ofRequest x)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.MixedModel

namespace KoreLean.BooleanModel

/-- Every sort in this model has a two-element carrier. Ordinary
    unmarked sorts may coexist with the Boolean sorts. -/
abbrev declarationShape := Primitive.declarationShape .boolean

/-- The decision procedure also checks that the text demands no
    assertions. Clients proving them separately can use Declarations. -/
def shape (sig : Signature) : Bool :=
  declarationShape sig && sig.axioms.all fun f => !asserted f

def supportsWith (c : ModelCheck.Checks) : Bool :=
  decide (c.refusal.get = none ∧ shape c.signature.get = true ∧
    c.staticRules.get = true)

def supports (x : Request) : Bool :=
  supportsWith (.ofRequest x)

def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.BooleanModel

namespace KoreLean.PacketModel

def supportsWith (c : ModelCheck.Checks) : Bool :=
  decide (c.refusal.get = none ∧ c.clear.get = true ∧
    shape c.signature.get = true ∧ seeds c.signature.get = true ∧
    c.staticRules.get = true)

def supports (x : Request) : Bool :=
  supportsWith (.ofRequest x)

/-- A failed profile or seed check makes no claim about model existence. -/
def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

end KoreLean.PacketModel
