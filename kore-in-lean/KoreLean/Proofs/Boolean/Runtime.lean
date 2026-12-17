import KoreLean.Proofs.Boolean.Operations
import KoreLean.Proofs.Primitive.Runtime

namespace KoreLean.BooleanModel.Declarations

variable {sig : Signature} {R : Steps} {c : Choice} {D : Dispatch}

/-- The declaration profile and Boolean graphs suffice for the
    complete hook theory, for every choice of transitions. -/
theorem runtimeWith (a : Declarations sig) : Backend.runtime.hooks sig c (algebraWith D sig R) :=
  Primitive.Scalar.runtime (kind := .boolean) ⟨a.primitive,a.scalar⟩ a.equality a.arithmetic

theorem runtime (a : Declarations sig) : Backend.runtime.hooks sig c (algebra sig R) :=
  a.runtimeWith (D := .standard) (R := R)

end KoreLean.BooleanModel.Declarations
