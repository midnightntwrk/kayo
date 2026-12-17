import KoreLean.Proofs.Integer.Scalar
import KoreLean.Proofs.Integer.Bits
import KoreLean.Proofs.Primitive.Runtime

namespace KoreLean.IntegerModel

open Builtin

variable {sig : Signature} {R : Steps} {c : Choice} {other : Other}

private theorem output (v z : Int) :
    v = z ↔ ∃ y : Int, some v = some y ∧ y = z := by
  constructor
  · exact fun eq => ⟨v,rfl,eq⟩
  · rintro ⟨y,eq,value⟩
    exact (Option.some.inj eq).trans value

private theorem unaryRule (a : Declarations sig) (op : Text.Rule Arithmetic.unary integers)
    (value : ∀ u result, op.graph c u result → result = some (evaluate op.key [u.1])) :
    op.Law sig c (algebra other sig R) := by
  intro h ts t named _ out u xs args result ok z
  obtain ⟨_,_,left,_,_,_,ex,_,empty⟩ := args
  rw [ex,empty,canonical left,canonical out,value u result ok]
  change call other sig h [u.1] = z ↔
    ∃ y : Int, some (evaluate op.key [u.1]) = some y ∧ y = z
  rw [call,a.named named]
  exact output _ _

private theorem binaryRule (a : Declarations sig) (op : Text.Rule Arithmetic.pair integers)
    (value : ∀ u result, op.graph c u result → result = some (evaluate op.key [u.1,u.2.1])) :
    op.Law sig c (algebra other sig R) := by
  intro h ts t named _ out u xs args result ok z
  obtain ⟨_,_,left,_,_,_,ex,_,_,right,_,_,_,ey,_,empty⟩ := args
  rw [ex,ey,empty,canonical left,canonical right,canonical out,value u result ok]
  change call other sig h [u.1,u.2.1] = z ↔
    ∃ y : Int, some (evaluate op.key [u.1,u.2.1]) = some y ∧ y = z
  rw [call,a.named named]
  exact output _ _

private theorem inactive (a : Declarations sig) {p : Literal.Profile} {d : Domain}
    (op : Text.Rule p d) (missing : op.key ∉ Primitive.Kind.integer.keys) :
    op.Law sig c (algebra other sig R) :=
  fun _ _ _ named => False.elim (missing (a.supported named))

theorem arithmetic (a : Declarations sig) : Arithmetic.Laws sig c (algebra other sig R) where
  index := a.index
  ints := ints
  bools := a.noDomain _ booleans (by decide)
  andThen := inactive a Arithmetic.andThenOp.rule (by decide)
  orElse := inactive a Arithmetic.orElseOp.rule (by decide)
  minimum := binaryRule a Arithmetic.minOp.rule (fun _ _ ok => ok)
  maximum := binaryRule a Arithmetic.maxOp.rule (fun _ _ ok => ok)
  absolute := unaryRule a Arithmetic.absOp.rule (fun _ _ ok => ok)
  complement := unaryRule a Arithmetic.invert (fun _ _ ok => Arithmetic.invert_unique ok)
  bits := by
    intro op
    apply binaryRule a op.rule
    intro u result ok
    have same : evaluate op.rule.key [u.1,u.2.1] = op.eval u.1 u.2.1 := by
      cases op <;> rfl
    rw [same]
    exact Arithmetic.Bits.unique (op := op) ok
  shifts := fun op => inactive a op.rule (by cases op <;> decide)
  slices := fun op => inactive a op.rule (by cases op <;> decide)
  logarithm := inactive a Arithmetic.logRule (by decide)
  pow := inactive a Arithmetic.power (by decide)
  powMod := inactive a Arithmetic.powerMod (by decide)

theorem runtime (a : Declarations sig) : Backend.runtime.hooks sig c (algebra other sig R) :=
  Primitive.Scalar.runtime (kind := .integer) ⟨a,scalar a⟩ (equality a) (arithmetic a)

end KoreLean.IntegerModel
