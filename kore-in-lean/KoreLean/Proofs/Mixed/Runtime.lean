import KoreLean.Proofs.Mixed.Scalar
import KoreLean.Proofs.Integer.Bits
import KoreLean.Proofs.Primitive.Runtime

namespace KoreLean.MixedModel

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
  intro h ts t source domain out u xs args result ok z
  obtain ⟨_,_,left,_,_,first,ex,_,empty⟩ := args
  rw [ex,empty,int_canonical first left,int_canonical domain out,value u result ok]
  change call other sig h [u.1] = z ↔
    ∃ y : Int, some (evaluate op.key [u.1]) = some y ∧ y = z
  rw [named a source (xs := [u.1]) rfl (int_sorted domain _)]
  exact output _ _

private theorem binaryRule (a : Declarations sig) (op : Text.Rule Arithmetic.pair integers)
    (value : ∀ u result, op.graph c u result → result = some (evaluate op.key [u.1,u.2.1])) :
    op.Law sig c (algebra other sig R) := by
  intro h ts t source domain out u xs args result ok z
  obtain ⟨_,_,left,_,_,first,ex,_,_,right,_,_,second,ey,_,empty⟩ := args
  rw [ex,ey,empty,int_canonical first left,int_canonical second right,int_canonical domain out,value u result ok]
  change call other sig h [u.1,u.2.1] = z ↔
    ∃ y : Int, some (evaluate op.key [u.1,u.2.1]) = some y ∧ y = z
  rw [named a source (xs := [u.1,u.2.1]) rfl (int_sorted domain _)]
  exact output _ _

private theorem booleanRule (a : Declarations sig)
    (op : Arithmetic.Total Arithmetic.twoBools booleans)
    (value : ∀ u : Arithmetic.twoBools.Args, evaluate op.key [bit u.1,bit u.2.1] = bit (op.val u)) :
    op.rule.Law sig c (algebra other sig R) := by
  intro h ts t source domain out u xs args result ok z
  obtain ⟨_,_,left,_,_,first,ex,_,_,right,_,_,second,ey,_,empty⟩ := args
  change result = some (op.val u) at ok
  rw [ex,ey,empty,bool_canonical first left,bool_canonical second right,bool_canonical domain out,ok]
  change call other sig h [bit u.1,bit u.2.1] = z ↔
    ∃ y : Bool, some (op.val u) = some y ∧ bit y = z
  rw [named a source (value u) (bit_sorted domain _)]
  constructor
  · exact fun eq => ⟨_,rfl,eq⟩
  · rintro ⟨y,eq,value⟩
    rw [Option.some.inj eq]
    exact value

private theorem inactive (a : Declarations sig) {p : Literal.Profile} {d : Domain}
    (op : Text.Rule p d) (missing : op.key ∉ Primitive.Kind.mixed.keys) :
    op.Law sig c (algebra other sig R) :=
  fun _ _ _ named => False.elim (missing (a.supported named))

theorem arithmetic (a : Declarations sig) : Arithmetic.Laws sig c (algebra other sig R) where
  index := a.index
  ints := ints
  bools := bools
  andThen := booleanRule a Arithmetic.andThenOp (by
    rintro ⟨x,y,u⟩
    cases x <;> cases y <;> rfl)
  orElse := booleanRule a Arithmetic.orElseOp (by
    rintro ⟨x,y,u⟩
    cases x <;> cases y <;> rfl)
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
  Primitive.Scalar.runtime (kind := .mixed) ⟨a,scalar a⟩ (equality a) (arithmetic a)

end KoreLean.MixedModel
