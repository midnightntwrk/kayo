import KoreLean.Proofs.Primitive.Profile
import KoreLean.Builtins.Octets
import KoreLean.Builtins.Radix
import KoreLean.Builtins.WordBytes

namespace KoreLean.Builtin.BinaryFloat

/-- Conversions can start with an integer. The result of any such
    operation is a float. Predicates have a float operand. -/
def NeedsFloat : List Data → Data → Prop
  | .fp _ :: _, _ => True
  | .spread _ :: _, _ => True
  | _, .fp _ => True
  | _, .spread _ => True
  | _, _ => False

theorem Graph.needsFloat {c : Choice} {key : String} {xs : List Data} {d : Data}
    (g : Graph c key xs d) : NeedsFloat xs d := by
  cases g with
  | special h => cases h <;> exact True.intro
  | conversionOf h => cases h <;> exact True.intro
  | unnamed _ => rcases xs with _ | ⟨x, _⟩ <;> (try cases x) <;> exact True.intro
  | _ => exact True.intro

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Primitive

open Builtin

/-- Once the primitive graph laws have been established, the remaining
    domains impose no operations on this signature. -/
structure Scalar (kind : Kind) (sig : Signature) (M : Model) : Prop where
  decl : Declarations kind sig
  laws : ScalarLaws sig M

namespace Scalar

variable {kind : Kind} {sig : Signature} {M : Model} {c : Choice}

theorem byteValues (a : Scalar kind sig M) : Interprets Bytes.domain sig M :=
  a.decl.noDomain M Bytes.domain (by cases kind <;> decide)

theorem literal (a : Scalar kind sig M) {p : Literal.Profile} {d : Domain}
    (op : Literal.Spec p d) (other : op.key ∉ kind.keys) :
    op.Law sig M :=
  fun _ _ decl hook => False.elim (other (a.decl.listed decl hook))

theorem rule (a : Scalar kind sig M) {p : Literal.Profile} {d : Domain}
    (op : Text.Rule p d) (other : op.key ∉ kind.keys) : op.Law sig c M :=
  fun _ _ _ named => False.elim (other (a.decl.supported named))

theorem bytes (a : Scalar kind sig M) : Bytes.Laws sig M where
  index := a.laws.index
  byteValues := a.byteValues
  ints := a.laws.ints
  empty := a.literal Bytes.emptySpec (by cases kind <;> decide)
  length := a.literal Bytes.lengthSpec (by cases kind <;> decide)
  reverse := a.literal Bytes.reverseSpec (by cases kind <;> decide)
  concat := a.literal Bytes.concatSpec (by cases kind <;> decide)
  get := a.literal Bytes.getSpec (by cases kind <;> decide)
  update := a.literal Bytes.updateSpec (by cases kind <;> decide)
  substr := a.literal Bytes.substrSpec (by cases kind <;> decide)

theorem words (a : Scalar kind sig M) : Octets.WordLaws sig c M where
  index := a.laws.index
  bytes := a.byteValues
  ints := a.laws.ints
  put := fun _ _ _ _ _ _ out => False.elim (a.decl.absent out (by cases kind <;> decide))
  read := fun _ _ _ _ _ _ _ arg => False.elim (a.decl.absent arg (by cases kind <;> decide))

theorem byteOperations (a : Scalar kind sig M) : Octets.Laws sig c M where
  index := a.laws.index
  bytes := a.byteValues
  ints := a.laws.ints
  texts := a.laws.texts
  stringOfBytes := a.rule Octets.byteString (by cases kind <;> decide)
  bytesOfString := a.rule Octets.stringBytes (by cases kind <;> decide)
  hexadecimal := a.rule Octets.hex (by cases kind <;> decide)
  padding := fun side => a.rule (Octets.pad side) (by cases side <;> cases kind <;> decide)
  replaceAt := a.rule Octets.replace (by cases kind <;> decide)
  extensions := fun op => a.rule op.shaped.rule (by cases op <;> cases kind <;> decide)

theorem mint (a : Scalar kind sig M) : MInt.Laws sig c M where
  index := a.laws.index
  ints := a.laws.ints
  bools := a.laws.bools
  bound := MInt.LiteralBound.absent (by
    intro _ _ hit key
    have listed := (a.decl.sort hit).1
    rw [key] at listed
    exact (by cases kind <;> decide : some "MINT.MInt" ∉ kind.marks) listed)
  instances := fun _ _ width => False.elim (a.decl.noWidth width)

theorem wordBytes (a : Scalar kind sig M) : WordBytes.Laws sig c M where
  basic := a.mint
  bytes := a.byteValues
  convert := fun _ _ width => False.elim (a.decl.noWidth width)
  length := fun _ _ width => False.elim (a.decl.noWidth width)
  get := fun _ _ width => False.elim (a.decl.noWidth width)
  missing := fun _ _ width => False.elim (a.decl.noWidth width)
  edit := fun _ _ _ width => False.elim (a.decl.noWidth width)
  replace := fun _ _ width => False.elim (a.decl.noWidth width)

theorem float (a : Scalar kind sig M) : BinaryFloat.Laws sig c M := by
  let r : BinaryFloat.Interpretation sig c M :=
    ⟨fun _ _ _ => False, fun _ _ hook => False.elim (a.decl.absent hook (by cases kind <;> decide)),
      a.laws.ints, a.laws.bools, a.laws.texts, fun _ _ _ => False,
      fun _ _ hook => False.elim (a.decl.absent hook (by cases kind <;> decide)),
      fun _ _ hook => False.elim (a.decl.absent hook (by cases kind <;> decide))⟩
  refine ⟨a.laws.index,r,?_⟩
  intro _ _ _ _ _ _ result graph _ args _ out
  have need := graph.needsFloat
  cases result with
  | fp | spread =>
    rw [BinaryFloat.Interpretation.rep] at out
    exact False.elim (a.decl.absent out.1 (by cases kind <;> decide))
  | int | bool | text =>
    cases args with
    | nil => exact False.elim need
    | @cons _ x _ _ _ _ head _ =>
      cases x with
      | bool | int | text => exact False.elim need
      | fp | spread =>
        rw [BinaryFloat.Interpretation.rep] at head
        exact False.elim (a.decl.absent head.1 (by cases kind <;> decide))

theorem tokens (a : Scalar kind sig M) : Text.TokenLaws sig c M :=
  Text.TokenLaws.of_absent a.laws.index a.laws.texts a.byteValues a.decl.noToken

theorem text (a : Scalar kind sig M) : Text.Laws sig c M where
  index := a.laws.index
  texts := a.laws.texts
  ints := a.laws.ints
  bools := a.laws.bools
  length := a.rule Text.lengthRule (by cases kind <;> decide)
  find := a.rule Text.findRule (by cases kind <;> decide)
  ord := a.rule Text.ordRule (by cases kind <;> decide)
  chr := a.rule Text.chrRule (by cases kind <;> decide)
  slice := a.rule Text.sliceRule (by cases kind <;> decide)
  compare := fun op => a.rule (Text.compareRule op) (by cases op <;> cases kind <;> decide)
  toInt := a.rule Text.stringIntRule (by cases kind <;> decide)
  ofInt := a.rule Text.intStringRule (by cases kind <;> decide)
  extensions := fun op => a.rule op.shaped.rule (by cases op <;> cases kind <;> decide)

theorem radix (a : Scalar kind sig M) : Radix.Laws sig c M where
  index := a.laws.index
  ints := a.laws.ints
  texts := a.laws.texts
  stringBase := a.rule Radix.readRule (by cases kind <;> decide)
  baseString := a.rule Radix.writeRule (by cases kind <;> decide)

end Scalar
end KoreLean.Primitive
