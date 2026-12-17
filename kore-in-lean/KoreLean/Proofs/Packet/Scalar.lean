import KoreLean.Proofs.Packet.Profile
import KoreLean.Backend.Runtime

/-! Runtime obligations for signatures with scalar leaves and no
    hooked operations. These lemmas work for any model implementing
    the three scalar carriers, independently of the free algebra. -/
namespace KoreLean.PacketModel
open Builtin

structure Scalars (sig : Signature) (M : Model) : Prop where
  profile : Profile sig
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  texts : Interprets strings sig M

namespace Scalars

variable {sig : Signature} {M : Model} {c : Choice}

theorem binary (a : Scalars sig M) {d e f : Domain} (op : BinarySpec d e f) :
    op.Law sig M :=
  fun _ _ decl hook => False.elim (a.profile.noHook decl hook)

theorem literal (a : Scalars sig M) {p : Literal.Profile} {d : Domain} (op : Literal.Spec p d) :
    op.Law sig M :=
  fun _ _ decl hook => False.elim (a.profile.noHook decl hook)

theorem rule (a : Scalars sig M) {p : Literal.Profile} {d : Domain} (op : Text.Rule p d) :
    op.Law sig c M :=
  fun _ _ _ named => False.elim (a.profile.noNamed named)

theorem basic (a : Scalars sig M) : ScalarLaws sig M where
  index := a.profile.index
  ints := a.ints
  bools := a.bools
  texts := a.texts
  arithmetic := fun op _ => a.binary op
  division := fun op => a.binary op.spec
  comparisons := fun op _ => a.binary op
  logical := fun op _ => a.binary op
  concat := a.binary _
  textEq := a.binary _
  negate := fun _ _ decl hook => False.elim (a.profile.noHook decl hook)

theorem equality (a : Scalars sig M) : Equality.Operations sig M where
  equality := fun _ _ _ named => False.elim (a.profile.noNamed named)
  branch := fun _ _ _ named => False.elim (a.profile.noNamed named)

theorem float (a : Scalars sig M) : BinaryFloat.Laws sig c M := by
  let r : BinaryFloat.Interpretation sig c M :=
    ⟨fun _ _ _ => False,
      fun _ _ hook => False.elim (a.profile.absent hook (by decide)), a.ints, a.bools, a.texts,
      fun _ _ _ => False,
      fun _ _ hook => False.elim (a.profile.absent hook (by decide)),
      fun _ _ hook => False.elim (a.profile.absent hook (by decide))⟩
  exact ⟨a.profile.index, r, fun _ _ _ _ named => False.elim (a.profile.noNamed named)⟩

theorem arithmetic (a : Scalars sig M) : Arithmetic.Laws sig c M where
  index := a.profile.index
  ints := a.ints
  bools := a.bools
  andThen := a.rule _
  orElse := a.rule _
  minimum := a.rule _
  maximum := a.rule _
  absolute := a.rule _
  complement := a.rule _
  bits := fun op => a.rule op.rule
  shifts := fun op => a.rule op.rule
  slices := fun op => a.rule op.rule
  logarithm := a.rule _
  pow := a.rule _
  powMod := a.rule _

theorem byteValues (a : Scalars sig M) : Interprets Bytes.domain sig M :=
  fun _ _ hook => False.elim (a.profile.absent hook (by decide))

theorem tokens (a : Scalars sig M) : Text.TokenLaws sig c M :=
  Text.TokenLaws.of_absent a.profile.index a.texts a.byteValues a.profile.noToken

theorem text (a : Scalars sig M) : Text.Laws sig c M where
  index := a.profile.index
  texts := a.texts
  ints := a.ints
  bools := a.bools
  length := a.rule _
  find := a.rule _
  ord := a.rule _
  chr := a.rule _
  slice := a.rule _
  compare := fun op => a.rule (Text.compareRule op)
  toInt := a.rule _
  ofInt := a.rule _
  extensions := fun _ => a.rule _

theorem radix (a : Scalars sig M) : Radix.Laws sig c M where
  index := a.profile.index
  ints := a.ints
  texts := a.texts
  stringBase := a.rule _
  baseString := a.rule _

end Scalars
end KoreLean.PacketModel
