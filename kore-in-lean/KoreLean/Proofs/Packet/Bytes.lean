import KoreLean.Proofs.Packet.Scalar

namespace KoreLean.PacketModel.Scalars
open Builtin

variable {sig : Signature} {M : Model} {c : Choice}

theorem bytes (a : Scalars sig M) : Bytes.Laws sig M where
  index := a.profile.index
  byteValues := a.byteValues
  ints := a.ints
  empty := a.literal _
  length := a.literal _
  reverse := a.literal _
  concat := a.literal _
  get := a.literal _
  update := a.literal _
  substr := a.literal _

theorem words (a : Scalars sig M) : Octets.WordLaws sig c M where
  index := a.profile.index
  bytes := a.byteValues
  ints := a.ints
  put := fun _ _ _ _ _ named => False.elim (a.profile.noNamed named)
  read := fun _ _ _ _ _ named => False.elim (a.profile.noNamed named)

theorem byteOperations (a : Scalars sig M) : Octets.Laws sig c M where
  index := a.profile.index
  bytes := a.byteValues
  ints := a.ints
  texts := a.texts
  stringOfBytes := a.rule _
  bytesOfString := a.rule _
  hexadecimal := a.rule _
  padding := fun side => a.rule (Octets.pad side)
  replaceAt := a.rule _
  extensions := fun _ => a.rule _

theorem mint (a : Scalars sig M) : MInt.Laws sig c M where
  index := a.profile.index
  ints := a.ints
  bools := a.bools
  bound := MInt.LiteralBound.absent (by
    intro _ _ hit key
    have listed := (a.profile.sort hit).1
    rw [key] at listed
    exact (by decide : some "MINT.MInt" ∉ marks) listed)
  instances := fun _ _ width => False.elim (a.profile.noWidth width)

theorem wordBytes (a : Scalars sig M) : WordBytes.Laws sig c M where
  basic := a.mint
  bytes := a.byteValues
  convert := fun _ _ width => False.elim (a.profile.noWidth width)
  length := fun _ _ width => False.elim (a.profile.noWidth width)
  get := fun _ _ width => False.elim (a.profile.noWidth width)
  missing := fun _ _ width => False.elim (a.profile.noWidth width)
  edit := fun _ _ _ width => False.elim (a.profile.noWidth width)
  replace := fun _ _ width => False.elim (a.profile.noWidth width)

end KoreLean.PacketModel.Scalars
