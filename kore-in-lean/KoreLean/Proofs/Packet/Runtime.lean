import KoreLean.Proofs.Packet.Substitution
import KoreLean.Proofs.Packet.Bytes
import KoreLean.Proofs.Packet.Algebra

namespace KoreLean.PacketModel

theorem scalars {sig : Signature} {R : Steps} (a : Profile sig) :
    Scalars sig (algebra sig R) :=
  ⟨a, ints (R := R) a, bools (R := R) a, texts (R := R) a⟩

namespace Scalars

open Builtin

variable {sig : Signature} {c : Choice} {M : Model}

theorem reader (a : Scalars sig M) : Collections.Reader.standard.spec sig c M :=
  let inj := injections_of_clear a.profile.clear M
  ⟨trivial, ⟨a.ints, inj⟩, ⟨a.bools, inj⟩, a.texts, inj⟩

theorem noRoles (a : Scalars sig M) {k : Collections.Kind} {r : Collections.Roles}
    (known : Collections.Known sig k r) : False :=
  a.profile.absent known.domain (by cases k <;> decide)

theorem collections (a : Scalars sig M) : Collections.Laws sig c M where
  index := a.profile.index
  ints := a.ints
  bools := a.bools
  singletonImage := fun _ known => False.elim (a.profile.absent known (by decide))
  library := fun _ _ known => False.elim (a.noRoles known)

theorem ranges (a : Scalars sig M) (s : KSort) : RangeMap.Laws sig s c M where
  index := a.profile.index
  ints := a.ints
  bools := a.bools
  injections := injections_of_clear a.profile.clear M
  library := fun _ known => False.elim (a.profile.absent known.domain (by decide))
  declaredBinding := fun _ known => False.elim (a.profile.absent known (by decide))

theorem more (a : Scalars sig M) : Collections.More.Laws sig c M where
  basic := a.collections
  map :=
    { found := fun _ g => False.elim (a.noRoles g.known)
      fallback := fun _ g => False.elim (a.noRoles g.known)
      remove := fun _ g => False.elim (a.noRoles g.known)
      update := fun _ g => False.elim (a.noRoles g.known)
      keys := fun _ g => False.elim (a.noRoles g.known) }
  merge := fun _ _ g => False.elim (a.noRoles g.known)
  inclusion := fun _ _ g => False.elim (a.noRoles g.known)

theorem sequence (a : Scalars sig M) : Collections.Sequence.Laws sig c M where
  basic := a.collections
  transforms :=
    { dedup := fun _ g => False.elim (a.noRoles g.known)
      push := fun _ g => False.elim (a.noRoles g.known) }
  ranges :=
    { make := fun _ g => False.elim (a.noRoles g.known)
      range := fun _ g => False.elim (a.noRoles g.known) }
  writes :=
    { getWord := fun _ g => False.elim (a.noRoles g.known)
      updateWord := fun _ g => False.elim (a.noRoles g.known)
      update := fun _ g => False.elim (a.noRoles g.known)
      updateAll := fun _ g => False.elim (a.noRoles g.known)
      fill := fun _ g => False.elim (a.noRoles g.known) }

theorem order (a : Scalars sig M) : Collections.Order.Laws sig c M where
  basic := a.collections
  listing := fun _ _ g => False.elim (a.noRoles g.known)
  selection := fun _ =>
    { present := fun _ g => False.elim (a.noRoles g.known)
      empty := fun _ g => False.elim (a.noRoles g.known) }

theorem plugin (a : Scalars sig M) : defaultPlugin.spec sig c M :=
  ⟨a.basic,a.bytes,⟨a.collections,a.reader (c := c)⟩,⟨a.ranges _,a.reader (c := c)⟩,
    a.mint,a.float,a.tokens,a.text,
      ⟨a.profile.index, Substitution.Laws.absent (fun _ dom => a.profile.absent dom (by decide))⟩,
      a.float, TokenConversions.Laws.absent (fun d _ _ => a.profile.noNamed d)⟩

theorem buffer (a : Scalars sig M) : Buffer.Laws sig M where
  index := a.profile.index
  texts := a.texts
  values := fun _ _ dom => False.elim (a.profile.absent dom (by decide))

theorem lists (a : Scalars sig M) : Rulings.ListLaw sig M :=
  fun _ list => False.elim (a.profile.absent list (by decide))

theorem json (a : Scalars sig M) : Json.Laws sig c M where
  index := a.profile.index
  texts := a.texts
  parse := fun _ _ named => False.elim (a.profile.noNamed named)
  print := fun _ _ named => False.elim (a.profile.noNamed named)

theorem runtime (a : Scalars sig M) : Backend.runtime.hooks sig c M := by
  have cli : Backend.cli.hooks sig c M :=
    ⟨⟨a.plugin, a.equality⟩, a.arithmetic⟩
  have all : Backend.collections.hooks sig c M :=
    ⟨cli,a.more,a.sequence,a.order⟩
  exact ⟨⟨⟨⟨⟨⟨all,⟨a.words,a.byteOperations⟩⟩,a.radix⟩,a.wordBytes⟩,a.buffer⟩,a.lists⟩,a.json,
    World.Laws.absent (fun d _ => a.profile.noNamed d),
    fun _ _ _ d _ _ => False.elim (a.profile.noNamed d),
    fun _ _ d => False.elim (a.profile.noNamed d)⟩

end Scalars
end KoreLean.PacketModel
