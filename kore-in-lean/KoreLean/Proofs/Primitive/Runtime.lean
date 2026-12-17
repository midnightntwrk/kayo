import KoreLean.Proofs.Primitive.Domains
import KoreLean.Backend.Runtime

namespace KoreLean.Primitive.Scalar

open Builtin

variable {sig : Signature} {kind : Kind} {c : Choice} {M : Model}

theorem reader (a : Scalar kind sig M) : Collections.Reader.standard.spec sig c M :=
  ⟨trivial,⟨a.laws.ints,a.decl.injections _⟩,⟨a.laws.bools,a.decl.injections _⟩,a.laws.texts,a.decl.injections _⟩

theorem noRoles (a : Scalar kind sig M) {k : Collections.Kind} {r : Collections.Roles}
    (known : Collections.Known sig k r) : False :=
  a.decl.absent known.domain (by cases k <;> cases kind <;> decide)

theorem collections (a : Scalar kind sig M) : Collections.Laws sig c M where
  index := a.laws.index
  ints := a.laws.ints
  bools := a.laws.bools
  singletonImage := fun _ known => False.elim (a.decl.absent known (by cases kind <;> decide))
  library := fun _ _ known => False.elim (a.noRoles known)

theorem ranges (a : Scalar kind sig M) (s : KSort) : RangeMap.Laws sig s c M where
  index := a.laws.index
  ints := a.laws.ints
  bools := a.laws.bools
  injections := a.decl.injections _
  library := fun _ known => False.elim (a.decl.absent known.domain (by cases kind <;> decide))
  declaredBinding := fun _ known => False.elim (a.decl.absent known (by cases kind <;> decide))

theorem more (a : Scalar kind sig M) : Collections.More.Laws sig c M where
  basic := a.collections
  map :=
    { found := fun _ g => False.elim (a.noRoles g.known)
      fallback := fun _ g => False.elim (a.noRoles g.known)
      remove := fun _ g => False.elim (a.noRoles g.known)
      update := fun _ g => False.elim (a.noRoles g.known)
      keys := fun _ g => False.elim (a.noRoles g.known) }
  merge := fun _ _ g => False.elim (a.noRoles g.known)
  inclusion := fun _ _ g => False.elim (a.noRoles g.known)

theorem sequence (a : Scalar kind sig M) : Collections.Sequence.Laws sig c M where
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

theorem order (a : Scalar kind sig M) : Collections.Order.Laws sig c M where
  basic := a.collections
  listing := fun _ _ g => False.elim (a.noRoles g.known)
  selection := fun _ =>
    { present := fun _ g => False.elim (a.noRoles g.known)
      empty := fun _ g => False.elim (a.noRoles g.known) }

theorem plugin (a : Scalar kind sig M) : defaultPlugin.spec sig c M :=
  ⟨a.laws,a.bytes,⟨a.collections,a.reader (c := c)⟩,⟨a.ranges _,a.reader (c := c)⟩,
    a.mint,a.float,a.tokens,a.text,
      ⟨a.laws.index, Substitution.Laws.absent (fun _ dom => a.decl.absent dom (by cases kind <;> decide))⟩,
      a.float, TokenConversions.Laws.absent (fun d _ key =>
        (show ∀ k ∈ kind.keys, k ∉ ["STRING.string2token","STRING.string2float"] by
          cases kind <;> decide) _ (a.decl.supported d) key)⟩

theorem buffer (a : Scalar kind sig M) : Buffer.Laws sig M where
  index := a.laws.index
  texts := a.laws.texts
  values := fun _ _ dom => False.elim (a.decl.absent dom (by cases kind <;> decide))

theorem lists (a : Scalar kind sig M) : Rulings.ListLaw sig M :=
  fun _ list => False.elim (a.decl.absent list (by cases kind <;> decide))

theorem json (a : Scalar kind sig M) : Json.Laws sig c M where
  index := a.laws.index
  texts := a.laws.texts
  parse := fun _ _ _ dom => False.elim (a.decl.absent dom (by cases kind <;> decide))
  print := fun _ _ _ dom => False.elim (a.decl.absent dom (by cases kind <;> decide))

theorem runtime (a : Scalar kind sig M) (eq : Equality.Operations sig M)
    (arithmetic : Arithmetic.Laws sig c M) : Backend.runtime.hooks sig c M := by
  have cli : Backend.cli.hooks sig c M :=
    ⟨⟨a.plugin,eq⟩,arithmetic⟩
  have all : Backend.collections.hooks sig c M :=
    ⟨cli,a.more,a.sequence,a.order⟩
  exact ⟨⟨⟨⟨⟨⟨all,⟨a.words,a.byteOperations⟩⟩,a.radix⟩,a.wordBytes⟩,a.buffer⟩,a.lists⟩,a.json,
    World.Laws.absent (fun d key =>
      (show ∀ k ∈ kind.keys, k ∉ World.keys by cases kind <;> decide) _ (a.decl.supported d) key),
    fun _ _ _ _ _ dom => False.elim (a.decl.absent dom (by cases kind <;> decide)),
    fun _ _ _ _ _ dom => False.elim (a.decl.absent dom (by cases kind <;> decide))⟩

end KoreLean.Primitive.Scalar
