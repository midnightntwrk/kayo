import KoreLean.Proofs.Plugin
import KoreLean.Builtins.Equality.Prepare
import KoreLean.Builtins.Collections.More
import KoreLean.Builtins.Collections.Sequence
import KoreLean.Builtins.Collections.Order
import KoreLean.Builtins.Collections.Meet
import KoreLean.Builtins.Equality.Deep
import KoreLean.Builtins.Collections.Cells

namespace KoreLean.Backend
open Builtin

def collectionPlugin (cache : Equality.Cache) : Plugin :=
  let base := defaultPlugin.combine (Equality.extension cache)
  let reader := Equality.reader cache
  (base.combine arithmeticPlugin).combine
    ((Collections.More.plugin reader).combine
      ((Collections.Sequence.plugin reader).combine
        ((Collections.Order.plugin reader).combine
          ((Collections.Meet.plugin reader).combine
            ((Equality.Deep.plugin cache).combine (Collections.Cells.plugin cache))))))

/-- The same head index supplies comparisons to every collection reader
    and to KEQUAL. Only the library graph assumptions change. -/
def collections : Backend where
  hooks := fun sig c M =>
    cli.hooks sig c M ∧ Collections.More.Laws sig c M ∧ Collections.Sequence.Laws sig c M ∧
      Collections.Order.Laws sig c M
  compile := fun x =>
    let cache := Equality.prepare x.signature x.readings
    collectionPlugin cache

def cache (x : Request) := Equality.prepare x.signature x.readings

theorem collections_compile (x : Request) :
    collections.compile x = (cli.compile x).combine
      ((Collections.More.plugin (Equality.reader (cache x))).combine
        ((Collections.Sequence.plugin (Equality.reader (cache x))).combine
          ((Collections.Order.plugin (Equality.reader (cache x))).combine
            ((Collections.Meet.plugin (Equality.reader (cache x))).combine
              ((Equality.Deep.plugin (cache x)).combine (Collections.Cells.plugin (cache x))))))) := by
  change collectionPlugin (cache x) = _
  unfold collectionPlugin cache cli indexed extend
  rw [Equality.prepare_eq x defaultHost]

theorem reader_laws {x : Request} {std : Standard} {w : Frame}
    (valid : P1.Answerable x) (hw : w.Realizes std x)
    (laws : cli.hooks x.signature w.choice w.M) :
    (Equality.reader (cache x)).spec x.signature w.choice w.M := by
  have indexedLaws : indexed.hooks x.signature w.choice w.M := laws.1
  have full := indexed_sound.spec valid hw indexedLaws
  exact full.2.2.2

theorem casts {x : Request} {std : Standard} {w : Frame} (hw : w.Realizes std x) :
    w.M.InjectionLaws x.signature := by
  have laws := hw.2.2.2.text.injections
  rw [hw.2.1] at laws
  exact laws

theorem collections_sound : collections.Sound where
  plugin := by
    intro x
    rw [collections_compile]
    exact Plugin.combine_sound (cli_sound.plugin x)
      (Plugin.combine_sound (Collections.More.plugin_sound (Equality.reader_sound (cache x)))
        (Plugin.combine_sound (Collections.Sequence.plugin_sound (Equality.reader_sound (cache x)))
          (Plugin.combine_sound (Collections.Order.plugin_sound (Equality.reader_sound (cache x)))
            (Plugin.combine_sound (Collections.Meet.plugin_sound (Equality.reader_sound (cache x)))
              (Plugin.combine_sound (Equality.Deep.plugin_sound (cache x))
                (Collections.Cells.plugin_sound (cache x)))))))
  spec := fun valid hw h =>
    ⟨cli_sound.spec valid hw h.1, ⟨h.2.1, reader_laws valid hw h.1⟩,
      ⟨h.2.2.1, reader_laws valid hw h.1⟩, ⟨h.2.2.2, reader_laws valid hw h.1⟩,
      ⟨h.2.1.basic, reader_laws valid hw h.1⟩,
      ⟨⟨reader_laws valid hw h.1, h.1.1.2⟩, h.2.1.basic, casts hw⟩,
      h.2.1.basic, reader_laws valid hw h.1⟩
  vars := fun h => cli_sound.vars h.1
  hookless := fun h => cli_sound.hookless h.1
  words := fun h => cli_sound.words h.1
  floats := fun h => cli_sound.floats h.1
  tokens := fun h => cli_sound.tokens h.1

end KoreLean.Backend
