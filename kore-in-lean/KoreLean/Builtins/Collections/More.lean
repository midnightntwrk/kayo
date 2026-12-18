import KoreLean.Builtins.Collections.More.Cardinality
import KoreLean.Builtins.Collections.More.Map
import KoreLean.Builtins.Collections.More.Binary

namespace KoreLean.Builtin.Collections.More

/-- Additional collection graphs for the same item reader used by the
    basic plugin. Use the request-indexed equality reader to admit
    injected constructor values as keys. -/
structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  basic : Collections.Laws sig choice M
  map : MapLaws sig M
  merge : ∀ op : Merge, op.Law sig M
  inclusion : ∀ op : Inclusion, op.Law sig M
  /-- Existing witness profiles exclude either Set or the size operation. -/
  cardinality : Cardinality.Laws sig M := by
    intro s dom f t named
    first
    | exact False.elim (h.unnamed named (by decide))
    | exact False.elim (h.impossible dom)
    | exact False.elim (a.profile.absent dom (by decide))
    | exact False.elim (a.decl.absent dom (by cases kind <;> decide))

def mergeEntry (op : Merge) : Entry Laws :=
  ⟨op.hook, op.run, fun b laws => op.run_correct b (laws.merge op)⟩

def inclusionEntry (op : Inclusion) : Entry Laws :=
  ⟨op.hook, op.run, fun b laws => op.run_correct b (laws.inclusion op)⟩

def entries : List (Entry Laws) :=
  [⟨"SET.size", Cardinality.size, fun b laws => Cardinality.size_correct b laws.cardinality⟩,
   ⟨"MAP.lookupOrDefault", orDefault, fun b laws => orDefault_correct b laws.map⟩,
   ⟨"MAP.remove", remove, fun b laws => remove_correct b laws.map⟩,
   ⟨"MAP.update", update, fun b laws => update_correct b laws.map⟩,
   ⟨"MAP.keys", keys, fun b laws => keys_correct b laws.map⟩,
   mergeEntry .difference, mergeEntry .intersection, mergeEntry .union,
   mergeEntry .differenceMap, mergeEntry .removeAll, mergeEntry .updateAll,
   inclusionEntry .set, inclusionEntry .map]

def host (reader : Reader) : Host := fun sig rs =>
  dispatch entries ⟨sig,rs,reader.accept sig rs,reader.compare sig rs, reader.index sig rs⟩

def plugin (reader : Reader) : Plugin :=
  ⟨fun sig choice M => Laws sig choice M ∧ reader.spec sig choice M, host reader⟩

theorem plugin_sound {reader : Reader} (sound : reader.Sound) : (plugin reader).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ reader.spec sig choice M at spec
  obtain ⟨atoms⟩ := sound sig rs choice ext M sorted spec.2 ρ typed
  let u : Runtime := ⟨sig, rs, reader.accept sig rs, reader.compare sig rs, reader.index sig rs⟩
  have b : Basis u choice M ρ c :=
    ⟨spec.1.basic, ext, atoms, CheckedCall.of_call spec.1.basic.index ok⟩
  exact dispatch_correct b spec.1 entries

end KoreLean.Builtin.Collections.More
