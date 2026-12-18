import KoreLean.Builtins.Collections.Order.Listing
import KoreLean.Builtins.Collections.Order.Choice

namespace KoreLean.Builtin.Collections.Order

structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  basic : Collections.Laws sig choice M
  listing : ∀ op : Listing, op.Law sig M
  selection : ∀ op : Selection, op.Laws sig choice M

def listing (op : Listing) : More.Entry Laws :=
  ⟨op.key,op.run,fun b laws => op.run_correct b (laws.listing op)⟩

def selection (op : Selection) : More.Entry Laws :=
  ⟨op.key,op.run,fun b laws => op.run_correct b (laws.selection op)⟩

def entries : List (More.Entry Laws) :=
  [listing .keys,listing .values,listing .members,selection .map,selection .set]

def host (reader : Reader) : Host := fun sig rs =>
  More.dispatch entries ⟨sig,rs,reader.accept sig rs,reader.compare sig rs, reader.index sig rs⟩

def plugin (reader : Reader) : Plugin :=
  ⟨fun sig c M => Laws sig c M ∧ reader.spec sig c M,host reader⟩

theorem plugin_sound {reader : Reader} (sound : reader.Sound) : (plugin reader).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ reader.spec sig choice M at spec
  obtain ⟨atoms⟩ := sound sig rs choice ext M sorted spec.2 ρ typed
  let u : Runtime := ⟨sig,rs,reader.accept sig rs,reader.compare sig rs, reader.index sig rs⟩
  have b : Basis u choice M ρ c :=
    ⟨spec.1.basic,ext,atoms,CheckedCall.of_call spec.1.basic.index ok⟩
  exact More.dispatch_correct b spec.1 entries

end KoreLean.Builtin.Collections.Order
