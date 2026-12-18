import KoreLean.Builtins.Collections.Sequence.Distinct
import KoreLean.Builtins.Collections.Sequence.HeadTail
import KoreLean.Builtins.Collections.Sequence.Strict
import KoreLean.Builtins.Collections.Sequence.Observers

namespace KoreLean.Builtin.Collections.Sequence

structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  basic : Collections.Laws sig choice M
  transforms : TransformLaws sig M
  ranges : RangeLaws sig choice M
  writes : WriteLaws sig choice M
  /-- The scalar, packet, hookless and library profiles exclude LIST.List. -/
  observers : Observers.Laws sig M := by
    intro s dom
    first
    | exact False.elim (h.absent dom (by decide))
    | exact False.elim (h.impossible dom)
    | exact False.elim (a.profile.absent dom (by decide))
    | exact False.elim (a.decl.absent dom (by cases kind <;> decide))

def entries (limit : Nat) : List (More.Entry Laws) :=
  [⟨"SET.list2set", list2set, fun b laws => list2set_correct b laws.transforms⟩,
   ⟨"LIST.push", push, fun b laws => push_correct b laws.transforms⟩,
   ⟨"LIST.make", make limit, fun b laws => make_correct limit b laws.ranges⟩,
   ⟨"LIST.concat", Compact.concat, fun b laws _ => Compact.concat_correct b laws.ranges⟩,
   ⟨"LIST.size", Compact.size, fun b laws => Compact.size_correct b laws.ranges⟩,
   ⟨"LIST.sizeMInt", Compact.sizeWord, fun b laws => Compact.sizeWord_correct b laws.ranges⟩,
   ⟨"LIST.get", Compact.get, fun b laws => Compact.get_correct b laws.ranges⟩,
   ⟨"LIST.in", Compact.member, fun b laws => Compact.member_correct b laws.ranges⟩,
   ⟨"LIST.range", range, fun b laws => range_correct b laws.ranges⟩,
   ⟨"LIST.getMInt", getWord, fun b laws => getWord_correct b laws.writes⟩,
   ⟨"LIST.updateMInt", updateWord, fun b laws => updateWord_correct b laws.writes⟩,
   ⟨"LIST.update", update, fun b laws => update_correct b laws.writes⟩,
   ⟨"LIST.updateAll", updateAll, fun b laws => updateAll_correct b laws.writes⟩,
   ⟨"LIST.fill", fill, fun b laws => fill_correct b laws.writes⟩]

def observers : List (More.Entry Laws) :=
  [⟨"SET.list2set", Observers.singletonSet, fun b _ => Observers.singletonSet_correct b⟩,
   ⟨"LIST.push", Observers.push, fun b laws => Observers.push_correct b laws.observers⟩,
   ⟨"LIST.make", Observers.make, fun b laws => Observers.make_correct b laws.observers⟩,
   ⟨"LIST.size", Observers.size, fun b laws => Observers.size_correct b laws.observers⟩]

def host (reader : Reader) (limit : Nat) : Host := fun sig rs =>
  fun c =>
    let u : Runtime := ⟨sig,rs,reader.accept sig rs,reader.compare sig rs, reader.index sig rs⟩
    match More.dispatch (entries limit) u c with
    | .unknown =>
      if c.key = "LIST.get" then Observers.project u c
      else if c.key = "LIST.concat" then Compact.headTail u c
      else if c.key = "LIST.fill" then Strict.fill u c
      else More.dispatch observers u c
    | result => result

def bounded (reader : Reader) (limit : Nat) : Plugin :=
  ⟨fun sig choice M => Laws sig choice M ∧ reader.spec sig choice M, host reader limit⟩

theorem bounded_sound {reader : Reader} (sound : reader.Sound) (limit : Nat) :
    (bounded reader limit).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ reader.spec sig choice M at spec
  obtain ⟨atoms⟩ := sound sig rs choice ext M sorted spec.2 ρ typed
  let u : Runtime := ⟨sig, rs, reader.accept sig rs, reader.compare sig rs, reader.index sig rs⟩
  have b : Basis u choice M ρ c :=
    ⟨spec.1.basic, ext, atoms, CheckedCall.of_call spec.1.basic.index ok⟩
  have primary := More.dispatch_correct b spec.1 (entries limit)
  change CorrectResult M ρ c (match More.dispatch (entries limit) u c with
    | .unknown =>
      if c.key = "LIST.get" then Observers.project u c
      else if c.key = "LIST.concat" then Compact.headTail u c
      else if c.key = "LIST.fill" then Strict.fill u c
      else More.dispatch observers u c
    | result => result)
  cases eq : More.dispatch (entries limit) u c <;> rw [eq] at primary
  · exact primary
  · exact primary
  · exact primary
  · dsimp only; split
    · exact Observers.project_correct b spec.1.observers sorted typed
    · split
      · exact Compact.headTail_correct b spec.1.ranges sorted typed
      · split
        · exact Strict.fill_correct b spec.1.writes sorted typed (by assumption)
        · exact More.dispatch_correct b spec.1 observers

/-- Limit the number of fresh list cells produced by LIST.make.
    All other sequence operations use their input presentations as bounds. -/
def plugin (reader : Reader) : Plugin := bounded reader 16384

theorem plugin_sound {reader : Reader} (sound : reader.Sound) : (plugin reader).Sound :=
  bounded_sound sound _

end KoreLean.Builtin.Collections.Sequence
