import KoreLean.Builtins.Json.Grammar
import KoreLean.Builtins.Json.Terms
import KoreLean.Builtins.Equality.Singleton

/-! The JSON string conversions, kk:t475. Neither conversion names its
    value, so an answer is the application itself or its absence. -/

namespace KoreLean.Builtin.Json

open Collections (Named Value)

/-- Graphs at the library profiles of an unextended text only. A string
    in the grammar of kk:t838 has one value and any other has none. A
    term the rulings read has one string, stated at its one element. -/
structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  index : HookIndex sig
  texts : Interprets strings sig M
  parse : ∀ h s, Named sig h [s] jsonSort "JSON.string2json" →
    domainName? sig s = some strings.hook →
    ∀ f : Reading, f.Holds choice → library sig f h = true →
    ∀ (w : Representation strings M s) x,
      (valid x = some true → ∃ v, ∀ z, M.rel h [w.encode x] z ↔ v = z) ∧
      (valid x = some false → ∀ z, ¬ M.rel h [w.encode x] z)
  print : ∀ h t, Named sig h [jsonSort] t "JSON.json2string" →
    domainName? sig t = some strings.hook →
    ∀ f : Reading, f.Holds choice → unextended sig f h = true →
    ∀ (ρ : Valuation M) p u, stated sig f p = true → Value M ρ p u →
      ∃ v, ∀ z, M.rel h [u] z ↔ v = z

def run (cache : Equality.Cache) (sig : Signature) (rs : Readings) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s], [.dv u x] =>
    if c.key = "JSON.string2json" ∧ c.op.result = jsonSort ∧ u = s ∧
        domainName? sig s = some strings.hook ∧
        library sig (Reading.select rs) c.op.head = true then
      match valid x with
      | some true => .singleton (.app c.op.head c.args)
      | some false => .undefined
      | none => .unknown
    else .unknown
  | [s], [p] =>
    if c.key = "JSON.json2string" ∧ s = jsonSort ∧
        domainName? sig c.op.result = some strings.hook ∧
        unextended sig (Reading.select rs) c.op.head = true ∧
        stated sig (Reading.select rs) p = true ∧
        Equality.Runtime.accept ⟨sig, rs, cache⟩ jsonSort p = true then
      .singleton (.app c.op.head c.args)
    else .unknown
  | _, _ => .unknown

variable {cache : Equality.Cache} {sig : Signature} {choice : Choice} {rs : Readings}
  {M : Model} {ρ : Valuation M}

theorem run_correct (laws : Laws sig choice M)
    (basis : Equality.Basis ⟨sig, rs, cache⟩ choice M ρ) {c : Call}
    (checked : CheckedCall sig c) : CorrectResult M ρ c (run cache sig rs c) := by
  have ext : ExtendsReadings choice rs := basis.selected
  unfold run
  split
  next s u x ts ps =>
    split
    next ok =>
      obtain ⟨key, out, same, text, lib⟩ := ok
      subst u
      have sorts := checked.operands
      rw [ts] at sorts
      obtain ⟨w⟩ := laws.texts s (by simpa using sorts) text
      have named : Named sig c.op.head [s] jsonSort "JSON.string2json" :=
        Collections.named_for checked ts out key
      have law := laws.parse _ _ named text _ (Reading.select_holds ext) lib w x
      have token : Value M ρ (.dv s x) (w.encode x) :=
        fun z => (Scalar.Spells.text x).denotes w ρ z
      have call : ∀ z, M.denotes ρ (.app c.op.head c.args) z ↔ M.rel c.op.head [w.encode x] z := by
        rw [ps]
        exact token.unary c.op.head
      cases verdict : valid x with
      | none => exact True.intro
      | some yes =>
        cases yes with
        | true =>
          obtain ⟨v, one⟩ := law.1 verdict
          exact ⟨fun _ => Iff.rfl, v, fun y => ((call y).trans (one y)).trans eq_comm⟩
        | false =>
          rintro ⟨z, hz⟩
          exact law.2 verdict z ((call z).mp hz)
    next => exact True.intro
  next s p _ ts ps =>
    split
    next ok =>
      obtain ⟨key, arg, text, whole, ruled, single⟩ := ok
      subst s
      obtain ⟨u, _, value⟩ := basis.accepted single
      have named : Named sig c.op.head [jsonSort] c.op.result "JSON.json2string" :=
        Collections.named_for checked ts rfl key
      obtain ⟨v, one⟩ :=
        laws.print _ _ named text _ (Reading.select_holds ext) whole ρ p u ruled value
      have call : ∀ z, M.denotes ρ (.app c.op.head c.args) z ↔ M.rel c.op.head [u] z := by
        rw [ps]
        exact value.unary c.op.head
      exact ⟨fun _ => Iff.rfl, v, fun y => ((call y).trans (one y)).trans eq_comm⟩
    next => exact True.intro
  next => exact True.intro

/-- The argument of JSON2String is read through the request's head
    index, which says where a term has one value. -/
def plugin (cache : Equality.Cache) : Plugin :=
  ⟨fun sig choice M => Laws sig choice M ∧ Equality.Laws cache sig choice M,
    fun sig rs c => run cache sig rs c⟩

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ Equality.Laws cache sig choice M at spec
  exact run_correct spec.1 ⟨ext, spec.2, sorted, typed⟩ (CheckedCall.of_call spec.1.index ok)

end Json

end KoreLean.Builtin
