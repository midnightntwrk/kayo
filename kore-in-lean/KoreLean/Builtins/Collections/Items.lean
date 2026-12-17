import KoreLean.Builtins.Collections.Graph
import KoreLean.Builtins.Bytes
import KoreLean.Theory.Presentation

/-! The decoder uses real KORE injections. It compares decoded values only
    inside the same injected sort. Two syntactically different KItems need
    not be distinct in a model, especially across subsort diamonds. -/

namespace KoreLean.Builtin.Collections

variable {M : Model} {ρ : Valuation M} {sig : Signature} {d : Domain}

def IsItem (ρ : Valuation M) (p : Pat) (x : M.Val) : Prop :=
  M.carrier item x ∧ ∀ z, M.denotes ρ p z ↔ x = z

theorem evidence {accept : Pat → Bool} {cmp : Pat → Pat → Option Bool}
    (total : ∀ p, accept p = true → ∃ x, IsItem ρ p x)
    (compare : ∀ p q b, cmp p q = some b → ∀ x y,
      IsItem ρ p x → IsItem ρ q y → (b = true ↔ x = y)) :
    Nonempty (Items M ρ accept cmp) := by
  have all : ∀ p, ∃ x, accept p = true → IsItem ρ p x := by
    intro p
    by_cases h : accept p = true
    · obtain ⟨x, hx⟩ := total p h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨ρ.elem ⟨"_", item, false⟩, fun hp => False.elim (h hp)⟩
  let f := fun p => Classical.choose (all p)
  have good : ∀ p, accept p = true → IsItem ρ p (f p) :=
    fun p => Classical.choose_spec (all p)
  exact ⟨⟨f, fun p hp => (good p hp).1, fun p hp => (good p hp).2,
    fun p q hp hq b test => compare p q b test _ _ (good p hp) (good q hq)⟩⟩

theorem Items.isItem {accept cmp} (a : Items M ρ accept cmp)
    {p : Pat} (ok : accept p = true) : IsItem ρ p (a.value p) :=
  ⟨a.typed p ok, a.exactValue p ok⟩

theorem IsItem.unique {p : Pat} {x y : M.Val} (hx : IsItem ρ p x) (hy : IsItem ρ p y) :
    x = y := (hx.2 y).mp ((hy.2 y).mpr rfl)

def direct (sig : Signature) (s : KSort) : Bool :=
  writtenCast sig s item && sig.axioms.any fun f =>
    decide (f.params = [] ∧ Pat.app ⟨"subsort", [s, item]⟩ [] ∈ f.conventions)

theorem direct_below {s : KSort} (edge : direct sig s = true) : Below sig s item := by
  have edge := (Bool.and_eq_true_iff.mp edge).2
  obtain ⟨f, mem, yes⟩ := List.any_eq_true.mp edge
  obtain ⟨mono, attr⟩ := of_decide_eq_true yes
  refine .edge ⟨f, mem, s, item, attr, KSort.var, ?_, (KSort.subst_id s).symm,
    (KSort.subst_id item).symm⟩
  intro n hn
  rw [mono] at hn
  contradiction

abbrev Source (sig : Signature) (d : Domain) (s : KSort) : Prop :=
  domainName? sig s = some d.hook ∧ sig.sortOK [] s = true ∧ sig.sortOK [] item = true ∧
    sig.profile? (injection s item).head = some ([s], item) ∧ direct sig s = true

def key? (codec : Literal.Codec d) (sig : Signature) : Pat → Option (KSort × d.Carrier)
  | .app h [.dv s t] =>
    if h = (injection s item).head ∧ Source sig d s then
      (codec.read t).map (fun v => (s, v))
    else none
  | _ => none

theorem key_shape {codec : Literal.Codec d} {p : Pat} {s : KSort} {v : d.Carrier}
    (ok : key? codec sig p = some (s,v)) :
    Source sig d s ∧ ∃ t, p = .app (injection s item).head [.dv s t] ∧ Scalar.Spells d t v := by
  unfold key? at ok
  split at ok
  next h u t =>
    split at ok
    next test =>
      obtain ⟨head, src⟩ := test
      obtain ⟨w, hw, pair⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      exact ⟨src, t, by rw [head], codec.parsed t _ hw⟩
    next => contradiction
  next => contradiction

theorem key_graph {codec : Literal.Codec d} {p : Pat} {s : KSort} {v : d.Carrier}
    (ok : key? codec sig p = some (s,v)) (r : Representation d M s)
    (ρ : Valuation M) (z : M.Val) :
    M.denotes ρ p z ↔ M.rel (injection s item).head [r.encode v] z := by
  obtain ⟨_, t, rfl, spell⟩ := key_shape ok
  rw [Model.denotes, Model.app_unary, Head.subst_id]
  constructor
  · rintro ⟨x, hx, rel⟩
    rw [← (spell.denotes r ρ x).mp hx] at rel
    exact rel
  · exact fun rel => ⟨_, (spell.denotes r ρ _).mpr rfl, rel⟩

theorem source_arg {s : KSort} (r : Representation d M s) (v : d.Carrier) :
    M.TypedArgs (injection s item).args [r.encode v] :=
  ⟨(r.carrier _).mpr ⟨v, rfl⟩, trivial⟩

theorem key_value {codec : Literal.Codec d} {p : Pat} {s : KSort} {v : d.Carrier}
    (interp : Interprets d sig M) (laws : M.InjectionLaws sig) (sorted : M.Sorted sig)
    (ok : key? codec sig p = some (s,v)) (ρ : Valuation M) : ∃ x, IsItem ρ p x := by
  obtain ⟨domain, hs, hi, profile, edge⟩ := (key_shape ok).1
  obtain ⟨r⟩ := interp s hs domain
  have arg := source_arg r v
  obtain ⟨x, rel, unique⟩ := M.functional_unique (laws.written _ _ (direct_below edge) (Bool.and_eq_true_iff.mp edge).1) arg
  have grounds : (injection s item).head.sorts.all (sig.sortOK []) = true :=
    Bool.and_eq_true_iff.mpr ⟨hs, Bool.and_eq_true_iff.mpr ⟨hi, rfl⟩⟩
  refine ⟨x, sorted.symbols _ _ _ profile grounds _ arg _ rel, ?_⟩
  intro z
  rw [key_graph ok r]
  exact ⟨fun h => (unique z h).symm, fun h => h ▸ rel⟩

theorem key_equal {codec : Literal.Codec d} {p q : Pat} {s : KSort} {v w : d.Carrier}
    (interp : Interprets d sig M) (laws : M.InjectionLaws sig)
    (evidence : v = w ∨ uniqueInjection sig = true)
    (hp : key? codec sig p = some (s,v)) (hq : key? codec sig q = some (s,w))
    {x y : M.Val} (hx : IsItem ρ p x) (hy : IsItem ρ q y) : v = w ↔ x = y := by
  obtain ⟨domain, hs, _, _, edge⟩ := (key_shape hp).1
  obtain ⟨r⟩ := interp s hs domain
  have px := (key_graph hp r ρ x).mp ((hx.2 x).mpr rfl)
  have qy := (key_graph hq r ρ y).mp ((hy.2 y).mpr rfl)
  constructor
  · intro eqValue
    subst w
    exact (laws.written _ _ (direct_below edge) (Bool.and_eq_true_iff.mp edge).1).2 _ (source_arg r v) x y px qy
  · intro eqValue
    subst y
    rcases evidence with same | unique
    · exact same
    have eq := laws.mono _ _ (direct_below edge) unique _ _ (source_arg r v) (source_arg r w) x px qy
    exact r.injective _ _ (List.cons.inj eq).1

def compareKey [DecidableEq d.Carrier] (codec : Literal.Codec d) (sig : Signature)
    (p q : Pat) : Option Bool := do
  let (s, v) ← key? codec sig p
  let (t, w) ← key? codec sig q
  guard (s = t)
  guard (v = w ∨ uniqueInjection sig = true)
  return decide (v = w)

def Reader.injected [DecidableEq d.Carrier] (codec : Literal.Codec d) : Reader where
  accept := fun sig _ p => (key? codec sig p).isSome
  compare := fun sig _ => compareKey codec sig
  spec := fun sig _ M => Interprets d sig M ∧ M.InjectionLaws sig

open CheckedCall

theorem Reader.injected_sound [DecidableEq d.Carrier] (codec : Literal.Codec d) :
    (Reader.injected codec).Sound := by
  intro sig rs choice extendsR M sorted spec ρ typed
  change Interprets d sig M ∧ M.InjectionLaws sig at spec
  apply evidence
  · intro p hp
    change (key? codec sig p).isSome = true at hp
    obtain ⟨⟨s,v⟩, ok⟩ := Option.isSome_iff_exists.mp hp
    exact key_value spec.1 spec.2 sorted ok ρ
  · intro p q b result x y hx hy
    change compareKey codec sig p q = some b at result
    unfold compareKey at result
    obtain ⟨⟨s,v⟩, hp, rest⟩ := bind_some result
    obtain ⟨⟨t,w⟩, hq, rest⟩ := bind_some rest
    obtain ⟨same, rest⟩ := guard_some rest
    obtain ⟨evidence, answer⟩ := guard_some rest
    change s = t at same
    subst t
    have eq : decide (v = w) = b := Option.some.inj answer
    rw [← eq, decide_eq_true_eq]
    exact key_equal spec.1 spec.2 evidence hp hq hx hy

end KoreLean.Builtin.Collections
