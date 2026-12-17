import KoreLean.Builtins.Equality.Operations
import KoreLean.Builtins.Collections

/-! Per-request integration.

    Build ctx from the selected module, its scope and the active readings.
    Use the original host while computing ctx. The cache retains the head
    checks, whose proofs use exactly that signature and those readings.
    Rebuild for a changed definition, root or reading assignment.
    For a baseline plugin P, initialize once with

      let ctx := Exec.Context.make request P.host
      let indexed := P.combine (Equality.extension (Equality.Cache.ofContext ctx))

    Use indexed.host for reduction and indexed.spec for the selected model.
    The head component of this new obligation follows from P1 and frame
    realization by Cache.ofContext_sound. The other components are the
    ordinary scalar, token, collection and KEQUAL graphs. No constructor
    algebra or equality decision for an arbitrary denotation is assumed.
    This file does not import Builtins.Default. -/

namespace KoreLean.Builtin.Equality

def reader (cache : Cache) : Collections.Reader where
  accept := fun sig rs => Runtime.accept ⟨sig,rs,cache⟩ Collections.item
  compare := fun sig rs => Runtime.compare ⟨sig,rs,cache⟩
  spec := Laws cache

theorem reader_sound (cache : Cache) : (reader cache).Sound := by
  intro sig rs choice ext M sorted laws ρ typed
  let u : Runtime := ⟨sig,rs,cache⟩
  have b : Basis u choice M ρ := ⟨ext,laws,sorted,typed⟩
  have all : ∀ p, ∃ x, u.accept Collections.item p = true → Collections.IsItem ρ p x := by
    intro p
    by_cases ok : u.accept Collections.item p = true
    · obtain ⟨x,hx⟩ := b.accepted ok
      exact ⟨x,fun _ => hx⟩
    · exact ⟨ρ.elem ⟨"_",Collections.item,false⟩,fun h => False.elim (ok h)⟩
  let f := fun p => Classical.choose (all p)
  have val : ∀ p, u.accept Collections.item p = true → Collections.IsItem ρ p (f p) :=
    fun p => Classical.choose_spec (all p)
  refine ⟨⟨f,fun p h => (val p h).1,fun p h => (val p h).2,?_⟩⟩
  intro p q hp hq result check
  exact b.compare (s := Collections.item) (p := p) (q := q) hp hq check
    (val p hp).2 (val q hq).2

def host (cache : Cache) : Host := fun sig rs c =>
  let u : Runtime := ⟨sig,rs,cache⟩
  if c.key = name false then u.equal false c
  else if c.key = name true then u.equal true c
  else if c.key = "KEQUAL.ite" then u.branch c
  else .unknown

def plugin (cache : Cache) : Plugin :=
  ⟨fun sig choice M => Laws cache sig choice M ∧ Operations sig M, host cache⟩

theorem plugin_sound (cache : Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change Laws cache sig choice M ∧ Operations sig M at laws
  let u : Runtime := ⟨sig,rs,cache⟩
  have b : Basis u choice M ρ := ⟨ext,laws.1,sorted,typed⟩
  have checked := CheckedCall.of_call laws.1.scalar.index ok
  change CorrectResult M ρ c (host cache sig rs c)
  unfold host
  split
  next key => exact Runtime.equal_correct (negated := false) b laws.2 checked key
  next =>
    split
    next key => exact Runtime.equal_correct (negated := true) b laws.2 checked key
    next =>
      split
      next key => exact Runtime.branch_correct b laws.2 checked key
      next => exact True.intro

def extension (cache : Cache) : Plugin :=
  (plugin cache).combine (Collections.plugin (reader cache))

theorem extension_sound (cache : Cache) : (extension cache).Sound :=
  Plugin.combine_sound (plugin_sound cache) (Collections.plugin_sound (reader_sound cache))

theorem extension_spec {x : Request} {host : Host} {std : Standard} {w : Frame}
    (valid : P1.Answerable x) (hw : w.Realizes std x)
    (scalar : ScalarLaws x.signature w.M)
    (tokens : Text.TokenLaws x.signature w.choice w.M)
    (vars : Interprets Substitution.domain x.signature w.M)
    (collections : Collections.Laws x.signature w.choice w.M)
    (equality : Operations x.signature w.M) :
    (extension (Cache.ofContext (Exec.Context.make x host))).spec x.signature w.choice w.M := by
  have laws : Laws (Cache.ofContext (Exec.Context.make x host)) x.signature w.choice w.M :=
    ⟨Cache.ofContext_sound valid hw,scalar,tokens,vars⟩
  exact ⟨⟨laws,equality⟩,collections,laws⟩

end KoreLean.Builtin.Equality
