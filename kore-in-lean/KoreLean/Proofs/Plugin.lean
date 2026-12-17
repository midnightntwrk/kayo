import KoreLean.Backend

namespace KoreLean.Backend

open Builtin Exec

/-- Only operation graphs and scalar tokens are exposed to an implementation.
    In particular there is no premise about the answers of an evaluator. -/
structure Sound (b : Backend) : Prop where
  plugin : ∀ x, (b.compile x).Sound
  spec : ∀ {x : Request} {std : Standard} {w : Frame},
    P1.Answerable x → w.Realizes std x → b.hooks x.signature w.choice w.M →
    (b.compile x).spec x.signature w.choice w.M
  vars : ∀ {sig c M}, b.hooks sig c M → Interprets Substitution.domain sig M
  hookless : ∀ {sig c M}, b.hooks sig c M → Text.TokenLaws sig c M
  words : ∀ {sig c M}, b.hooks sig c M → MInt.Laws sig c M
  floats : ∀ {sig c M}, b.hooks sig c M → BinaryFloat.Laws sig c M
  tokens : ∀ {sig c M}, b.hooks sig c M → ScalarLaws sig M

theorem basic_sound : basic.Sound where
  plugin := fun _ => defaultPlugin_sound
  spec := fun _ _ h => h
  vars := default_vars
  hookless := default_tokens
  words := default_words
  floats := default_floats
  tokens := default_scalars

theorem indexed_sound : indexed.Sound where
  plugin := fun x => Plugin.combine_sound defaultPlugin_sound
    (Equality.extension_sound (Equality.Cache.ofContext (Context.make x defaultHost)))
  spec := by
    intro x std w valid hw h
    change defaultPlugin.spec x.signature w.choice w.M ∧ Equality.Operations x.signature w.M at h
    have tokens : Text.TokenLaws x.signature w.choice w.M := h.1.2.2.2.2.2.2.1
    have collections : Collections.Laws x.signature w.choice w.M := h.1.2.2.1.1
    exact ⟨h.1, Equality.extension_spec (host := defaultHost) valid hw
      (default_scalars h.1) tokens (default_vars h.1) collections h.2⟩
  vars := fun h => default_vars h.1
  hookless := fun h => default_tokens h.1
  words := fun h => default_words h.1
  floats := fun h => default_floats h.1
  tokens := fun h => default_scalars h.1

variable {b : Backend} {x : Request} {std : Standard} {p : Plugin}

theorem Sound.extend (h : b.Sound) (hp : p.Sound) : (b.extend p).Sound where
  plugin := fun x => Plugin.combine_sound (h.plugin x) hp
  spec := fun valid hw laws => ⟨h.spec valid hw laws.1, laws.2⟩
  vars := fun laws => h.vars laws.1
  hookless := fun laws => h.hookless laws.1
  words := fun laws => h.words laws.1
  floats := fun laws => h.floats laws.1
  tokens := fun laws => h.tokens laws.1

theorem withhold_sound (hp : p.Sound) (skip : Call → Bool) : (p.withhold skip).Sound := by
  intro sig rs choice ext M sorted spec h args c call ρ typed
  change CorrectResult M ρ c (if skip c then .unknown else p.host sig rs c)
  split
  · exact True.intro
  · exact hp sig rs choice ext M sorted spec h args c call ρ typed

theorem Sound.scope {α : Type} (h : b.Sound) (read : Request → α) (skip : α → Call → Bool) :
    (b.scope read skip).Sound where
  plugin := fun x => withhold_sound (h.plugin x) (skip (read x))
  spec := fun valid hw laws => h.spec valid hw laws
  vars := h.vars
  hookless := h.hookless
  words := h.words
  floats := h.floats
  tokens := h.tokens

theorem cli_sound : cli.Sound := indexed_sound.extend arithmeticPlugin_sound

/-- A language may strengthen the model laws, for example with axioms for
    a generated foreign interface. -/
def Supports (b : Backend) (std : Standard) : Prop :=
  ∀ sig c M, std.hooks sig c M → b.hooks sig c M

theorem supports_standard (b : Backend) (a e p) : b.Supports (b.standard a e p) :=
  fun _ _ _ h => h

theorem Supports.laws (ok : b.Supports std) {w : Frame} (hw : w.Realizes std x) :
    b.hooks x.signature w.choice w.M := by
  have h := hw.2.2.2.text.builtin
  rw [hw.1, hw.2.1] at h
  exact ok _ _ _ h

end KoreLean.Backend
