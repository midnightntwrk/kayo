import KoreLean.Proofs.Generated.PlainRuntime

/-! Models of static rewrite systems with unhooked sorts. The carrier
    contains trees, tokens and an extra element, so use it only where
    the constructor readings impose no generation or coverage law. -/

namespace KoreLean.TokenModel

open Builtin
open TermModel (Term)

abbrev Literals := KSort → String → Region Term
abbrev Steps := KSort → Term → Term → Prop

/-- A candidate interpretation of decoded strings. These clauses are
    independent of the interpreter and impose no surjectivity condition. -/
structure Interpretation (c : Choice) (v : Literals) : Prop where
  element : Text.oneToken c → ∀ s t, ∃ x, ∀ z, v s t z ↔ x = z
  apart : (c Text.tokenPoint.key = "distinct-texts" ∨
      c Text.tokenPoint.key = "distinct-elements") →
    ∀ s t u z, v s t z → v s u z → t = u

def fresh : Literals := fun s t z => Term.token s t = z

/-- This witness works for all four choices, without using the
    converse implication from one value to separation. -/
theorem fresh_ok (c : Choice) : Interpretation c fresh where
  element := fun _ s t => ⟨Term.token s t, fun _ => Iff.rfl⟩
  apart := fun _ _ _ _ _ h k => (Term.token.inj (h.trans k.symm)).2

def algebra (v : Literals) (R : Steps) : Model :=
  { TermModel.algebra R with token := v }

variable {sig : Signature} {c : Choice} {v : Literals} {R : Steps}

theorem tokens (h : NoSortHooks sig) (index : HookIndex sig) (r : Interpretation c v) :
    Text.TokenLaws sig c (algebra v R) where
  index := index
  texts := h.interprets _ _
  bytes := h.interprets _ _
  separate := fun sep s _ => r.apart (.inl sep) s
  token := by
    intro mode s _
    let enc := fun t => Classical.choose (r.element mode s t)
    have eq : ∀ t z, v s t z ↔ enc t = z := fun t => Classical.choose_spec (r.element mode s t)
    refine ⟨⟨⟨enc, fun _ => trivial, eq⟩, ?_, ?_, ?_⟩⟩
    · intro sep t u same
      exact r.apart (.inr sep) s t u (enc u) ((eq t _).mpr same) ((eq u _).mpr rfl)
    · exact fun _ _ _ out => False.elim (h.impossible out)
    · exact fun _ _ _ src => False.elim (h.impossible src)

theorem hooks (h : NoWorldHooks sig) (index : HookIndex sig)
    (clear : unopposed sig = true) (r : Interpretation c v) :
    Backend.runtime.hooks sig c (algebra v R) := by
  let M := algebra v R
  have base : Backend.indexed.hooks sig c M :=
    ⟨h.pluginWithTokens index (injections_of_clear clear M) (tokens h.toNoSortHooks index r), h.equality⟩
  have cli : Backend.cli.hooks sig c M := ⟨base, Backend.arithmetic_preserves h.toNoSortHooks index⟩
  have main : Backend.collections.hooks sig c M :=
    ⟨cli, h.more index, h.sequence index, h.order index⟩
  exact ⟨⟨⟨⟨⟨⟨main, h.octets index⟩, h.radix index⟩, h.wordBytes index⟩, h.buffer index⟩,
    h.lists⟩, h.json index,
    h.world,
    fun _ _ _ _ _ dom => False.elim (h.impossible dom),
    fun _ _ _ dom => False.elim (h.impossible dom)⟩

def Free (sig : Signature) (c : Choice) : Prop :=
  ∀ f, isConstructor sig f →
    c Point.constructorMeaning.key ≠ "constructors-for-sort" ∧
    c Point.constructorMeaning.key ≠ "constructors-unless-equated"

theorem functional (v : Literals) (R : Steps) (f : Operation) :
    (algebra v R).Functional f :=
  ⟨fun xs _ => ⟨Term.node f.head xs, rfl⟩,
    fun _ _ _ _ hy hz => Eq.trans hy (Eq.symm hz)⟩

theorem injective (v : Literals) (R : Steps) (f : Operation) :
    (algebra v R).Injective f := by
  intro xs ys _ _ z hx hy
  change z = Term.node f.head xs at hx
  change z = Term.node f.head ys at hy
  exact (Term.node.inj (hx.symm.trans hy)).2

theorem attributes (clear : unopposed sig = true) (free : Free sig c) : AttributeLaws sig c (algebra v R) where
  presentation := Presentation.of_clear clear
  algebraic := Rulings.Algebra.of_clear clear
  functionBoundAt := fun _ f _ _ => (functional v R f).2
  totalBound := fun _ f _ _ _ => (functional v R f).1
  ctorTotal := fun _ f _ _ => (functional v R f).1
  ctorCount := fun _ f _ _ _ => functional v R f
  functional := fun _ f _ _ _ => TokenModel.functional v R f
  uniqueOutput := fun _ f _ _ _ => functional v R f
  injective := fun _ f _ _ _ => TokenModel.injective v R f
  constructorTotal := fun _ f _ => (functional v R f).1
  monoAt := fun f _ _ => injective v R f
  apartAt := by
    rintro f g _ _ _ _ ne _ z ⟨xs, _, hx⟩ ⟨ys, _, hy⟩
    change z = Term.node f.head xs at hx
    change z = Term.node g.head ys at hy
    exact ne (congrArg Head.name (Term.node.inj (hx.symm.trans hy)).1)
  cover := by
    rintro f ctor (a | ⟨b, _⟩)
    · exact False.elim ((free f ctor.raw).1 a)
    · exact False.elim ((free f ctor.raw).2 b)
  finite := fun f ctor a => False.elim ((free f ctor.raw).1 a)

def base (std : Standard) (sig : Signature) (c : Choice) (v : Literals) : Frame :=
  ⟨std, sig, c, algebra v (fun _ _ _ => False), fun _ => 50⟩

/-- Keep the precise witness available to clients. Maximal completion
    closes the step relation without changing the token interpretation. -/
theorem realizes {x : Request} {ps : Registry.Table}
    (priority : Choice → Formula → Option Nat)
    (valid : P1.Valid x.definition) (clear : unopposed x.signature = true)
    (static : GeneratedModel.staticRules x.signature = true)
    (h : NoWorldHooks x.signature) (free : Free x.signature c)
    (ext : ExtendsReadings c x.readings) (ok : Registry.Admissible ps c)
    (r : Interpretation c v) :
    let std := Backend.runtime.registryStandard ps priority
    (base std x.signature c v).maximal.Realizes std x := by
  let std := Backend.runtime.registryStandard ps priority
  let w := base std x.signature c v
  have index := index_of_clear (valid.requestPresents x) clear
  have text : ModelsText std x.signature c (fun _ => 50) (algebra v w.Transition) :=
    { sorted := ⟨fun _ _ => ⟨Term.extra, trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial, trivial⟩⟩
      attributes := attributes clear free
      sentences := by
        intro f mem active
        rw [unopposed_no_assertion clear mem] at active
        contradiction
      aliases := fun d l q mem => False.elim (unopposed_no_alias clear d l q mem)
      injections := injections_of_clear clear _
      units := Units.of_clear clear
      builtin := hooks h index clear r
      extra := trivial }
  exact ⟨rfl, rfl, ext, Frame.maximal_lawful (w := w) (GeneratedModel.static_iff.mp static) ok text⟩

end KoreLean.TokenModel
