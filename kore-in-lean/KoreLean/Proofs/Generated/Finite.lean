import KoreLean.Proofs.Generated.Decision
import KoreLean.Proofs.Generated.Hooks
import KoreLean.Proofs.Plugin
import KoreLean.Proofs.Generated.Obstruction
import KoreLean.Proofs.Parser.Source

namespace KoreLean.Backend

open Builtin

/-- The backend imposes no extra model conditions in the absence of
    builtin domains, beyond index provenance and the KORE injection laws. -/
def PreservesPlain (b : Backend) : Prop :=
  ∀ sig c (M : Model), NoDomains sig → HookIndex sig → M.InjectionLaws sig → b.hooks sig c M

theorem basic_preserves : basic.PreservesPlain :=
  fun _ c _ absent index inj => absent.plugin (c := c) index inj

theorem indexed_preserves : indexed.PreservesPlain :=
  fun _ c _ absent index inj => ⟨absent.plugin (c := c) index inj, absent.equality⟩

variable {b : Backend} {x : Request} {ps : Registry.Table} {answer : Bool}

theorem PreservesPlain.extend (h : b.PreservesPlain) {p : Plugin}
    (law : ∀ sig c (M : Model), NoDomains sig → HookIndex sig → M.InjectionLaws sig → p.spec sig c M) :
    (b.extend p).PreservesPlain :=
  fun sig c M absent index inj =>
    ⟨h sig c M absent index inj, law sig c M absent index inj⟩

theorem PreservesPlain.hooks (h : b.PreservesPlain) (valid : P1.Valid x.definition)
    (clear : unopposed x.signature = true) (guarded : noDomains x.signature = true)
    (c : Choice) (M : Model) : b.hooks x.signature c M := by
  have pr := valid.requestPresents x
  exact h _ _ _ (noDomains_sound pr guarded) (index_of_clear pr clear) (injections_of_clear clear M)

/-- Keep the actual backend's hook conditions and the supplied priority
    policy. Extra conventions, if desired, require a separate proof. -/
def registryStandard (b : Backend) (ps : Registry.Table)
    (priority : Choice → Formula → Option Nat) : Standard :=
  b.standard (Registry.Admissible ps) (fun _ _ _ => True) priority

theorem PreservesPlain.p3_iff (h : b.PreservesPlain) (priority : Choice → Formula → Option Nat)
    (guarded : noDomains x.signature = true) (ok : GeneratedModel.supports x = true) :
    Registry.satisfiable ps x.readings = true ↔ P3 (b.registryStandard ps priority) x := by
  unfold GeneratedModel.supports at ok
  obtain ⟨pass, clear, ctors, seed, static⟩ := of_decide_eq_true ok
  have valid := ((P1.refusal_none x).mp pass).1
  rw [Registry.satisfiable_iff]
  constructor
  · rintro ⟨c, assign, allowed⟩
    let std := b.registryStandard ps priority
    let w := GeneratedModel.base std x.signature c
    exact GeneratedModel.model (x := x) (std := std) valid clear ctors
      (GeneratedModel.seeds_sound (valid.requestPresents x) seed) assign allowed
      ((GeneratedModel.static_iff (w := w)).mp static)
      (h.hooks (x := x) valid clear guarded c w.maximal.M) trivial
  · rintro ⟨_, c, _, assign, lawful⟩
    exact ⟨c, assign, lawful.readings⟩

theorem PreservesPlain.model?_sound (h : b.PreservesPlain)
    (priority : Choice → Formula → Option Nat) (guarded : noDomains x.signature = true)
    (observed : GeneratedModel.model? ps x = some answer) :
    answer = true ↔ P3 (b.registryStandard ps priority) x := by
  unfold GeneratedModel.model? at observed
  split at observed
  next ok =>
    rw [← Option.some.inj observed]
    exact h.p3_iff priority guarded ok
  next => contradiction

/-- For the indexed backend the conclusion includes the equality cache
    for this specific request. The backend's own soundness theorem
    supplies that correspondence after constructing the model. -/
theorem Sound.compiled_model {std : Standard} (sound : b.Sound) (laws : b.Supports std)
    (valid : P1.Answerable x) (model : P3 std x) :
    ∃ w : Frame, w.Realizes std x ∧ (b.compile x).spec x.signature w.choice w.M := by
  obtain ⟨M, c, u, assign, lawful⟩ := model
  let w : Frame := ⟨std, x.signature, c, M, u⟩
  have hw : w.Realizes std x := ⟨rfl, rfl, assign, lawful⟩
  exact ⟨w, hw, sound.spec valid hw (laws.laws hw)⟩

end KoreLean.Backend

namespace KoreLean.GeneratedModel

/-- Every sort in the selected text is monomorphic and is the result
    sort of a constructor. The constructor can have recursive arguments. -/
def covered (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => d.params.isEmpty && sig.declarations.any fun a =>
        decide (a.params = [] ∧ bare a.attrs "constructor" = true ∧
          (a.operation []).result = .app d.name [])
    | _ => true

variable {sig : Signature} {V : Sentence → Prop} {x : Request}
  {ps : Registry.Table} {answer : Bool}

theorem seeds_of_no_missing (pr : sig.Presents V) (cover : covered sig = true)
    (ok : missingResult sig ≠ true) : seeds sig = true := by
  unfold covered at cover
  simp only [seeds, List.all_eq_true]
  intro sentence mem
  cases sentence with
  | sortDecl d =>
    have info := List.all_eq_true.mp cover _ mem
    change (d.params.isEmpty && sig.declarations.any fun a =>
      decide (a.params = [] ∧ bare a.attrs "constructor" = true ∧
        (a.operation []).result = .app d.name [])) = true at info
    obtain ⟨empty, found⟩ := Bool.and_eq_true_iff.mp info
    obtain ⟨a, ha, test⟩ := List.any_eq_true.mp found
    obtain ⟨params, mark, eq⟩ := of_decide_eq_true test
    have checked : sig.sortOK [] (.app d.name []) = true := by
      apply (P1.Spec.sortOK_iff pr _ _).mpr
      unfold P1.Spec.WellSorted
      refine .app ⟨d, (pr.text _).mp mem, rfl, ?_⟩ (fun _ h => False.elim (List.not_mem_nil h))
      simp [List.isEmpty_iff.mp empty]
    have present : (a.operation []).result ∈ productive sig := by
      by_cases yes : (a.operation []).result ∈ productive sig
      · exact yes
      · apply False.elim
        apply ok
        unfold missingResult
        refine List.any_eq_true.mpr ⟨a, ha, ?_⟩
        exact decide_eq_true_iff.mpr ⟨params, mark, eq.symm ▸ checked, yes⟩
    rw [eq] at present
    exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨empty, List.contains_iff_mem.mpr present⟩))
  | _ => rfl

/-- The negative branch can also recognize requests outside the complete
    fragment. A bare failed seed search still never returns a verdict. -/
def finiteModel? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings)
  else if P1.refusal x = none ∧ seedConflict x = true then some false
  else none

/-- Sufficient conditions for a decision in both directions, including
    mutually recursive signatures with no finite terms of a required sort. -/
def finiteFragment (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ unopposed x.signature = true ∧
    constructors x.signature = true ∧ monomorphic x.signature = true ∧
    covered x.signature = true ∧ staticRules x.signature = true ∧
    noHookedSorts x.signature = true ∧ finiteReading x.readings = true)

theorem finiteModel?_complete (ok : finiteFragment x = true) (ps : Registry.Table) :
    finiteModel? ps x = some (seeds x.signature && Registry.satisfiable ps x.readings) := by
  unfold finiteFragment at ok
  obtain ⟨valid, clear, ctors, mono, cover, static, absent, reading⟩ := of_decide_eq_true ok
  cases seed : seeds x.signature with
  | true =>
    have hit : supports x = true := by
      unfold supports
      exact decide_eq_true_iff.mpr ⟨valid, clear, ctors, seed, static⟩
    simp only [finiteModel?, hit, ite_true, Bool.true_and]
  | false =>
    have miss : missingResult x.signature = true := by
      apply Classical.byContradiction
      intro no
      have source := ((P1.refusal_none x).mp valid).1.requestPresents x
      have yes := seeds_of_no_missing source cover no
      exact Bool.false_ne_true (seed.symm.trans yes)
    have conflict : seedConflict x = true := by
      unfold seedConflict
      exact decide_eq_true_iff.mpr ⟨reading, clear, absent, mono, miss⟩
    have fail : supports x ≠ true := by
      intro hit
      unfold supports at hit
      have yes := (of_decide_eq_true hit).2.2.2.1
      exact Bool.false_ne_true (seed.symm.trans yes)
    simp [finiteModel?, fail, valid, conflict]

theorem finiteModel?_sound {std : Standard}
    (positive : supports x = true →
      (Registry.satisfiable ps x.readings = true ↔ P3 std x))
    (observed : finiteModel? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 std x) := by
  unfold finiteModel? at observed
  split at observed
  next ok =>
    rw [← Option.some.inj observed]
    refine ⟨?_, positive ok⟩
    unfold supports at ok
    exact (P1.refusal_none _).mp (of_decide_eq_true ok).1
  next =>
    split at observed
    next bad =>
      rw [← Option.some.inj observed]
      exact ⟨(P1.refusal_none _).mp bad.1, fun h => False.elim (Bool.false_ne_true h),
        fun model => False.elim (seedConflict_sound bad.2 std model)⟩
    next => contradiction

theorem finite_iff (priority : Choice → Formula → Nat) (ok : finiteFragment x = true) :
    P3 (standard ps priority) x ↔
      seeds x.signature = true ∧ Registry.satisfiable ps x.readings = true :=
  ((finiteModel?_sound (satisfiable_iff_p3 priority)
    (finiteModel?_complete ok ps)).2.symm.trans Bool.and_eq_true_iff)

end KoreLean.GeneratedModel

namespace KoreLean.Backend.PreservesPlain

open GeneratedModel

variable {b : Backend} {x : Request} {ps : Registry.Table} {answer : Bool}

theorem finite_sound (plain : b.PreservesPlain) (priority : Choice → Formula → Option Nat)
    (guarded : Builtin.noDomains x.signature = true) (observed : finiteModel? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (b.registryStandard ps priority) x) :=
  finiteModel?_sound (plain.p3_iff (x := x) priority guarded) observed

theorem finite_iff (plain : b.PreservesPlain) (priority : Choice → Formula → Option Nat)
    (guarded : Builtin.noDomains x.signature = true) (ok : finiteFragment x = true) :
    P3 (b.registryStandard ps priority) x ↔
      seeds x.signature = true ∧ Registry.satisfiable ps x.readings = true :=
  (plain.finite_sound priority guarded (finiteModel?_complete ok ps)).2.symm.trans Bool.and_eq_true_iff

end KoreLean.Backend.PreservesPlain

/-! A one-element model for a one-layer cover. A self-looping
    constructor can cover a nonempty carrier in this model even when
    there is no finite constructor term of its sort. -/


namespace KoreLean.Backend

open Builtin Exec

/-- The arithmetic component restricts graphs only at declared builtin
    result sorts. Its computational budget does not affect this fact. -/
theorem arithmetic_preserves {sig : Signature} {c : Choice} {M : Model}
    (absent : NoSortHooks sig) (index : HookIndex sig) : Arithmetic.Laws sig c M where
  index := index
  ints := absent.interprets integers M
  bools := absent.interprets booleans M
  andThen := absent.rule _
  orElse := absent.rule _
  minimum := absent.rule _
  maximum := absent.rule _
  absolute := absent.rule _
  complement := absent.rule _
  bits := fun op => absent.rule op.rule
  shifts := fun op => absent.rule op.rule
  slices := fun op => absent.rule op.rule
  logarithm := absent.rule _
  pow := absent.rule _
  powMod := absent.rule _

theorem cli_preserves : cli.PreservesPlain :=
  indexed_preserves.extend (p := arithmeticPlugin)
    (fun _ c M absent index _ => arithmetic_preserves (M := M) (c := c) absent.toNoSortHooks index)

/-- Check only the selected request. Registry input validity and semantic
    consistency are different checks. Neither inserts default readings. -/
def generatedGround (ps : Registry.Table) (x : Request) (s : KSort) : Bool :=
  decide (Registry.accepts ps x.readings = true ∧ Registry.satisfiable ps x.readings = true ∧
    Ground.supports x s = true ∧ noDomains x.signature = true ∧
    GeneratedModel.constructors x.signature = true ∧ GeneratedModel.seeds x.signature = true)

structure GroundRun (b : Backend) (std : Standard) (text root start : String) (rs : Readings)
    (x : Request) (s : KSort) (rows : Certificate) : Prop where
  grammar : Parser.SourceRequest text root start rs x
  written : Parser.Surface.Checked text start x
  valid : P1.Spec.Admissible x
  compiled : ∃ w : Frame, w.Realizes std x ∧ (b.compile x).spec x.signature w.choice w.M
  bound : Ground.budget? x = some (Ground.budget x)
  ran : b.runSource text root start rs (Ground.budget x) = .ok (some (Ground.report rows))
  replay : b.verifySource text root start rs (Ground.report rows) = true
  certified : Ground.Certified std b.host x rows
  decides : Ground.DecidesReach std x s rows

variable {b : Backend} {x : Request} {s : KSort} {ps : Registry.Table}
  {text root start : String} {rs : Readings}

/-- Source to a nonvacuous P2 and exact P4 at the computed budget.
    In particular this applies to the arithmetic-enabled CLI backend. -/
theorem PreservesPlain.source_complete (plain : b.PreservesPlain) (sound : b.Sound)
    (priority : Choice → Formula → Option Nat)
    (read : Parser.surfaceRequest text root start rs = .ok (.accepted x))
    (supported : generatedGround ps x s = true) :
    Registry.Valid ps x.readings ∧ ∃ rows,
      GroundRun b (b.registryStandard ps priority) text root start rs x s rows := by
  obtain ⟨grammar, valid, written⟩ := Parser.surfaceRequest_source read
  unfold generatedGround at supported
  obtain ⟨accept, sat, ok, guarded, ctors, seed⟩ := of_decide_eq_true supported
  let std := b.registryStandard ps priority
  have laws : b.Supports std :=
    supports_standard b (Registry.Admissible ps) (fun _ _ _ => True) priority
  have h := Ground.ready ok
  have model : P3 std x :=
    (plain.p3_iff (x := x) priority guarded (h.supports_generated valid ctors seed)).mp sat
  obtain ⟨rows, runs, cert⟩ := Ground.run_complete std b.host valid ok
  refine ⟨Registry.accepts_iff.mp accept, rows, grammar, written,
    (P1.Spec.answerable_iff x).mp valid, sound.compiled_model laws valid model,
    Ground.budget_eq ok, ?_, ?_, cert, h.decidesReach cert.checked model⟩
  · have hit := runs _ (Nat.le_refl _)
    rw [run, (P1.refusal_none _).mpr valid] at hit
    rw [Backend.runSource, runSourceWith, read]
    exact congrArg Except.ok hit
  · rw [Backend.verifySource, verifySourceWith, read]
    exact cert.replay

end KoreLean.Backend

namespace KoreLean.SingletonModel

def algebra (R : KSort → Unit → Unit → Prop) : Model where
  Val := Unit
  carrier := fun _ _ => True
  rel := fun _ _ _ => True
  token := fun _ _ _ => False
  step := R

def Unique (sig : Signature) : Prop :=
  ∀ f g, isConstructor sig f → isConstructor sig g → f.result = g.result →
    f.head.name = g.head.name

/-- At most one constructor name per monomorphic result sort. -/
def unique (sig : Signature) : Bool :=
  sig.declarations.all fun d => sig.declarations.all fun e =>
    decide (bare d.attrs "constructor" = true → bare e.attrs "constructor" = true →
      (d.operation []).result = (e.operation []).result → d.name = e.name)

variable {sig : Signature} {c : Choice} {std : Standard}

private theorem instance_empty (mono : GeneratedModel.monomorphic sig = true)
    {d : SymbolDecl} {f : Operation} (decl : Declared sig d f) : f = d.operation [] := by
  obtain ⟨mem, arity, _, eq⟩ := decl
  unfold GeneratedModel.monomorphic at mono
  have empty := List.isEmpty_iff.mp (List.all_eq_true.mp mono d mem)
  rw [empty] at arity
  have same : f.head.sorts = [] := List.length_eq_zero_iff.mp arity
  rw [same] at eq
  exact eq

theorem unique_sound (mono : GeneratedModel.monomorphic sig = true)
    (ok : unique sig = true) : Unique sig := by
  unfold unique at ok
  rintro f g ⟨d, hd, md⟩ ⟨e, he, me⟩ eq
  rw [instance_empty mono hd, instance_empty mono he] at eq ⊢
  have both := List.all_eq_true.mp (List.all_eq_true.mp ok d hd.1) e he.1
  exact of_decide_eq_true both md me eq

private theorem args_equal (xs ys : List Unit) (eq : xs.length = ys.length) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (List.length_eq_zero_iff.mp eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      rw [Subsingleton.elim x y, ih ys (Nat.succ.inj eq)]

variable (R : KSort → Unit → Unit → Prop)

theorem sorted (sig : Signature) : (algebra R).Sorted sig :=
  ⟨fun _ _ => ⟨(), trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial, trivial⟩⟩

theorem functional (f : Operation) : (algebra R).Functional f :=
  ⟨fun _ _ => ⟨(), trivial⟩, fun _ _ x y _ _ => Subsingleton.elim (α := Unit) x y⟩

theorem injective (f : Operation) : (algebra R).Injective f := by
  intro xs ys hx hy _ _ _
  exact args_equal xs ys ((GeneratedModel.typed_iff.mp hx).1.symm.trans
    (GeneratedModel.typed_iff.mp hy).1)

theorem cover {f : Operation} (ctor : ConstructorAt sig c f) :
    (algebra R).NoJunk f.result (isGenerator sig c) (tokenBase sig (algebra R) f.result) := by
  intro z _
  refine .inr ⟨f, .inl ctor, rfl, List.replicate f.args.length (), ?_, trivial⟩
  apply GeneratedModel.typed_iff.mpr
  exact ⟨List.length_replicate.symm, fun _ _ => trivial⟩

/-- A finite generation obligation arises only at a constructor. A bare
    function declaration requires no t710 choice to use this model. -/
def NoGeneration (sig : Signature) (c : Choice) : Prop :=
  ∀ f, isConstructor sig f → c Point.constructorMeaning.key = "constructors-for-sort" →
    c Point.finiteTerms.key ≠ "generated"

theorem attributes_of_clear (clear : unopposed sig = true) (one : Unique sig) (free : NoGeneration sig c)
    (flat : ∀ a b, ¬ Below sig a b) : AttributeLaws sig c (algebra R) where
  presentation := Presentation.of_clear clear
  algebraic := Rulings.Algebra.of_clear clear
  functionBoundAt := fun _ f _ _ => (functional R f).2
  totalBound := fun _ f _ _ _ => (functional R f).1
  ctorTotal := fun _ f _ _ => (functional R f).1
  ctorCount := fun _ f _ _ _ => functional R f
  functional := fun _ f _ _ _ => SingletonModel.functional R f
  uniqueOutput := fun _ f _ _ _ => functional R f
  injective := fun _ f _ _ _ => SingletonModel.injective R f
  constructorTotal := fun _ f _ => (functional R f).1
  monoAt := fun f _ _ => injective R f
  apartAt := fun f g hf hg _ _ ne eq =>
    False.elim (ne (one f g (constructor_of_flat flat hf) (hg.constructor flat) eq))
  cover := fun _ ctor _ _ => SingletonModel.cover R ctor
  finite := fun f ctor cover required => False.elim (free f ctor.raw cover required)

theorem one_step (shallow : c Point.finiteTerms.key = "one-step") : NoGeneration sig c :=
  fun _ _ _ required => (by decide : "one-step" ≠ "generated") (shallow.symm.trans required)

theorem attributes (clear : unopposed sig = true) (one : Unique sig) (shallow : c Point.finiteTerms.key = "one-step")
    (flat : ∀ a b, ¬ Below sig a b) : AttributeLaws sig c (algebra R) :=
  attributes_of_clear R clear one (one_step shallow) flat

theorem text_of_clear (clear : unopposed sig = true) (one : Unique sig)
    (free : NoGeneration sig c)
    (hooks : std.hooks sig c (algebra R)) (extra : std.conventions sig c (algebra R)) :
    ModelsText std sig c (fun _ => 50) (algebra R) where
  sorted := sorted R sig
  attributes := attributes_of_clear R clear one free fun _ _ => unopposed_no_below clear
  sentences := by
    intro f hf ha
    rw [unopposed_no_assertion clear hf] at ha
    contradiction
  aliases := fun d l r mem => False.elim (unopposed_no_alias clear d l r mem)
  injections := Builtin.injections_of_clear clear _
  units := Units.of_clear clear
  builtin := hooks
  extra := extra

theorem text (clear : unopposed sig = true) (one : Unique sig)
    (shallow : c Point.finiteTerms.key = "one-step")
    (hooks : std.hooks sig c (algebra R)) (extra : std.conventions sig c (algebra R)) :
    ModelsText std sig c (fun _ => 50) (algebra R) :=
  text_of_clear R clear one (one_step shallow) hooks extra

def base (std : Standard) (sig : Signature) (c : Choice) : Frame :=
  ⟨std, sig, c, algebra (fun _ _ _ => False), fun _ => 50⟩

theorem model_of_clear {x : Request} (clear : unopposed x.signature = true) (one : Unique x.signature)
    (free : NoGeneration x.signature c)
    (assign : ExtendsReadings c x.readings) (allowed : std.admissible c)
    (static : GeneratedModel.staticRules x.signature = true)
    (hooks : std.hooks x.signature c (base std x.signature c).maximal.M)
    (extra : std.conventions x.signature c (base std x.signature c).maximal.M) : P3 std x :=
  Frame.maximal_model ((GeneratedModel.static_iff (w := base std x.signature c)).mp static)
    rfl rfl assign allowed (text_of_clear (base std x.signature c).Transition clear one free hooks extra)

theorem model {x : Request} (clear : unopposed x.signature = true) (one : Unique x.signature)
    (shallow : c Point.finiteTerms.key = "one-step")
    (assign : ExtendsReadings c x.readings) (allowed : std.admissible c)
    (static : GeneratedModel.staticRules x.signature = true)
    (hooks : std.hooks x.signature c (base std x.signature c).maximal.M)
    (extra : std.conventions x.signature c (base std x.signature c).maximal.M) : P3 std x :=
  model_of_clear clear one (one_step shallow) assign allowed static hooks extra

end KoreLean.SingletonModel

namespace KoreLean.SingletonModel

/-- If there are no marked constructors, every operation may be
    interpreted as the unique possible singleton. Neither monomorphism
    nor a reading for constructor generation is needed in this case. -/
def noConstructors (sig : Signature) : Bool :=
  sig.declarations.all fun d => !bare d.attrs "constructor"

theorem without_constructors {sig : Signature} (c : Choice) (none : noConstructors sig = true) :
    Unique sig ∧ NoGeneration sig c := by
  have impossible : ∀ f, ¬ isConstructor sig f := by
    rintro f ⟨d, decl, mark⟩
    have off := List.all_eq_true.mp none d decl.1
    simp [mark] at off
  exact ⟨fun f _ ctor => False.elim (impossible f ctor),
    fun f ctor => False.elim (impossible f ctor)⟩

def supports (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ unopposed x.signature = true ∧
    GeneratedModel.staticRules x.signature = true ∧
    (noConstructors x.signature = true ∨
      (Point.finiteTerms.key, "one-step") ∈ x.readings ∧
      GeneratedModel.monomorphic x.signature = true ∧ unique x.signature = true))

end KoreLean.SingletonModel

namespace KoreLean.Backend

variable {b : Backend} {x : Request} {ps : Registry.Table} {answer : Bool}

theorem PreservesPlain.shallow_iff (plain : b.PreservesPlain)
    (priority : Choice → Formula → Option Nat)
    (guarded : Builtin.noDomains x.signature = true) (ok : SingletonModel.supports x = true) :
    Registry.satisfiable ps x.readings = true ↔ P3 (b.registryStandard ps priority) x := by
  unfold SingletonModel.supports at ok
  obtain ⟨pass, clear, static, cases⟩ := of_decide_eq_true ok
  have valid := ((P1.refusal_none x).mp pass).1
  rw [Registry.satisfiable_iff]
  constructor
  · rintro ⟨c, assign, allowed⟩
    let std := b.registryStandard ps priority
    let w := SingletonModel.base std x.signature c
    have checks : SingletonModel.Unique x.signature ∧ SingletonModel.NoGeneration x.signature c := by
      rcases cases with empty | ⟨reading, mono, unique⟩
      · exact SingletonModel.without_constructors c empty
      · exact ⟨SingletonModel.unique_sound mono unique, SingletonModel.one_step (assign _ _ reading)⟩
    exact SingletonModel.model_of_clear (x := x) (std := std) clear checks.1 checks.2 assign allowed static
      (plain.hooks (x := x) valid clear guarded c w.maximal.M) trivial
  · rintro ⟨_, c, _, assign, lawful⟩
    exact ⟨c, assign, lawful.readings⟩

/-- This check concerns model existence alone. It never modifies the
    selected readings and does not classify an interpreter halt. -/
def constructorModel? (ps : Registry.Table) (x : Request) : Option Bool :=
  if Builtin.noDomains x.signature then
    if SingletonModel.supports x then some (Registry.satisfiable ps x.readings)
    else GeneratedModel.finiteModel? ps x
  else none

theorem PreservesPlain.constructorModel?_sound (plain : b.PreservesPlain)
    (priority : Choice → Formula → Option Nat)
    (observed : constructorModel? ps x = some answer) :
    P1.Answerable x ∧ (answer = true ↔ P3 (b.registryStandard ps priority) x) := by
  unfold constructorModel? at observed
  split at observed
  next guarded =>
    split at observed
    next ok =>
      rw [← Option.some.inj observed]
      refine ⟨?_, plain.shallow_iff priority guarded ok⟩
      unfold SingletonModel.supports at ok
      exact (P1.refusal_none x).mp (of_decide_eq_true ok).1
    next => exact plain.finite_sound priority guarded observed
  next => contradiction

/-- No assigned t710 case is needed to validate an observed decision.
    The selected backend's compiled plugin sees the same realizing frame. -/
theorem PreservesPlain.compiled (plain : b.PreservesPlain) (sound : b.Sound)
    (priority : Choice → Formula → Option Nat) (observed : constructorModel? ps x = some true) :
    ∃ w : Frame, w.Realizes (b.registryStandard ps priority) x ∧
      (b.compile x).spec x.signature w.choice w.M := by
  obtain ⟨valid, result⟩ := plain.constructorModel?_sound priority observed
  have laws : b.Supports (b.registryStandard ps priority) :=
    supports_standard b (Registry.Admissible ps) (fun _ _ _ => True) priority
  exact sound.compiled_model laws valid (result.mp rfl)

end KoreLean.Backend
