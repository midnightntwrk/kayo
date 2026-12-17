import KoreLean.Theory.Plain
import KoreLean.Proofs.Completion

/-! A concrete witness at the no-confusion reading. Every carrier is
    the whole set of finite trees, including a distinguished extra value.
    A no-junk reading would require a different carrier construction.
    The candidate interpretation is independent of the interpreter. -/

namespace KoreLean.TermModel

inductive Term where
  | extra
  | token (sort : KSort) (spelling : String)
  | node (head : Head) (args : List Term)

def algebra (R : KSort → Term → Term → Prop) : Model where
  Val := Term
  carrier := fun _ _ => True
  rel := fun h xs z => z = Term.node h xs
  token := fun _ _ _ => False
  step := R

variable {sig : Signature} {c : Choice} {std : Standard}
  (R : KSort → Term → Term → Prop)

theorem sorted (sig : Signature) : (algebra R).Sorted sig :=
  ⟨fun _ _ => ⟨Term.extra, trivial⟩,
   fun _ _ _ _ _ _ _ _ _ => trivial,
   fun _ _ _ _ _ => trivial,
   fun _ _ _ _ => ⟨trivial, trivial⟩⟩

theorem functional (f : Operation) : (algebra R).Functional f := by
  constructor
  · exact fun xs _ => ⟨Term.node f.head xs, rfl⟩
  · intro xs _ y z hy hz
    change y = Term.node f.head xs at hy
    change z = Term.node f.head xs at hz
    exact hy.trans hz.symm

theorem injective (f : Operation) : (algebra R).Injective f := by
  intro xs ys _ _ z hx hy
  change z = Term.node f.head xs at hx
  change z = Term.node f.head ys at hy
  exact (Term.node.inj (hx.symm.trans hy)).2

theorem disjoint (f g : Operation) (hne : f.head.name ≠ g.head.name) :
    (algebra R).Disjoint f g := by
  rintro z ⟨xs, _, hx⟩ ⟨ys, _, hy⟩
  change z = Term.node f.head xs at hx
  change z = Term.node g.head ys at hy
  exact hne (congrArg Head.name (Term.node.inj (hx.symm.trans hy)).1)

theorem attributes (sig : Signature) (clear : unopposed sig = true) (reading : c Point.constructorMeaning.key = "no-confusion") :
    AttributeLaws sig c (algebra R) where
  presentation := Presentation.of_clear clear
  algebraic := Rulings.Algebra.of_clear clear
  functionBoundAt := fun _ f _ _ => (functional R f).2
  totalBound := fun _ f _ _ _ => (functional R f).1
  ctorTotal := fun _ f _ _ => (functional R f).1
  ctorCount := fun _ f _ _ _ => functional R f
  functional := fun _ f _ _ _ => TermModel.functional R f
  uniqueOutput := fun _ f _ _ _ => functional R f
  injective := fun _ f _ _ _ => TermModel.injective R f
  constructorTotal := fun _ f _ => (functional R f).1
  monoAt := fun f _ _ => injective R f
  apartAt := fun f g _ _ _ _ ne _ => disjoint R f g ne
  cover := by
    intro _ _ choice
    rw [reading] at choice
    rcases choice with impossible | ⟨impossible, _⟩
    · exact False.elim ((by decide : "no-confusion" ≠ "constructors-for-sort") impossible)
    · exact False.elim ((by decide : "no-confusion" ≠ "constructors-unless-equated") impossible)
  finite := by
    intro _ _ choice
    rw [reading] at choice
    exact False.elim ((by decide : "no-confusion" ≠ "constructors-for-sort") choice)

theorem text (clear : unopposed sig = true) (reading : c Point.constructorMeaning.key = "no-confusion")
    (hooks : std.hooks sig c (algebra R)) (extra : std.conventions sig c (algebra R)) :
    ModelsText std sig c (fun _ => 50) (algebra R) where
  sorted := sorted R sig
  attributes := attributes R sig clear reading
  sentences := by
    intro f hf ha
    rw [unopposed_no_assertion clear hf] at ha
    contradiction
  aliases := fun d l r mem => False.elim (unopposed_no_alias clear d l r mem)
  injections :=
    ⟨fun _ _ h => False.elim (unopposed_no_below clear h),
     fun _ _ h => False.elim (unopposed_no_below clear h),
     fun _ _ _ h => False.elim (unopposed_no_below clear h),
     fun _ _ h => False.elim (unopposed_no_below clear h),
     fun _ _ _ h => False.elim (unopposed_no_below clear h)⟩
  units := Units.of_clear clear
  builtin := hooks
  extra := extra

def base (std : Standard) (sig : Signature) (c : Choice) : Frame :=
  ⟨std, sig, c, algebra (fun _ _ _ => False), fun _ => 50⟩

/-- Fill in the steps by the permitted rule instances. All sorting,
    attribute, sentence and injection obligations are discharged here.
    A deployment must check its additional constraints on this candidate. -/
theorem model {x : Request} (clear : unopposed x.signature = true)
    (reading : c Point.constructorMeaning.key = "no-confusion")
    (assignment : ExtendsReadings c x.readings) (admissible : std.admissible c)
    (static : (base std x.signature c).StaticRules)
    (hooks : std.hooks x.signature c (base std x.signature c).maximal.M)
    (extra : std.conventions x.signature c (base std x.signature c).maximal.M) :
    P3 std x :=
  Frame.maximal_model static rfl rfl assignment admissible
    (text (base std x.signature c).Transition clear reading hooks extra)

end KoreLean.TermModel
