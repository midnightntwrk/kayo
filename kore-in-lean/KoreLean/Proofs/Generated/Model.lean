import KoreLean.Proofs.Generated.Carrier
import KoreLean.Proofs.ValiditySpecSorting

namespace KoreLean

open P1.Spec

/-- Both endpoints of every permitted edge are sorted. This uses only
    the input frame, with no assumption that it already realizes the rules. -/
theorem Frame.transition_sorted_of_source {w : Frame} {d : Definition} {root : String}
    (hm : w.M.Sorted w.sig) (valid : P1.Valid d) (pr : w.sig.Presents (d.Visible root)) :
    ∀ s a b, w.Transition s a b → w.M.carrier s a ∧ w.M.carrier s b := by
  have wf := (P1.Spec.valid_iff d).mp valid
  rintro s a b ⟨r, σ, η, _, ⟨hr, ground, eq, sorted, lhs⟩, rhs⟩
  have visible := (pr.text _).mp (Signature.mem_axioms.mp (rule_origin hr))
  have nodes := wf.axiom_nodes visible
  change Under (fun _ => TypingRule (d.Visible root) r.params) []
    (.bin .rewrites r.ty r.writtenLeft r.rhs) at nodes
  cases nodes with
  | node head children =>
    rw [← eq]
    have left := Rule.source_lhs wf pr hr
    exact ⟨hm.of_nodes pr (wf.profileBounds root) ground left.2.1 left.2.2 sorted a lhs,
      hm.of_nodes pr (wf.profileBounds root) ground
        (p := r.rhs) (children r.rhs (.tail _ (.head _))) head.2.2 sorted b rhs⟩

namespace GeneratedModel

open TermModel (Term)

def constructors (sig : Signature) : Bool :=
  sig.declarations.all fun d => bare d.attrs "constructor"

variable {sig : Signature} {V : P1.Spec.Context} {c : Choice} {std : Standard}

theorem constructor_of_profile (pr : sig.Presents V) (clear : unopposed sig = true)
    (ctors : constructors sig = true) {h : Head} {ts : List KSort} {s : KSort}
    (profile : sig.profile? h = some (ts, s)) (ground : h.sorts.all (sig.sortOK []) = true) :
    isConstructor sig ⟨h, ts, s⟩ := by
  obtain ⟨d, ⟨source, name⟩, arity, inputs, result⟩ := (profile_iff pr _ _ _).mp profile
  have mem : d ∈ sig.declarations := by
    rcases source with sym | ⟨l, r, aliasSource⟩
    · exact Signature.mem_declarations.mpr ((pr.text _).mpr sym)
    · exact False.elim (unopposed_no_alias clear d l r ((pr.text _).mpr aliasSource))
  unfold constructors at ctors
  refine ⟨d, ⟨mem, arity.symm, ground, ?_⟩, List.all_eq_true.mp ctors d mem⟩
  change (⟨h, ts, s⟩ : Operation) = d.operation h.sorts
  rw [← inputs, ← result, KSort.substList_map]
  unfold SymbolDecl.operation
  rw [name]

theorem sorted (pr : sig.Presents V) (clear : unopposed sig = true)
    (ctors : constructors sig = true) (seed : Seeded sig) (R : KSort → Term → Term → Prop)
    (steps : ∀ s a b, R s a b → Built sig s a ∧ Built sig s b) :
    (algebra sig R).Sorted sig where
  nonempty := seed
  symbols := by
    intro h ts s profile ground xs typed z hz
    have ctor := constructor_of_profile pr clear ctors profile ground
    obtain ⟨arity, children⟩ := typed_iff.mp typed
    change z = Term.node h xs at hz
    rw [hz]
    exact Built.node (f := ⟨h, ts, s⟩) ctor arity children
  tokens := fun _ _ _ _ impossible => False.elim impossible
  steps := steps

def base (std : Standard) (sig : Signature) (c : Choice) : Frame :=
  ⟨std, sig, c, algebra sig (fun _ _ _ => False), fun _ => 50⟩

theorem text (clear : unopposed sig = true) (R : KSort → Term → Term → Prop)
    (well : (algebra sig R).Sorted sig) (hooks : std.hooks sig c (algebra sig R))
    (extra : std.conventions sig c (algebra sig R)) : ModelsText std sig c (fun _ => 50) (algebra sig R) where
  sorted := well
  attributes := attributes sig R c clear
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

/-- The initial empty step relation supplies sorted denotations for both
    sides of every rule. Maximal completion then preserves sorting. The
    hook and deployment obligations concern the completed model itself. -/
theorem model {x : Request} (valid : P1.Valid x.definition)
    (clear : unopposed x.signature = true) (ctors : constructors x.signature = true)
    (seed : Seeded x.signature)
    (assign : ExtendsReadings c x.readings) (allowed : std.admissible c)
    (static : (base std x.signature c).StaticRules)
    (hooks : std.hooks x.signature c (base std x.signature c).maximal.M)
    (extra : std.conventions x.signature c (base std x.signature c).maximal.M) :
    P3 std x := by
  let w := base std x.signature c
  have pr := valid.requestPresents x
  have empty : w.M.Sorted w.sig := sorted pr clear ctors seed (fun _ _ _ => False)
    (fun _ _ _ h => False.elim h)
  have steps := Frame.transition_sorted_of_source (w := w) (root := x.root) empty valid (valid.requestPresents x)
  have doneSorted := sorted pr clear ctors seed w.Transition steps
  exact Frame.maximal_model static rfl rfl assign allowed
    (text clear w.Transition doneSorted hooks extra)

end GeneratedModel
end KoreLean
