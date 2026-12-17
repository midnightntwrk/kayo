import KoreLean.Builtins.World
import KoreLean.Backend
import KoreLean.Proofs.Generated.Model

/-! Without sort hooks the builtin operation graphs have no active
    profiles. Hookless token declarations are a separate case under
    t440. The guard deliberately excludes them as well. -/

namespace KoreLean.Builtin

def noDomains (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => decide (hookName? d.attrs = none ∧
        d.hasDomainValues = false)
    | .symbol d => !World.freeDecl d
    | _ => true

/-- A hookless token sort can still carry an infinite set of domain
    values. Only the lack of a sort hook is needed to discharge the
    inactive graphs for arithmetic, collections and conversions. -/
structure NoSortHooks (sig : Signature) : Prop where
  lookupHook : ∀ (n : String) (d : SortDecl), sig.sorts[n]? = some d → hookName? d.attrs = none

structure NoWorldHooks (sig : Signature) : Prop extends NoSortHooks sig where
  noFree : ∀ d, Sentence.symbol d ∈ sig.sentences → World.freeDecl d = false

structure NoDomains (sig : Signature) : Prop extends NoWorldHooks sig where
  noValues : ∀ (n : String) (d : SortDecl), sig.sorts[n]? = some d →
    d.hasDomainValues = false

variable {sig : Signature} {V : Sentence → Prop} {s : KSort} {c : Choice}

theorem NoDomains.lookup (h : NoDomains sig) (n : String) (d : SortDecl)
    (found : sig.sorts[n]? = some d) : hookName? d.attrs = none ∧
    d.hasDomainValues = false :=
  ⟨h.lookupHook n d found,h.noValues n d found⟩

theorem noDomains_sound (pr : sig.Presents V) (ok : noDomains sig = true) : NoDomains sig := by
  unfold noDomains at ok
  have both (n : String) (d : SortDecl) (found : sig.sorts[n]? = some d) :
      hookName? d.attrs = none ∧ d.hasDomainValues = false :=
    of_decide_eq_true (List.all_eq_true.mp ok _ ((pr.text _).mpr ((pr.sort _ _).mp found).1))
  exact ⟨⟨⟨fun n d found => (both n d found).1⟩,fun _ mem => Eq.mp (Bool.not_eq_true' _) (List.all_eq_true.mp ok _ mem)⟩,fun n d found => (both n d found).2⟩

namespace NoSortHooks

theorem domain (h : NoSortHooks sig) (s : KSort) : domainName? sig s = none := by
  cases s with
  | var _ => rfl
  | app n ts =>
    cases ts with
    | cons => rfl
    | nil =>
      cases found : sig.sorts[n]? with
      | none => simp [domainName?, found]
      | some d =>
        have absent := h.lookupHook n d found
        cases empty : d.params.isEmpty <;> simp [domainName?, found, guard, absent]

theorem impossible (h : NoSortHooks sig) {key : String} (found : domainName? sig s = some key) :
    False := by
  rw [h.domain s] at found
  contradiction

theorem interprets (h : NoSortHooks sig) (d : Domain) (M : Model) : Interprets d sig M :=
  fun _ _ found => False.elim (h.impossible found)

end NoSortHooks

theorem NoDomains.noToken (h : NoDomains sig) (s : KSort) : Text.hookless sig s = false := by
  cases s with
  | var _ => rfl
  | app n ts =>
    cases ts with
    | cons => rfl
    | nil =>
      cases found : sig.sorts[n]? with
      | none => simp [Text.hookless, found]
      | some d => simp [Text.hookless, found, (h.lookup n d found).2]

theorem NoSortHooks.noWidth (h : NoSortHooks sig) {w : Nat} : ¬ MInt.Width sig c s w := by
  rintro ⟨_, _, m, _, d, _, _, found, _, mark, _⟩
  rw [h.lookupHook m d found] at mark
  contradiction

/-- This excludes this particular candidate model only. Other models
    may interpret tokens. A bare symbol check would miss this obstruction. -/
theorem generated_token_obstruction (R : KSort → TermModel.Term → TermModel.Term → Prop)
    (reading : Text.oneToken c) (token : Text.hookless sig s = true) :
    ¬ Text.TokenLaws sig c (GeneratedModel.algebra sig R) := by
  intro laws
  obtain ⟨ops⟩ := laws.token reading s token
  exact (ops.literal "" (ops.encode "")).mpr rfl

/-- The absence of aliases in the checked fragment connects the host
    lookup to the declarations, even for attributed ordinary symbols. -/
theorem index_of_clear (pr : sig.Presents V) (clear : unopposed sig = true) : HookIndex sig := by
  intro n d found _
  obtain ⟨source, name⟩ := (pr.symbol _ _).mp found
  rcases source with sym | ⟨l, r, aliasSource⟩
  · exact ⟨Signature.mem_declarations.mpr ((pr.text _).mpr sym), name⟩
  · exact False.elim (unopposed_no_alias clear d l r ((pr.text _).mpr aliasSource))

theorem injections_of_clear (clear : unopposed sig = true) (M : Model) : M.InjectionLaws sig :=
  ⟨fun _ _ h => False.elim (unopposed_no_below clear h),
   fun _ _ h => False.elim (unopposed_no_below clear h),
   fun _ _ _ h => False.elim (unopposed_no_below clear h),
   fun _ _ h => False.elim (unopposed_no_below clear h),
   fun _ _ _ h => False.elim (unopposed_no_below clear h)⟩

end KoreLean.Builtin
