import Spec.Rulings
import Proofs.Fold

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open KayoSpec
namespace KoreProofs

def ToldInert : KoreSentence → Prop
  | .Import _ _ | .SortDecl _ _ _ | .HookedSortDecl _ _ _ | .AliasDecl _ _ _ _ _ _
  | .Claim _ _ _ => True
  | .Axiom _ _ attrs => __kayo_fn_simplification_attr attrs = .ok true
  | .SymbolDecl _ _ _ _ | .HookedSymbolDecl _ _ _ _ => False

variable {σ τ ε α β : Type}

theorem foldlM_skip_prog (step : β → α → KayoBody Unit Unit Empty β) (s : α) (a b : List α)
    (init : β) (hs : ∀ acc, step acc s = pure acc) :
    (a ++ s :: b).foldlM step init = (a ++ b).foldlM step init :=
  foldlM_skip (fun _ _ => rfl) step s hs a b init

theorem foldlM_skip_id (step : β → α → Id β) (s : α) (a b : List α) (init : β)
    (hs : ∀ acc, step acc s = pure acc) :
    (a ++ s :: b).foldlM step init = (a ++ b).foldlM step init :=
  foldlM_skip (fun _ _ => rfl) step s hs a b init

theorem prog_lift_ok (a : α) : (KayoProg.lift (.ok a) : KayoProg σ τ ε α) = pure a := rfl

macro "skip_fold" : tactic =>
  `(tactic| (intro acc; show _ = pure acc; cases acc <;> with_unfolding_all exact id rfl))

theorem axiom_bodies_skip {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence) :
    __kayo_fn_axiom_bodies (a ++ s :: b) = __kayo_fn_axiom_bodies (a ++ b) := by
  cases s <;> simp only [ToldInert] at hs
  case Axiom vs body attrs =>
    simp only [__kayo_fn_axiom_bodies, prog_pure_bind]
    rw [foldlM_skip_prog]
    intro acc
    simp only [hs, prog_lift_ok, prog_pure_bind, ↓reduceIte]
  all_goals
    simp (disch := skip_fold) only [__kayo_fn_axiom_bodies, prog_pure_bind, foldlM_skip_prog]

theorem units_of_skip {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence) :
    __kayo_fn_units_of (a ++ s :: b) = __kayo_fn_units_of (a ++ b) := by
  simp only [__kayo_fn_units_of, pure_bind]
  rw [foldlM_skip_id]
  cases s <;> simp only [ToldInert] at hs <;> skip_fold

theorem covering_values_skip {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence) :
    __kayo_fn_covering_values (a ++ s :: b) = __kayo_fn_covering_values (a ++ b) := by
  funext bodies
  simp only [__kayo_fn_covering_values, pure_bind]
  rw [foldlM_skip_id]
  cases s <;> simp only [ToldInert] at hs <;> skip_fold

theorem sole_member_sets_skip {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence) :
    __kayo_fn_sole_member_sets (a ++ s :: b) = __kayo_fn_sole_member_sets (a ++ b) := by
  funext bodies
  simp only [__kayo_fn_sole_member_sets, units_of_skip hs]

theorem unread_generator_skip {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence) :
    __kayo_fn_unread_generator (a ++ s :: b) = __kayo_fn_unread_generator (a ++ b) := by
  funext bodies
  simp only [__kayo_fn_unread_generator, prog_pure_bind]
  rw [foldlM_skip_prog]
  · congr 2
    funext ofany
    rw [foldlM_skip_prog]
    · congr 1
      funext unital
      congr 1
      funext covers
      congr 1
      funext both
      cases both
      · rw [foldlM_skip_prog]
        cases s <;> simp only [ToldInert] at hs <;> skip_fold
      · rfl
    · cases s <;> simp only [ToldInert] at hs <;> skip_fold
  · cases s <;> simp only [ToldInert] at hs <;> skip_fold

theorem hook_valued_skip {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence) :
    __kayo_fn_hook_valued (a ++ s :: b) = __kayo_fn_hook_valued (a ++ b) := by
  funext bodies
  simp only [__kayo_fn_hook_valued, prog_pure_bind]
  rw [foldlM_skip_prog]
  · congr 2
    funext hooked
    rw [foldlM_skip_prog]
    cases s <;> simp only [ToldInert] at hs <;> skip_fold
  · cases s <;> simp only [ToldInert] at hs <;> skip_fold

theorem told_skip {s : KoreSentence} (hs : ToldInert s) (a b : List KoreSentence) (e : KoreEnd) :
    __kayo_fn_told (a ++ s :: b) e = __kayo_fn_told (a ++ b) e := by
  simp only [__kayo_fn_told, axiom_bodies_skip hs, unread_generator_skip hs,
    sole_member_sets_skip hs, covering_values_skip hs, hook_valued_skip hs]

end KoreProofs
