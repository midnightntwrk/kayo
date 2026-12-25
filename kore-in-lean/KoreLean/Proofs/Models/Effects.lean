import KoreLean.Proofs.Models.Binders
import KoreLean.Proofs.Models.Views
import KoreLean.Proofs.Models.Float
import KoreLean.Proofs.Models.Overload

namespace KoreLean.Models.Binders
open Builtin Substitution Collections

/-- The active graph forces both replacement under a fresh binder and shadowing. -/
theorem effects {c : Choice} (ext : ExtendsReadings c rs) (ρ : Valuation model) :
    Effect model ρ operation.head (args "z") (.term (absTerm "z" "y")) ∧
    Effect model ρ operation.head (args "x") (.term (absTerm "x" "x")) := by
  have on : Substitution.selected c := ⟨ext _ _ (by decide),ext _ _ (by decide),ext _ _ (by decide)⟩
  have applyGraph := fun n => (subst c).substitution v dom on _ _ _ _ named (args n)
    (readyCall n).1 (readyCall n).2 rs ext
  exact ⟨applyGraph "z" _ (active (n := "z") rfl (by decide)) (by decide) ρ,
    applyGraph "x" _ (active (n := "x") rfl (by decide)) (by decide) ρ⟩

/-- The raw chain has no separate graph rule. The triangle gives the
    same substituted value for that spelling in the active model. -/
theorem chained {c : Choice} (ext : ExtendsReadings c rs) (ρ : Valuation model) :
    Effect model ρ operation.head [absTerm "z" "x",
      .app (injection mid item).head [.app (injection v mid).head [lit "y"]],up "x"]
      (.term (absTerm "z" "y")) := by
  have result := (effects ext ρ).1
  have eq := coherent "y" rfl ρ
  unfold Model.denotes at eq
  simp only [args,Effect,Model.denoteArgs,eq] at result ⊢
  exact result

end KoreLean.Models.Binders

namespace KoreLean.Models.Views
open Builtin Collections

theorem operations {c : Choice} (ext : ExtendsReadings c x.readings) (v w : model.Val) :
    (∀ z, ¬ model.rel (head "IO.time") [] z) ∧
    model.rel (head "FFI.free") [v] (mark "dotk") ∧
    model.rel (head "cat") [pack [v],pack [w]] (pack [v,w]) := by
  obtain ⟨dom,writer,time,tf,off,free,ff,unit,_⟩ := active
  have mode : c declaredSort.key = "hook-carries" := ext _ _ (by decide)
  exact ⟨(world c).empty dom (.inl mode) _ _ _ _ time (by decide) rfl tf off [] trivial,
    ((world c).unit dom writer _ _ _ free (by decide) rfl ff (.inl (.inl mode)) unit [v] ⟨trivial,trivial⟩ _).mpr rfl,
    rfl⟩

end KoreLean.Models.Views

namespace KoreLean.Models.Overload

theorem disjoint {c : Choice} (ext : ExtendsReadings c x.readings) :
    model.Disjoint (e.operation []) (a.operation []) := by
  obtain ⟨left,right,anywhere,loose,eligible,ctor,uneq,same,_⟩ := active
  apply (separation c).loose _ _ _ _ left right anywhere (ext _ _ (by decide)) _
    (ext _ _ (by decide)) eligible ctor uneq same
  rw [ext _ "overload-equal" (by decide)]
  exact loose

end KoreLean.Models.Overload
