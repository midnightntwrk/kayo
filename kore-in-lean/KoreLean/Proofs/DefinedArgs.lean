import KoreLean.Rulings.DefinedArgs
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.DefinedArgs
open Exec

variable {ctx : Context} {M : Model} {ρ : Valuation M} {p q : Pat}

theorem conditions_sound (sig : Signature) (s : KSort) (z : M.Val)
    (inside : Included (M.denotes ρ p) (M.carrier s)) (args : List Pat) :
    M.denotes ρ (conditions sig s p args) z ↔
      M.denotes ρ p z ∧ Inhabits (M.denoteArgs KSort.var ρ args) := by
  induction args with
  | nil => exact ⟨fun hz => ⟨hz,[],rfl⟩,And.left⟩
  | cons a args ih =>
    constructor
    · intro hit
      obtain ⟨hz,vs,rest⟩ := ih.mp hit.1
      obtain ⟨v,hv⟩ := hit.2.2
      exact ⟨hz,v::vs,v,vs,rfl,hv,rest⟩
    · rintro ⟨hz,_,v,vs,_,hv,rest⟩
      exact ⟨ih.mpr ⟨hz,vs,rest⟩,by rw [KSort.subst_id]; exact inside z hz,v,hv⟩

theorem reduce_sound (f : Collapse.Facts ctx M ρ) (ok : reduce ctx p = some q) :
    M.denotes ρ p = M.denotes ρ q := by
  unfold reduce at ok
  split at ok
  next s a _ t h args =>
    split at ok
    next good =>
      cases Option.some.inj ok
      obtain ⟨rfl,live,full,nodes,_⟩ := good
      obtain ⟨ts,u,pr,inputs,kids⟩ := Context.app_profile nodes
      have inside := (Collapse.vertex_sound f live).2
      funext z
      apply propext
      rw [conditions_sound _ _ _ inside]
      constructor
      · rintro ⟨hz,_,_,xs,hxs,_⟩
        exact ⟨hz,xs,hxs⟩
      · rintro ⟨hz,xs,hxs⟩
        obtain ⟨y,hy⟩ := f.total _ pr full xs (f.b.model.args_of_every _ _ kids inputs _ f.sorted xs hxs)
        exact ⟨hz,by rw [KSort.subst_id]; exact inside z hz,y,xs,hxs,by rwa [Head.subst_id]⟩
    next => contradiction
  next => contradiction

end KoreLean.Rulings.DefinedArgs
