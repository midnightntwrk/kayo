import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.HookImages
open Builtin Collections Exec

variable {ctx : Context} {M : Model} {ρ : Valuation M} {p q : Pat}

theorem drop_sound (extra : Collapse.Extra ctx.sig ctx.readings M)
    (f : Collapse.Facts ctx M ρ) (ok : drop ctx p = some q) :
    M.denotes ρ p = M.denotes ρ q := by
  unfold drop at ok
  split at ok
  next s u t _ h arg =>
    split at ok
    next good =>
      cases Option.some.inj ok
      obtain ⟨rfl,live,input,mode,dom,key⟩ := good
      obtain ⟨_,ext,laws⟩ := extra.images
      obtain ⟨⟨i,hi⟩,typed⟩ := Collapse.vertex_sound f input
      obtain ⟨y,hy⟩ := laws.print (ext.of_selected mode) _ dom _ (named_sound key) i (typed i hi)
      funext z
      exact propext ⟨fun hz => hz.1,fun hz =>
        ⟨hz,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f live).2 z hz,
          y,Model.app_unary.mpr ⟨i,hi,by rwa [Head.subst_id]⟩⟩⟩
    next => contradiction
  next => contradiction

private theorem arg {ps xs} (args : M.denoteArgs KSort.var ρ ps xs) (mem : p ∈ ps) :
    Inhabits (M.denotes ρ p) := by
  induction ps generalizing xs with
  | nil => contradiction
  | cons u us ih =>
    rw [Model.denoteArgs] at args
    obtain ⟨i,is,_,hi,rest⟩ := args
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨_,hi⟩
    · exact ih rest later

private theorem empty_sound (extra : Collapse.Extra ctx.sig ctx.readings M)
    (mode : selected ctx.readings declaredSort = some "hook-carries")
    {n} (ok : empty ctx n p = true) (z) (hz : M.denotes ρ p z) : False := by
  induction n generalizing p z with
  | zero => contradiction
  | succ n ih =>
    cases p with
    | app h ps =>
      rw [empty] at ok
      split at ok
      next off =>
        obtain rfl := List.isEmpty_iff.mp off
        obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
        obtain ⟨dom,key⟩ := Bool.and_eq_true_iff.mp hit
        obtain ⟨k,found,scalar⟩ := Option.any_eq_true _ _ |>.mp dom
        obtain ⟨_,ext,laws⟩ := extra.images
        have rel := Model.app_nullary.mp hz
        rw [Head.subst_id] at rel
        exact laws.unit (ext.of_selected mode) _ k found (List.contains_iff_mem.mp scalar)
          _ (named_sound key) z rel
      next =>
        obtain ⟨_,mem,test⟩ := List.any_eq_true.mp ok
        rw [Model.denotes,Model.denote] at hz
        obtain ⟨_,args,_⟩ := hz
        obtain ⟨i,hi⟩ := arg args mem
        exact ih test i hi
    | _ => contradiction

theorem erase_sound (extra : Collapse.Extra ctx.sig ctx.readings M)
    {fs} (ok : erase ctx fs = true) (z) : M.unionOf ρ [] z ↔ M.unionOf ρ fs z := by
  unfold erase at ok
  split at ok
  · simp only [Bool.and_eq_true,beq_iff_eq] at ok
    simp [Model.unionOf]
    exact empty_sound extra ok.1.1 ok.2 z
  · contradiction

end KoreLean.Rulings.HookImages
