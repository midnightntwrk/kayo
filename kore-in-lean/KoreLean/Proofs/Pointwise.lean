import KoreLean.Rulings.Pointwise
import KoreLean.Proofs.Structural.Collapse

namespace KoreLean.Rulings.Pointwise
open Exec Exec.Guards Builtin

variable {ctx : Context} {M : Model} {ρ : Valuation M} {p q : Pat} {h : Head}

theorem narrow_sound (f : Collapse.Facts ctx M ρ) {g : Formula}
    (ok : narrow ctx h g = some p) : M.denotes ρ (.app h []) = M.denotes ρ p := by
  unfold narrow at ok
  split at ok
  next s v _ _ x k _ _ =>
    split at ok
    next good =>
      cases Option.some.inj ok
      obtain ⟨elem,pc,pk,sep,full,live,single,law⟩ := good
      have cp := Collapse.profiled pc
      have kp := Collapse.profiled pk
      have apart := f.disjoint _ _ cp kp rfl sep
      have into (z) (hz : M.rel h [] z) : M.denotes ρ p z := by
        have cz := f.b.model.symbols _ _ _ cp.1 cp.2 [] trivial z hz
        rcases f.b.stated _ _ law _ f.sorted z cz with yes|⟨i,ci,hit⟩|no
        · exact yes
        · obtain ⟨j,hj,rel⟩ := Model.app_unary.mp hit
          have eq : j = i := by simpa [Valuation.put] using (Model.elem_iff elem).mp hj
          rw [KSort.subst_id] at ci
          rw [Head.subst_id,eq] at rel
          exact False.elim (apart z ⟨[],trivial,hz⟩ ⟨[i],⟨ci,trivial⟩,rel⟩)
        · contradiction
      obtain ⟨a,ha⟩ := f.total _ cp full [] trivial
      obtain ⟨u,one⟩ := f.b.single _ f.sorted _ (Refute.checkedAt_sound
        (Bool.and_eq_true_iff.mp live).1).2 single
      funext z
      apply propext
      rw [Model.denotes,Model.app_nullary,Head.subst_id]
      exact ⟨into z,fun h => ((one a).mp (into a ha)).trans ((one z).mp h).symm ▸ ha⟩
    next => contradiction
  next => contradiction

theorem projection_sound (f : Collapse.Facts ctx M ρ)
    (ok : ctx.sig.axioms.any (projection ctx h p q) = true) :
    M.denotes ρ (.app h [p,q]) = M.denotes ρ p := by
  obtain ⟨_,_,hit⟩ := List.any_eq_true.mp ok
  unfold projection at hit
  split at hit
  next _ _ s _ _ x y _ _ =>
    obtain ⟨_,ex,ey,ne,tx,closed,one,l,r,law⟩ := of_decide_eq_true hit
    obtain ⟨i,hi⟩ := f.b.single ρ f.sorted _ (Refute.checkedAt_sound
      (Bool.and_eq_true_iff.mp l).1).2 one
    have pi := (hi i).mpr rfl
    have ci := (Collapse.vertex_sound f l).2 i pi
    have fit : M.carrier (s.subst KSort.var) i := by rwa [KSort.subst_id]
    obtain ⟨⟨a,ha⟩,typed⟩ := Collapse.vertex_sound f r
    have point (j) (hj : M.denotes ρ q j) (z) : M.rel h [i,j] z ↔ M.denotes ρ p z := by
      let η := (ρ.put x i).put y j
      have hη : η.Sorted ctx.sig KSort.var :=
        (f.sorted.put (by rwa [tx])).put (by rw [KSort.subst_id]; exact typed j hj)
      have fixed : M.denotes η p = M.denotes ρ p :=
        Model.denote_closed _ _ _ (P1.binderKinds_of_patternOK
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp l).1).2) closed
      have test (u) : M.denotes η (.var x) u ↔ M.denotes η p u ∧
          M.denotes η (.bind .all s y (.test .ceil y.ty s (.var y))) u := by
        rw [fixed,hi]
        have val : M.denotes η (.var x) u ↔ u = i := by
          simp [Model.denotes,Model.elem_iff ex,η,Valuation.put,ne]
        rw [val]
        refine ⟨fun eq => ⟨eq,?_⟩,fun h => h.1⟩
        subst u
        exact ⟨fit,fun k _ => ⟨fit,k,(Model.elem_iff ey).mpr (by simp [Valuation.put])⟩⟩
      have eq := ((f.b.stated _ _ law η hη i ci).2 ⟨fit,test⟩).2 z
      change M.denotes η (.app h [.var x,.var y]) z ↔ M.denotes η p z at eq
      rw [fixed,Model.denotes,Model.app_binary,Head.subst_id] at eq
      simpa [Model.elem_iff ex,Model.elem_iff ey,η,Valuation.put,ne] using eq
    funext z
    apply propext
    rw [Model.denotes,Model.app_binary,Head.subst_id]
    constructor
    · rintro ⟨k,j,hk,hj,rel⟩
      rw [(hi k).mp hk] at rel
      exact (point j hj z).mp rel
    · exact fun h => ⟨_,_,pi,ha,(point a ha z).mpr h⟩
  next => contradiction

variable {x : Request} {std : Standard} {w : Frame}
private abbrev context (x : Request) := Context.make x (Backend.runtime.host x)

theorem root_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) : Normalize.Preserves x.signature w.M (root (context x)) := by
  intro s p hp
  unfold root
  split
  next =>
    split
    next _ hit =>
      obtain ⟨_,_,ok⟩ := List.exists_of_findSome?_eq_some hit
      apply Normalize.retain (ctx := context x) hp
      intro η sorted
      exact narrow_sound (Collapse.facts (ρ := η) support valid hw (by rwa [hw.2.1])) ok
    next => exact .refl hp
  next =>
    split
    next ok =>
      apply Normalize.retain (ctx := context x) hp
      intro η sorted
      exact projection_sound (Collapse.facts (ρ := η) support valid hw (by rwa [hw.2.1])) ok
    next => exact .refl hp
  next => exact .refl hp

theorem reduce_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) {η : Valuation w.M} (sorted : η.Sorted w.sig KSort.var)
    (hit : reduce (context x) p = some q) : w.M.denotes η p = w.M.denotes η q := by
  unfold reduce at hit
  obtain ⟨nodes,hit⟩ := CheckedCall.guard_some hit
  obtain ⟨s,ty,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨_,eq⟩ := CheckedCall.guard_some hit
  cases Option.some.inj eq
  have done := (root_sound support valid hw).bottomUp s p ⟨ty,(Bool.and_eq_true_iff.mp nodes).2⟩
  have b := Backend.runtime_sound.basis support valid w hw
  rw [hw.2.1] at sorted
  exact (done.trans (Normalize.of_basis valid hw b _ _ done.checked)).meaning η sorted

end KoreLean.Rulings.Pointwise
