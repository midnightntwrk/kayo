import KoreLean.Rulings.SetCut
import KoreLean.Proofs.SetImage
import KoreLean.Proofs.Cut

namespace KoreLean.Rulings.SetCut
open Exec Builtin Builtin.Collections

variable {M : Model} {ctx : Context} {ρ : Valuation M} {t : KSort} {p q : Pat}
  {x : Request} {w : Frame} {std : Standard}

theorem powerset {r : Roles} (a : Collections.Algebra M .set r)
    (one : Refute.Unique M item) : SetImage.Two M r.sort := by
  have sameRows {xs ys : Rows M.Val} (rx : Ready .set (M.carrier item) xs)
      (ry : Ready .set (M.carrier item) ys) {x y} (hx : x ∈ xs) (hy : y ∈ ys) : x = y :=
    Prod.ext (one _ _ (rx x hx).1 (ry y hy).1) (one _ _ (rx x hx).2.1 (ry y hy).2.1)
  have short (z) (hz : M.carrier r.sort z) :
      z = a.pack [] ∨ ∃ e, Ready .set (M.carrier item) [e] ∧ z = a.pack [e] := by
    obtain ⟨xs,ready,good,rfl⟩ := a.generated z hz
    match xs with
    | [] => exact .inl rfl
    | [e] => exact .inr ⟨e,ready,rfl⟩
    | e::d::xs =>
      obtain rfl := sameRows ready ready (.head _) (.tail _ (.head _))
      simp [Valid] at good
  intro i j z hi hj hz ni nj
  rcases short i hi with rfl|⟨e,re,rfl⟩ <;> rcases short j hj with rfl|⟨d,rd,rfl⟩
  · rfl
  · rcases short z hz with rfl|⟨u,ru,rfl⟩
    · contradiction
    · exact False.elim (nj (by rw [sameRows rd ru (.head _) (.head _)]))
  · rcases short z hz with rfl|⟨u,ru,rfl⟩
    · contradiction
    · exact False.elim (ni (by rw [sameRows re ru (.head _) (.head _)]))
  · rw [sameRows re rd (.head _) (.head _)]

theorem tiny_sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) {η : Valuation w.M} (sorted : η.Sorted w.sig KSort.var)
    (test : tiny (Context.make x (Backend.runtime.host x)) t = true) : SetImage.Two w.M t := by
  have f := Collapse.facts support valid hw sorted
  rcases Bool.or_eq_true_iff.mp test with small|set
  · exact SetImage.two f small
  obtain ⟨role,cover⟩ := Bool.and_eq_true_iff.mp set
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp role
  have hooks : Backend.conversions.hooks x.signature w.choice w.M := support.laws hw
  obtain ⟨a⟩ := hooks.1.1.1.1.1.1.2.1.basic.ops hr
  rw [← (roles_sound hr).2]
  exact powerset a.toAlgebra (SetImage.covered_one valid hw f.b cover)

theorem spans_sound (f : Collapse.Facts ctx M ρ) (two : SetImage.Two M t)
    (test : spans ctx t p q = true) (z) (hz : M.carrier t z) :
    M.denotes ρ p z ∨ M.denotes ρ q z := by
  unfold spans at test
  split at test
  next i l _ r =>
    obtain ⟨_,_,hit⟩ := List.any_eq_true.mp test
    split at hit
    next u _ g _ x _ =>
      obtain ⟨rfl,elem,ty,prof,left,right,dis,law⟩ := of_decide_eq_true hit
      have inv (v) (hv : M.carrier u v) (y) :
          (∃ a, M.rel i [v] a ∧ M.rel g [a] y) ↔ y = v := by
        have sorted := f.sorted.put (x := x) (by rw [KSort.subst_id,ty]; exact hv)
        simpa [Model.app_unary,Head.subst_id,Model.elem_iff elem,Valuation.put] using
          (f.b.stated _ _ law _ sorted v hv).2 y
      obtain ⟨⟨v,hv⟩,lv⟩ := Collapse.vertex_sound f left
      obtain ⟨⟨y,hy⟩,ry⟩ := Collapse.vertex_sound f right
      obtain ⟨a,ia,ga⟩ := (inv v (lv v hv) v).mpr rfl
      obtain ⟨b,ib,gb⟩ := (inv y (ry y hy) y).mpr rfl
      have profile := Collapse.profiled prof
      have typed := f.b.model.symbols _ _ _ profile.1 profile.2
      by_cases az : a = z
      · subst z
        exact .inl (Model.app_unary.mpr ⟨v,hv,by rwa [Head.subst_id]⟩)
      by_cases bz : b = z
      · subst z
        exact .inr (Model.app_unary.mpr ⟨y,hy,by rwa [Head.subst_id]⟩)
      obtain rfl := two a b z (typed [v] ⟨lv v hv,trivial⟩ _ ia) (typed [y] ⟨ry y hy,trivial⟩ _ ib) hz az bz
      obtain rfl := (inv v (lv v hv) y).mp ⟨a,ia,gb⟩
      exact False.elim ((f.b.stated _ _ dis _ f.sorted y (lv y hv)).2 ⟨hv,hy⟩)
    next => contradiction
  next => contradiction

theorem sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) {η : Valuation w.M} (sorted : η.Sorted w.sig KSort.var)
    {fs : List Pat} {out : Pat} (ok : reduce (Context.make x (Backend.runtime.host x)) fs = some out)
    (z : w.M.Val) : w.M.denotes η out z ↔ w.M.unionOf η fs z := by
  have f := Collapse.facts support valid hw sorted
  unfold reduce at ok
  split at ok
  next =>
    obtain ⟨t,_,ok⟩ := CheckedCall.bind_some ok
    obtain ⟨pass,eq⟩ := CheckedCall.guard_some ok
    obtain ⟨rfl,size,left,right,test,live,inside,shape⟩ := of_decide_eq_true pass
    cases Option.some.inj eq
    have two := tiny_sound support valid hw sorted size
    obtain ⟨_,_,hit⟩ := List.any_eq_true.mp test
    split at hit
    next =>
      simp only [Bool.and_eq_true] at hit
      obtain ⟨⟨other,dis⟩,dis'⟩ := hit
      obtain ⟨⟨k,hk⟩,tk⟩ := Collapse.vertex_sound f other
      obtain ⟨⟨j,hj⟩,tj⟩ := Collapse.vertex_sound f right
      have neq := fun (a) ha => (f.b.stated _ _ dis _ f.sorted a
        ((Collapse.vertex_sound f left).2 a ha)).2
      have nj : j ≠ k := by
        rintro rfl
        exact (f.b.stated _ _ dis' _ f.sorted j (tj j hj)).2 ⟨hj,hk⟩
      rw [shape]
      simp only [Model.unionOf,List.mem_cons,List.not_mem_nil,or_false,exists_eq_or_imp,exists_eq_left]
      obtain ⟨y,hy⟩ := (Collapse.vertex_sound f live).1
      constructor
      · intro hu
        obtain ⟨a,ha,r⟩ := Model.app_unary.mp hy
        have eq := two a j k ((Collapse.vertex_sound f left).2 a ha) (tj j hj) (tk k hk)
          (by rintro rfl; exact neq _ ha ⟨ha,hk⟩) nj
        subst a
        exact .inr ⟨hu,by rw [KSort.subst_id]; exact (Collapse.vertex_sound f inside).2 z hu,
          y,hy,Model.app_unary.mpr ⟨j,hj,r⟩⟩
      · rintro (⟨hz,_,neg⟩|h)
        · obtain ⟨a,ha,r⟩ := Model.app_unary.mp hz
          have eq := two a j k ((Collapse.vertex_sound f left).2 a ha) (tj j hj) (tk k hk)
            (by rintro rfl; exact neq _ ha ⟨ha,hk⟩) nj
          subst a
          exact False.elim (neg (Model.app_unary.mpr ⟨j,hj,r⟩))
        · exact h.1
    next => contradiction
  next =>
    obtain ⟨t,_,ok⟩ := CheckedCall.bind_some ok
    obtain ⟨pass,eq⟩ := CheckedCall.guard_some ok
    obtain ⟨rfl,rfl,size,left,test,live,inside,shape⟩ := of_decide_eq_true pass
    cases Option.some.inj eq
    rw [shape]
    refine Cut.partition_sound (Collapse.vertex_sound f live).1 (Collapse.vertex_sound f inside).2 ?_
    intro y hy
    obtain ⟨a,ha,r⟩ := Model.app_unary.mp hy
    rcases spans_sound f (tiny_sound support valid hw sorted size) test a
        ((Collapse.vertex_sound f left).2 a ha) with l|l
    · exact .inl (Model.app_unary.mpr ⟨a,l,r⟩)
    · exact .inr (Model.app_unary.mpr ⟨a,l,r⟩)
  next => contradiction

end KoreLean.Rulings.SetCut
