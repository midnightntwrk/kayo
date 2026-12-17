import KoreLean.Rulings.Algebra
import KoreLean.Rulings.SeparationProof

namespace KoreLean.Rulings.Algebra
open Exec Exec.Refute Exec.Normalize Exec.Guards Separation
variable {ctx : Context} {M : Model} {s : KSort} {ρ : Valuation M} {p q a b : Pat}

theorem typed (ok : checkedAt ctx s p = true) : Typed ctx.sig s p := by
  simpa [checkedAt,Typed] using ok

theorem diagonal_eq (h : Facts ctx M ρ) (laws : Laws ctx.sig M) (s : KSort) (p : Pat) :
    M.denotes ρ (diagonal ctx s p) = M.denotes ρ p := by
  unfold diagonal
  split
  next =>
    split
    next ok =>
      simp only [Bool.and_eq_true,beq_iff_eq,value] at ok
      obtain ⟨⟨⟨rfl,mark⟩,ha,one⟩,call⟩ := ok
      have ty := typed (Bool.and_eq_true_iff.mp ha).1
      exact (laws.idem _ _ mark ρ h.sorted _ ty
        (h.basis.single ρ h.sorted _ (Checked.of_patternOK ty.1 ty.2).2 one) (live h call).2).symm
    next => rfl
  next => rfl

theorem permuted (h : Facts ctx M ρ) (laws : Laws ctx.sig M)
    (ok : permute ctx s p q = true) : M.denotes ρ p = M.denotes ρ q := by
  unfold permute at ok
  split at ok
  next =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨comm,ta⟩,tb⟩,why⟩ := ok
    rcases why with rfl|rotate
    · exact laws.comm _ _ comm ρ h.sorted _ _ (typed ta) (typed tb)
    split at rotate
    next eq =>
      simp only [Bool.and_eq_true,beq_iff_eq] at rotate
      obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,assoc⟩,tx⟩,ty⟩,tyb⟩ := rotate
      subst_vars
      exact (laws.assoc _ _ assoc ρ h.sorted _ _ _ (typed tx) (typed ty) (typed tb)).trans
        ((laws.comm _ _ comm ρ h.sorted _ _ (typed tx) (typed tyb)).trans
          ((laws.assoc _ _ assoc ρ h.sorted _ _ _ (typed ty) (typed tb) (typed tx))))
    next => contradiction
  next => contradiction

theorem congruent_eq (h : Facts ctx M ρ) (laws : Laws ctx.sig M) {n}
    (ok : congruent ctx s n p q = true) : M.denotes ρ p = M.denotes ρ q := by
  induction n generalizing p q with
  | zero => exact permuted h laws ok
  | succ n ih =>
    simp only [congruent,Bool.or_eq_true] at ok
    rcases ok with same|step
    · exact permuted h laws same
    split at step
    next =>
      obtain ⟨eq,sub⟩ := Bool.and_eq_true_iff.mp step
      cases eq_of_beq eq
      have same := ih sub
      unfold Model.denotes at *
      funext z
      apply propext
      simp only [Model.app_unary,same]
    next => contradiction

theorem linked (h : Facts ctx M ρ) (laws : Laws ctx.sig M) (hp : checkedAt ctx s p = true)
    (mem : a ∈ link ctx s p) : M.denotes ρ a = M.denotes ρ p := by
  rcases List.mem_cons.mp mem with rfl|more
  · rfl
  rcases List.mem_cons.mp more with rfl|steps
  · exact (h.normal _ _ (checkedAt_sound hp)).symm
  obtain ⟨f,_,found⟩ := List.mem_filterMap.mp steps
  unfold across at found
  split at found
  next l r _ =>
    obtain ⟨hit,rest⟩ := Builtin.CheckedCall.guard_some found
    obtain ⟨claim,result⟩ := Builtin.CheckedCall.guard_some rest
    obtain ⟨v,hv⟩ := h.basis.model.nonempty s (h.basis.sort _ _ (checkedAt_sound hp))
    have same := (h.force _ _ claim v hv).2
    have eq : M.denotes ρ (diagonal ctx s l) = M.denotes ρ (diagonal ctx s r) := by
      rw [diagonal_eq h laws,diagonal_eq h laws]
      exact funext fun y => propext (same y)
    cases Option.some.inj result
    split
    next left => rw [← left]; exact eq.symm
    next ne => rw [← hit.resolve_left ne]; exact eq
  next => contradiction

theorem clash_impossible (h : Facts ctx M ρ) (laws : Laws ctx.sig M) (sep : Separates ctx M)
    (ok : clash ctx s p q = true) : False := by
  simp only [clash,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hp,hq⟩,bad⟩,hit⟩ := ok
  obtain ⟨a,ha,test⟩ := List.any_eq_true.mp hit
  obtain ⟨b,hb,same⟩ := List.any_eq_true.mp test
  have eq : M.denotes ρ p = M.denotes ρ q := by
    rw [← linked h laws hp ha,← linked h laws hq hb]
    split at same
    next equal => rw [eq_of_beq equal]
    next => exact congruent_eq h laws same
  rcases Bool.or_eq_true_iff.mp bad with dis|written
  · exact distinct h.basis sep (checkedAt_sound hp) (checkedAt_sound hq) dis ρ h.sorted
      fun y => Iff.of_eq (congrFun eq y)
  obtain ⟨v,st⟩ := Bool.and_eq_true_iff.mp written
  obtain ⟨ty,y,hy⟩ := live h v
  exact (h.force _ _ st y (ty _ hy)).2 ⟨hy,show M.denotes ρ q y by rwa [← eq]⟩

theorem unpair (h : Facts ctx M ρ) {g} (mono : M.Injective ⟨g,[s,s],s⟩)
    (ha : vertex ctx s a = true) (hb : vertex ctx s b = true)
    (hp : vertex ctx s p = true) (hq : vertex ctx s q = true)
    (same : Overlap M ρ (cell g a b) (cell g p q)) :
    Overlap M ρ a p ∧ Overlap M ρ b q := by
  obtain ⟨z,ab,pq⟩ := same
  obtain ⟨i,j,hi,hj,left⟩ := Model.app_binary.mp ab
  obtain ⟨k,l,hk,hl,right⟩ := Model.app_binary.mp pq
  rw [Head.subst_id] at left right
  have eq := mono [i,j] [k,l] ⟨(live h ha).1 _ hi,(live h hb).1 _ hj,trivial⟩
    ⟨(live h hp).1 _ hk,(live h hq).1 _ hl,trivial⟩ _ left right
  cases eq
  exact ⟨⟨i,hi,hk⟩,⟨j,hj,hl⟩⟩

theorem collision_impossible (h : Facts ctx M ρ) (laws : Laws ctx.sig M) (sep : Separates ctx M)
    {g} (ok : collision ctx s a b g = true) : False := by
  simp only [collision,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,dis⟩,inj⟩,prof⟩,sorts⟩,why⟩ := ok
  have mono := h.mono ⟨g,[s,s],s⟩ ⟨prof,sorts⟩ inj
  have ca := (Bool.and_eq_true_iff.mp ha).1
  have cb := (Bool.and_eq_true_iff.mp hb).1
  have overlap {x y} (hx : vertex ctx s x = true) (eq : M.denotes ρ x = M.denotes ρ y) :
      Overlap M ρ x y := by
    obtain ⟨z,hz⟩ := (live h hx).2
    exact ⟨z,hz,by rwa [← eq]⟩
  have meet : Overlap M ρ a b := by
    rcases why with ⟨comm,call⟩|⟨⟨⟨⟨⟨assoc,one⟩,aa⟩,ab⟩,left⟩,right⟩
    · exact (unpair h mono ha hb hb ha (overlap call
        (laws.comm _ _ comm ρ h.sorted _ _ (typed ca) (typed cb)))).1
    have first := overlap left (laws.assoc _ _ assoc ρ h.sorted _ _ _ (typed ca) (typed ca) (typed cb))
    obtain ⟨y,hy,hya⟩ := (unpair h mono aa hb ha ab first).1
    have second := overlap right (laws.assoc _ _ assoc ρ h.sorted _ _ _ (typed ca) (typed cb) (typed cb))
    obtain ⟨z,hz,hza⟩ := second
    obtain ⟨i,j,hi,hj,ij⟩ := Model.app_binary.mp hz
    obtain ⟨k,l,hk,hl,kl⟩ := Model.app_binary.mp hza
    rw [Head.subst_id] at ij kl
    have bb : M.carrier s l := by
      obtain ⟨m,n,hm,hn,rel⟩ := Model.app_binary.mp hl
      rw [Head.subst_id] at rel
      exact h.basis.model.symbols _ _ _ prof sorts [m,n]
        ⟨(live h hb).1 _ hm,(live h hb).1 _ hn,trivial⟩ _ rel
    have eq := mono [i,j] [k,l] ⟨(live h ab).1 _ hi,(live h hb).1 _ hj,trivial⟩
      ⟨(live h ha).1 _ hk,bb,trivial⟩ _ ij kl
    cases eq
    obtain ⟨v,hv⟩ := h.basis.single ρ h.sorted _ (checkedAt_sound ca).2 one
    have same := ((hv _).mp hya).trans ((hv _).mp hk).symm
    subst i
    exact (unpair h mono ha ha ha hb ⟨y,hy,hi⟩).2
  obtain ⟨z,hz,hz'⟩ := meet
  rcases Bool.or_eq_true_iff.mp dis with lr|rl
  · exact sep _ _ _ (checkedAt_sound ca) (checkedAt_sound cb) ρ h.sorted lr z hz hz'
  · exact sep _ _ _ (checkedAt_sound cb) (checkedAt_sound ca) ρ h.sorted rl z hz' hz

theorem observed_impossible (h : Facts ctx M ρ) (laws : Laws ctx.sig M) (sep : Separates ctx M)
    (eqs : Equations ctx M) (ok : observed ctx s p q = true) : False := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true] at test
  obtain ⟨_,⟨⟨ca,cb⟩,bad⟩,same⟩ := test
  have obs : Preserves ctx.sig M (observation ctx) :=
    (equationRoot h.basis sep eqs (guardDepth h.basis sep eqs {} 256 2)).thenDo (simplify h.basis sep)
  have left := obs _ _ (checkedAt_sound ca)
  have right := obs _ _ (checkedAt_sound cb)
  apply distinct h.basis sep left.checked right.checked bad ρ h.sorted
  rw [← left.meaning ρ h.sorted,← right.meaning ρ h.sorted,congruent_eq h laws same]
  exact fun _ => Iff.rfl

theorem impossible (h : Facts ctx M ρ) (laws : Laws ctx.sig M) (sep : Separates ctx M)
    (eqs : Equations ctx M) {es} (ok : citations ctx = some es) : False := by
  unfold citations at ok
  obtain ⟨_,ok⟩ := Builtin.CheckedCall.guard_some ok
  obtain ⟨w,found,_⟩ := Option.bind_eq_some_iff.mp ok
  have bad := List.find?_some found
  unfold supports at bad
  split at bad
  · exact clash_impossible h laws sep bad
  next i _ =>
    simp only [Bool.and_eq_true,beq_iff_eq] at bad
    obtain ⟨⟨⟨⟨⟨_,ca⟩,cb⟩,dis⟩,eq⟩,ground⟩ := bad
    obtain ⟨_,claim⟩ := h.claimed i ground
    rw [eq] at claim
    apply distinct h.basis sep (checkedAt_sound ca) (checkedAt_sound cb) dis ρ h.sorted
    rw [diagonal_eq h laws,diagonal_eq h laws]
    exact claim.2
  next i j _ =>
    split at bad
    next a p b q left right =>
      simp only [Bool.and_eq_true] at bad
      obtain ⟨⟨⟨⟨⟨hi,hj⟩,perm⟩,cp⟩,cq⟩,dis⟩ := bad
      obtain ⟨_,li⟩ := h.claimed i hi
      obtain ⟨_,rj⟩ := h.claimed j hj
      rw [left] at li
      rw [right] at rj
      apply distinct h.basis sep (checkedAt_sound cp) (checkedAt_sound cq) dis ρ h.sorted
      intro z
      exact (li.2 z).symm.trans ((Iff.of_eq (congrFun (permuted h laws perm) z)).trans (rj.2 z))
    next => contradiction
  · exact collision_impossible h laws sep bad
  rcases Bool.or_eq_true_iff.mp bad with direct|nested
  · exact observed_impossible h laws sep eqs direct
  obtain ⟨_,_,via⟩ := List.any_eq_true.mp nested
  exact observed_impossible h laws sep eqs (Bool.and_eq_true_iff.mp via).2
end KoreLean.Rulings.Algebra
