import KoreLean.Proofs.Normalize.Algebra
import KoreLean.Proofs.Normalize.Residual
import KoreLean.Proofs.Normalize.Total

namespace KoreLean.Exec.Normalize

open Guards
variable {ctx : Context} {M : Model} {ρ : Valuation M} {s : KSort} {p q : Pat}

private theorem two (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (ok : ctx.atMostTwo s = true) (a u c : M.Val)
    (ha : M.carrier s a) (hu : M.carrier s u) (hc : M.carrier s c)
    (au : a ≠ u) (uc : u ≠ c) : a = c := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next _ i _ j _ k _ =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne,Bool.or_eq_true] at test
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ti,tj⟩,tk⟩,ni⟩,nj⟩,nk⟩,ij⟩,ik⟩,jk⟩,law⟩ := test
    rcases law with law|law <;>
      have first := (b.stated _ _ law ρ sorted a ha).2 a (by simpa [ti,KSort.subst_id] using ha) <;>
      have second := first.2 u (by simpa [tj,KSort.subst_id] using hu) <;>
      have third := second.2 c (by simpa [tk,KSort.subst_id] using hc) <;>
      rcases third with xy|yz|xz
    all_goals first
      | exact False.elim (au (by simpa [Model.denote,nj,Valuation.put,jk] using (xy.2 a).mp (by simp [Model.denote,ni,Valuation.put,ij,ik])))
      | exact False.elim (uc (by simpa [Model.denote,nk,Valuation.put] using (yz.2 u).mp (by simp [Model.denote,nj,Valuation.put,jk])))
      | exact False.elim (uc (by simpa [Model.denote,nk,Valuation.put] using (yz.2 u).mpr (by simp [Model.denote,nj,Valuation.put,jk])))
      | simpa [Model.denote,nk,Valuation.put] using (xz.2 a).mp (by simp [Model.denote,ni,Valuation.put,ij,ik])
  next => contradiction

private theorem unique (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (ok : ctx.atMostOneSort s = true) (a u : M.Val)
    (ha : M.carrier s a) (hu : M.carrier s u) : a = u := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next _ i _ j _ _ _ _ =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at test
    obtain ⟨⟨⟨⟨⟨ti,tj⟩,ni⟩,nj⟩,ij⟩,law⟩ := test
    have first := (b.stated _ _ law ρ sorted a ha).2 a (by simpa [ti,KSort.subst_id] using ha)
    have second := first.2 u (by simpa [tj,KSort.subst_id] using hu)
    simpa [Model.denote,nj,Valuation.put] using
      (second.2 a).mp (by simp [Model.denote,ni,Valuation.put,ij])
  next => contradiction

private theorem live (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (ty : ctx.lawTyped s p = true) (yes : ctx.inhabited p = true) :
    ∃ v, M.carrier s v ∧ M.denotes ρ p v := by
  have hp := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
  obtain ⟨v,hv⟩ := b.inhabited _ sorted _ hp.2 yes
  exact ⟨v,by simpa only [KSort.subst_id] using (b.sorted sorted hp).inside v hv,hv⟩

theorem boundedConstant (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.boundedConstant := by
  intro t p hp
  unfold Context.boundedConstant
  split
  next h =>
    split
    next single =>
      rw [hp.1]
      dsimp only
      split
      next q _ hit =>
        have test := List.find?_some hit
        simp only [Bool.and_eq_true] at test
        obtain ⟨⟨⟨_,one⟩,ty⟩,ok⟩ := test
        have hq := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
        apply retain hp
        intro ρ sorted
        obtain ⟨a,ha⟩ := b.single _ sorted _ hp.2 (Bool.and_eq_true_iff.mp single).2
        obtain ⟨c,hc⟩ := b.single _ sorted _ hq.2 one
        have pa := (ha a).mpr rfl
        have qc := (hc c).mpr rfl
        have ca := (b.sorted sorted hp).inside _ pa
        have cc := (b.sorted sorted hq).inside _ qc
        rw [KSort.subst_id] at ca cc
        suffices eq : a = c by
          funext v
          exact propext ((ha v).trans (eq ▸ (hc v).symm))
        rcases Bool.or_eq_true_iff.mp ok with small|via
        · obtain ⟨bound,ex⟩ := Bool.and_eq_true_iff.mp small
          obtain ⟨⟨r,_⟩,_,yes⟩ := List.any_eq_true.mp ex
          simp only [Bool.and_eq_true] at yes
          obtain ⟨⟨⟨dis,other⟩,tr⟩,lr⟩ := yes
          obtain ⟨u,cu,ru⟩ := live b sorted tr lr
          have hr := Checked.of_patternOK (lawTyped tr).1 (lawTyped tr).2
          exact two b sorted bound a u c ca cu cc
            (fun eq => sep _ _ _ hp hr ρ sorted dis u (eq ▸ pa) ru)
            (fun eq => sep _ _ _ hr hq ρ sorted other u ru (eq.symm ▸ qc))
        · obtain ⟨d,_,via⟩ := List.any_eq_true.mp via
          simp only [Context.throughBound,Bool.and_eq_true,beq_iff_eq] at via
          obtain ⟨⟨⟨⟨⟨⟨⟨prof,inj⟩,ground⟩,bound⟩,left⟩,right⟩,tx⟩,ty⟩ := via
          obtain ⟨v,cv,hv⟩ := live b sorted tx left
          obtain ⟨w,cw,hw⟩ := live b sorted ty right
          obtain rfl := unique b sorted bound v w cv cw
          obtain ⟨x,hx,rx⟩ := Model.app_unary.mp hv
          obtain ⟨y,hy,ry⟩ := Model.app_unary.mp hw
          rw [Head.subst_id,(ha x).mp hx] at rx
          rw [Head.subst_id,(hc y).mp hy] at ry
          have mono := b.injective ⟨_,[t],d.result⟩ ⟨prof,ground⟩ inj
          exact (List.cons.inj (mono [a] [c] ⟨ca,trivial⟩ ⟨cc,trivial⟩ v rx ry)).1
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem oneSort (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) :
    ∀ n s, ctx.oneSort n s = true → ∀ u v, M.carrier s u → M.carrier s v → u = v := by
  intro n
  induction n with
  | zero =>
    intro s h
    simp [Context.oneSort] at h
  | succ n ih =>
    intro s h u v hu hv
    rw [Context.oneSort] at h
    simp only [Bool.or_eq_true] at h
    rcases h with (((((pair|seed)|listed)|bound)|only)|whole)|via
    · obtain ⟨f,_,test⟩ := List.any_eq_true.mp pair
      split at test
      next _ _ x y _ =>
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne,ne_eq] at test
        obtain ⟨⟨⟨⟨⟨ne,tx⟩,ty⟩,nx⟩,ny⟩,law⟩ := test
        have carU : M.carrier (x.ty.subst KSort.var) u := by rw [tx,KSort.subst_id]; exact hu
        have carV : M.carrier (y.ty.subst KSort.var) v := by rw [ty,KSort.subst_id]; exact hv
        have eq := (b.stated _ _ law _ ((sorted.put carU).put carV) u hu).2 u
        have differ : (x == y) = false := by simpa using ne
        have both : x = y ∨ u = v := by simpa [Model.denote,nx,ny,Valuation.put,differ] using eq
        exact both.resolve_left ne
      next => contradiction
    · obtain ⟨f,_,test⟩ := List.any_eq_true.mp seed
      split at test
      next _ _ x c _ =>
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at test
        obtain ⟨⟨⟨⟨tx,nx⟩,closed⟩,ty⟩,law⟩ := test
        have hc := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
        have value : ∀ w, M.carrier s w → M.denotes ρ c w := by
          intro w hw
          have car : M.carrier (x.ty.subst KSort.var) w := by
            rw [tx,KSort.subst_id]; exact hw
          have eq := (b.stated _ _ law _ (sorted.put car) w hw).2 w
          rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes hc.2) closed] at eq
          exact eq.mp (by simp [Model.denote,nx,Valuation.put])
        have back : ∀ w, M.carrier s w → ∀ y, M.denotes ρ c y → y = w := by
          intro w hw y hy
          have car : M.carrier (x.ty.subst KSort.var) w := by
            rw [tx,KSort.subst_id]; exact hw
          have eq := (b.stated _ _ law _ (sorted.put car) w hw).2 y
          rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes hc.2) closed] at eq
          simpa [Model.denote,nx,Valuation.put] using eq.mpr hy
        exact back v hv u (value u hu)
      next => contradiction
    · exact b.oneSort s (List.contains_iff_mem.mp listed) u v hu hv
    · exact unique b sorted bound u v hu hv
    · obtain ⟨c,found,single⟩ := (Option.any_eq_true _ _).mp only
      obtain ⟨_,nodes,all⟩ := b.only s c found ρ sorted
      obtain ⟨z,hz⟩ := b.single ρ sorted c nodes single
      exact ((hz u).mp (all u hu)).trans ((hz v).mp (all v hv)).symm
    · obtain ⟨f,_,test⟩ := List.any_eq_true.mp whole
      split at test
      next =>
        simp only [Bool.and_eq_true] at test
        obtain ⟨⟨⟨_,ty⟩,one⟩,law⟩ := test
        have hp := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
        exact b.atMostOne sorted hp one u v (b.stated _ _ law ρ sorted u hu)
          (b.stated _ _ law ρ sorted v hv)
      next => contradiction
    · obtain ⟨⟨h,t⟩,_,test⟩ := List.any_eq_true.mp via
      simp only [Bool.and_eq_true,beq_iff_eq] at test
      obtain ⟨⟨⟨⟨⟨prof,ground⟩,ty⟩,inj⟩,total⟩,rest⟩ := test
      have hp := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
      have image : ∀ w, M.carrier s w → ∃ y, M.carrier t y ∧ M.rel h [w] y := by
        intro w hw
        have car : M.carrier ((Context.holeVar s).ty.subst KSort.var) w := by
          rw [KSort.subst_id]; exact hw
        have sorted' := sorted.put car
        obtain ⟨y,hy⟩ := total_unary b sorted' hp total
          ⟨w,by simp [Model.denotes,Model.denote,Context.holeVar,Valuation.put]⟩
        have cy := (b.sorted sorted' hp).inside _ hy
        rw [KSort.subst_id] at cy
        obtain ⟨a,ha,ra⟩ := Model.app_unary.mp hy
        have eq : a = w := by
          simpa [Model.denotes,Model.denote,Context.holeVar,Valuation.put] using ha
        rw [Head.subst_id,eq] at ra
        exact ⟨y,cy,ra⟩
      obtain ⟨y,cy,ry⟩ := image u hu
      obtain ⟨z,cz,rz⟩ := image v hv
      obtain rfl := ih t rest y z cy cz
      have mono := b.injective ⟨h,[s],t⟩ ⟨prof,ground⟩ inj
      exact (List.cons.inj (mono [u] [v] ⟨hu,trivial⟩ ⟨hv,trivial⟩ y ry rz)).1

theorem sortValue (b : Basis ctx M) : Preserves ctx.sig M ctx.sortValue := by
  intro t p hp
  unfold Context.sortValue
  split
  next h args =>
    split
    next =>
      rw [hp.1]
      dsimp only
      split
      next test =>
        simp only [Bool.and_eq_true] at test
        obtain ⟨⟨_,bound⟩,single⟩ := test
        split
        next q _ hit =>
          have found := List.find?_some hit
          simp only [Bool.and_eq_true] at found
          obtain ⟨⟨_,one⟩,ty⟩ := found
          have hq := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
          apply retain hp
          intro ρ sorted
          obtain ⟨a,ha⟩ := b.single _ sorted _ hp.2 single
          obtain ⟨c,hc⟩ := b.single _ sorted _ hq.2 one
          have ca := (b.sorted sorted hp).inside _ ((ha a).mpr rfl)
          have cc := (b.sorted sorted hq).inside _ ((hc c).mpr rfl)
          rw [KSort.subst_id] at ca cc
          obtain rfl := oneSort b sorted _ _ bound a c ca cc
          funext v
          exact propext ((ha v).trans (hc v).symm)
        · exact .refl hp
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

/-- At each argument the head's values are the constant's. -/
theorem constantValue (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {h : Head} {l : Pat} {x : Var} (nx : x.isSet = false) (closed : l.closed = true)
    (tl : ctx.lawTyped s l = true)
    (law : ctx.statedAt s (.cmp .eq s s l (.app h [.var x])) = true)
    (v y : M.Val) (hv : M.carrier x.ty v) (hy : M.carrier s y) :
    M.rel h [v] y ↔ M.denotes ρ l y := by
  have hl := Checked.of_patternOK (lawTyped tl).1 (lawTyped tl).2
  have car : M.carrier (x.ty.subst KSort.var) v := by rw [KSort.subst_id]; exact hv
  have eq := (b.stated _ _ law _ (sorted.put car) y hy).2 y
  rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes hl.2) closed,Model.app_unary] at eq
  constructor
  · intro r
    exact eq.mpr ⟨v,by simp [Model.denote,nx,Valuation.put],by rw [Head.subst_id]; exact r⟩
  · intro value
    obtain ⟨a,ha,ra⟩ := eq.mp value
    have same : a = v := by simpa [Model.denote,nx,Valuation.put] using ha
    rw [Head.subst_id,same] at ra
    exact ra

theorem fixedCall (b : Basis ctx M) : Preserves ctx.sig M ctx.fixedCall := by
  intro t p hp
  unfold Context.fixedCall
  split
  next h a =>
    split
    next test =>
      simp only [Bool.and_eq_true] at test
      obtain ⟨_,alive⟩ := test
      split
      next l u found =>
        split
        next sort =>
          obtain ⟨s,x,tx,nx,closed,tl,_,law⟩ := constantHead found
          subst tx
          have nodes := ((Pat.every_app_iff _ _ _).mp hp.2).2 a (.head _)
          have ha : Checked ctx.sig [] x.ty a := ⟨eq_of_beq sort,nodes⟩
          apply retain_checked hp
          intro hq ρ sorted
          have st : s = t := Option.some.inj ((lawTyped tl).1.symm.trans hq.1)
          subst st
          funext y
          apply propext
          constructor
          · intro hy
            have cy := (b.sorted sorted hp).inside _ hy
            rw [KSort.subst_id] at cy
            obtain ⟨v,hv,r⟩ := Model.app_unary.mp hy
            have cv := (b.sorted sorted ha).inside _ hv
            rw [KSort.subst_id] at cv
            rw [Head.subst_id] at r
            exact (constantValue b sorted nx closed tl law v y cv cy).mp r
          · intro hy
            have cy := (b.sorted sorted hq).inside _ hy
            rw [KSort.subst_id] at cy
            obtain ⟨v,hv⟩ := b.inhabited _ sorted _ nodes alive
            have cv := (b.sorted sorted ha).inside _ hv
            rw [KSort.subst_id] at cv
            exact Model.app_unary.mpr ⟨v,hv,by
              rw [Head.subst_id]
              exact (constantValue b sorted nx closed tl law v y cv cy).mpr hy⟩
        · exact .refl hp
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem counterexample (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.counterexample := by
  intro t p hp
  unfold Context.counterexample
  split
  next a s p =>
    split
    next hit =>
      obtain ⟨⟨q,_⟩,_,yes⟩ := List.any_eq_true.mp hit
      simp only [Bool.and_eq_true] at yes
      obtain ⟨⟨ty,alive⟩,dis⟩ := yes
      have st : s = t := Option.some.inj hp.1
      subst t
      apply retain hp
      intro ρ sorted
      obtain ⟨v,cv,hv⟩ := live b sorted ty alive
      have hq := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
      funext z
      apply propext
      exact ⟨fun h => sep _ _ _ hp.test hq ρ sorted dis v
        (h.2 v (by rw [KSort.subst_id]; exact cv)) hv,False.elim⟩
    · exact .refl hp
  · exact .refl hp

theorem excludedValue (b : Basis ctx M) : Preserves ctx.sig M ctx.excludedValue := by
  intro t p hp
  unfold Context.excludedValue
  split
  next a s x h p =>
    split
    next test =>
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.any_eq_true] at test
      obtain ⟨⟨⟨nx,tx⟩,one⟩,_,_,yes⟩ := test
      split at yes
      next =>
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at yes
        obtain ⟨⟨⟨⟨⟨nu,ny⟩,ne⟩,tu⟩,ty⟩,law⟩ := yes
        have cp := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
        apply retain hp
        intro ρ sorted
        obtain ⟨v,hv⟩ := b.single _ sorted _ cp.2 one
        have cv := (b.sorted sorted cp).inside _ ((hv v).mpr rfl)
        have cx := (sorted x (by rw [tx,KSort.subst_id]; exact (Bool.and_eq_true_iff.mp law).1)).1
        rw [tx,KSort.subst_id] at cx
        have ca := cx
        rw [← tu] at ca
        rename_i u _ y _
        rw [← KSort.subst_id u.ty] at ca
        have no := (b.stated _ _ law _ ((sorted.put ca).put cv) _ cx).2
        funext z
        apply propext
        refine ⟨fun eq => no ⟨by rw [KSort.subst_id]; exact cx,fun w => ?_⟩,False.elim⟩
        have yes := eq.2 w
        rw [Model.app_unary] at yes ⊢
        simp [Model.denote,nu,ny,nx,Valuation.put,ne] at yes ⊢
        simp only [Model.denotes] at hv
        simpa only [hv,exists_eq_left] using yes
      next => contradiction
    · exact .refl hp
  · exact .refl hp

theorem closedMember (b : Basis ctx M) : Preserves ctx.sig M ctx.closedMember := by
  intro t p hp
  unfold Context.closedMember
  split
  next h arg args =>
    split
    next test =>
      obtain ⟨⟨_,closed⟩,single⟩ := (by simpa only [Bool.and_eq_true] using test)
      rw [hp.1]
      dsimp only
      split
      next q hit =>
        obtain ⟨f,_,ok⟩ := List.exists_of_findSome?_eq_some hit
        unfold Context.memberFact at ok
        split at ok
        next =>
          split at ok
          next checks =>
            cases Option.some.inj ok
            simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at checks
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,nx⟩,tx⟩,ac⟩,qc⟩,ta⟩,alive⟩,tq⟩,one⟩,_⟩,law⟩ := checks
            have ca := Checked.of_patternOK (lawTyped ta).1 (lawTyped ta).2
            have cq := Checked.of_patternOK (lawTyped tq).1 (lawTyped tq).2
            apply retain hp
            intro ρ sorted
            obtain ⟨v,cv,hv⟩ := live b sorted ta alive
            have car := cv
            rw [← tx] at car
            rename_i x _ _ _ _ _ _ _ _ _
            rw [← KSort.subst_id x.ty] at car
            have imp := (b.stated _ _ law _ (sorted.put car) _ cv).2
            have hyp := imp ⟨by rw [KSort.subst_id]; exact cv,v,
              by simp [Model.denote,nx,Valuation.put],
              by rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes ca.2) ac]; exact hv⟩
            obtain ⟨z,hz,hz'⟩ := hyp.2.2
            rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes hp.2) closed] at hz
            rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes cq.2) qc] at hz'
            obtain ⟨u,hu⟩ := b.single _ sorted _ hp.2 single
            obtain ⟨w,hw⟩ := b.single _ sorted _ cq.2 one
            have eq := ((hu z).mp hz).symm.trans ((hw z).mp hz')
            subst w
            funext y
            exact propext ((hu y).trans (hw y).symm)
          next => contradiction
        next => contradiction
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem twins_sound (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {l r : Pat}
    (ok : ctx.twins l r = true) : M.denotes ρ l = M.denotes ρ r := by
  unfold Context.twins at ok
  obtain ⟨_, ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨f, _, ok⟩ := List.any_eq_true.mp ok
  split at ok
  · obtain ⟨s, _, ok⟩ := List.any_eq_true.mp ok
    obtain ⟨t, _, ok⟩ := List.any_eq_true.mp ok
    split at ok
    next a j x u c k y v _ _ =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨shape, first⟩, second⟩ := ok
      have sortS : ctx.sig.sortOK [] s = true := by
        have h := first
        unfold Context.statedAt at h
        exact (Bool.and_eq_true_iff.mp h).1
      have sortT : ctx.sig.sortOK [] t = true := by
        have h := second
        unfold Context.statedAt at h
        exact (Bool.and_eq_true_iff.mp h).1
      obtain ⟨z, hz⟩ := b.model.nonempty s sortS
      obtain ⟨w, hw⟩ := b.model.nonempty t sortT
      have left := (b.stated _ _ first ρ sorted z hz).2
      have right := (b.stated _ _ second ρ sorted w hw).2
      funext e
      apply propext
      rcases shape with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · exact (left e).symm.trans (right e)
      · exact (left e).trans (right e).symm
    next => contradiction
  · contradiction

theorem twinEquality (b : Basis ctx M) : Preserves ctx.sig M ctx.twinEquality := by
  intro t p hp
  unfold Context.twinEquality
  split
  next a s l r =>
    split
    next ok =>
      apply retain hp
      intro ρ sorted
      have same := twins_sound b sorted ok
      funext z
      apply propext
      exact ⟨fun h => h.1, fun h => ⟨h, fun y => Iff.of_eq (congrFun same y)⟩⟩
    · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize
