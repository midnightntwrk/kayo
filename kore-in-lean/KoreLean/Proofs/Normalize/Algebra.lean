import KoreLean.Proofs.Normalize.Quantified
import KoreLean.Proofs.Normalize.Split
import KoreLean.Proofs.Match.Tree

namespace KoreLean.Exec.Normalize
open Guards Rulings.Algebra
variable {ctx : Context} {M : Model}

theorem lawTyped {s : KSort} {p : Pat} (h : ctx.lawTyped s p = true) : Typed ctx.sig s p := by
  simpa [Context.lawTyped,Typed] using h

theorem commute (b : Basis ctx M) : Preserves ctx.sig M ctx.commute := by
  intro s p hp
  unfold Context.commute
  split
  next h x y =>
    split
    next t _ =>
      split
      next ok =>
        simp only [Bool.and_eq_true] at ok
        apply retain hp
        exact fun ρ sorted => b.algebraic.comm _ _ ok.1.1.2 ρ sorted _ _
          (lawTyped ok.1.2) (lawTyped ok.2)
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem associate (b : Basis ctx M) : Preserves ctx.sig M ctx.associate := by
  intro s p hp
  unfold Context.associate
  split
  next h g x y z =>
    split
    next t _ =>
      split
      next ok =>
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨⟨⟨⟨rfl,_⟩,mark⟩,a⟩,d⟩,e⟩ := ok
        apply retain hp
        exact fun ρ sorted => b.algebraic.assoc _ _ mark ρ sorted _ _ _
          (lawTyped a) (lawTyped d) (lawTyped e)
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem idempotent (b : Basis ctx M) (view : Bool) : Preserves ctx.sig M (ctx.idempotent view) := by
  intro s p hp
  unfold Context.idempotent
  split
  next h x y =>
    split
    next t _ =>
      split
      next ok =>
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨⟨⟨rfl,mark⟩,a⟩,one⟩,live⟩ := ok
        apply retain hp
        intro ρ sorted
        have ty := lawTyped a
        exact b.algebraic.idem _ _ mark ρ sorted _ ty
          (b.single ρ sorted _ (Checked.of_patternOK ty.1 ty.2).2 one)
          (b.inhabited ρ sorted _ hp.2 live)
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem projection (b : Basis ctx M) {e : Equation} {p q : Pat}
    (law : Justified ctx.sig M e) (hit : ctx.projects e p q = true) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → M.denotes ρ p = M.denotes ρ q := by
  obtain ⟨t,_,valid,_⟩ := law
  unfold Context.projects at hit
  split at hit
  next x rhs =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hit
    obtain ⟨⟨⟨⟨⟨⟨no,elem⟩,one⟩,ty⟩,nodes⟩,free⟩,eq⟩ := hit
    intro ρ sorted
    obtain ⟨u,only⟩ := b.single ρ sorted q nodes one
    have hu := b.model.of_every q _ nodes ty ρ sorted u ((only u).mpr rfl)
    have den : M.denotes ρ q = fun v => v = u := funext fun v => propext (only v)
    rw [← eq, assigned_open elem free den, valid _ (sorted.put (by rw [KSort.subst_id]; exact hu))
      (fun _ h => by rw [no] at h; contradiction), rhs, den]
    simp [Model.denotes, Model.denote, Valuation.put, elem]
  · contradiction

theorem projectOperand (b : Basis ctx M)
    (laws : ∀ (n : String) entries, ctx.info.equations[n]? = some entries →
      ∀ eqn ∈ entries, Justified ctx.sig M eqn) : Preserves ctx.sig M ctx.projectOperand := by
  intro s p hp
  unfold Context.projectOperand
  split
  next h args =>
    split
    next es found =>
      split
      next q hit =>
        have ok := List.find?_some hit
        obtain ⟨e,mem,test⟩ := List.any_eq_true.mp ok
        exact retain hp (projection b (laws _ _ found e mem) test)
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem generatedValue (b : Basis ctx M) : Preserves ctx.sig M ctx.generatedValue := by
  intro t p hp
  unfold Context.generatedValue
  split
  next single =>
    rw [hp.1]
    dsimp only
    split
    next d found =>
      have ok := List.find?_some found
      simp only [Context.generatesOne,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,params⟩,_⟩,mark⟩,one⟩,ty⟩,all⟩,cover⟩,on⟩,ctor⟩,gen⟩ := ok
      obtain ⟨c,ext,attr⟩ := b.attributes
      have dec : Declared ctx.sig d (d.operation []) :=
        ⟨List.mem_of_find?_eq_some found, by simp [SymbolDecl.operation,params],rfl,rfl⟩
      have finite := (attr.presentation on _ ⟨d,dec,stableConstructor.sound mark _⟩).finite
        (ext.of_selected ctor) (ext.of_selected gen) t cover
      apply retain hp
      intro ρ sorted
      let e := Pat.app ⟨d.name,[]⟩ []
      obtain ⟨a,ha⟩ := b.single ρ sorted e (Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2).2 one
      obtain ⟨z,hz⟩ := b.single ρ sorted p hp.2 (Bool.and_eq_true_iff.mp single).2
      have inside := (b.sorted sorted hp).inside z ((hz z).mpr rfl)
      rw [KSort.subst_id] at inside
      have atE : M.denotes ρ e z := by
        apply finite z inside (fun s v => s = t → M.denotes ρ e v) _ _ rfl
        · exact fun s _ no eq => False.elim (no (eq.symm ▸ cover))
        · rintro _ ⟨g,mem,yes,rfl⟩ xs typed ih v rel (eq : g.result = t)
          have closes := List.all_eq_true.mp all g mem
          simp only [Context.closesAt,yes,eq,bne_self_eq_false,Bool.not_true,
            Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at closes
          change M.TypedArgs g.args xs at typed
          change ∀ pair ∈ g.args.zip xs, pair.1 = t → M.denotes ρ e pair.2 at ih
          rcases closes with ⟨nil,base⟩|⟨pair,cell,proj⟩
          · rw [nil] at typed
            cases xs with
            | nil => rw [show e = _ from base]; exact Model.app_nullary.mpr rel
            | cons => contradiction
          · rw [pair] at typed ih
            match xs with
            | [x,y] =>
              have checked := Checked.of_patternOK (lawTyped cell).1 (lawTyped cell).2
              have same := (projectOperand b b.equations _ _ checked).meaning ρ sorted
              rw [proj] at same
              rw [← same]
              exact Model.app_binary.mpr ⟨x,y,ih (t,x) (by simp) rfl,ih (t,y) (by simp) rfl,rel⟩
            | [] | [_] | _::_::_::_ => simp [Model.TypedArgs] at typed
      have same := (ha z).mp atE
      funext v
      exact propext ((hz v).trans (same ▸ (ha v).symm))
    · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize

namespace KoreLean.Exec.Normalize
open Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M} {p q : Pat}

private theorem instance_eq (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {up : Bool} {e : Equation} (supported : e.Supported ctx.sig M)
    (hit : ctx.atMember up p e = some q) : M.denotes ρ p = M.denotes ρ q := by
  obtain ⟨_,_,valid,bound,_⟩ := supported
  unfold Context.atMember at hit
  obtain ⟨no,hit⟩ := Builtin.CheckedCall.guard_some hit
  obtain ⟨env,pick,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨typed,hit⟩ := Builtin.CheckedCall.guard_some hit
  cases Option.some.inj hit
  obtain ⟨ok,_,eq⟩ := matchEquation_spec ctx.singleton [] _ _ env (.nil _) pick
  have ty : Bindings.Typed ctx.sig env := by
    intro x r look
    obtain ⟨l,_,same,_⟩ := List.lookup_eq_some_iff.mp look
    have mem : (x,r) ∈ env := by rw [same]; exact List.mem_append_right l (.head _)
    have test := lawTyped (List.all_eq_true.mp typed _ mem)
    exact Checked.of_patternOK test.1 test.2
  obtain ⟨η,hη,assigned⟩ := ok.valuation sorted (ty.interpreted b sorted)
  have same := (assigned.denotes bound.lhs).trans
    ((valid η hη (fun _ h => by simp [h] at no)).trans (assigned.denotes bound.rhs).symm)
  rw [← eq env (.refl _)]
  cases up
  · exact same
  · exact same.symm

private theorem member_eq (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {up : Bool} (mem : q ∈ ctx.members up p) : M.denotes ρ p = M.denotes ρ q := by
  obtain ⟨⟨_,n⟩,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨k,e⟩,src,hit⟩ := List.mem_filterMap.mp h
  cases found : ctx.info.coercions[n]? with
  | none => simp [found] at src
  | some es =>
    simp only [found,Option.getD_some] at src
    exact instance_eq b sorted (b.coercions _ _ found k e src) hit

private theorem repeats_eq (x t : Pat) (test : Context.repeats x t = true) :
    M.denotes ρ t = M.denotes ρ x := by
  induction t using Context.repeats.induct with
  | case1 a p q lp lq =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp test
    funext z
    change (M.denotes ρ p z ∧ M.denotes ρ q z) = _
    rw [lp l,lq r,and_self]
  | case2 p h =>
    rw [Context.repeats] at test
    rw [eq_of_beq test]
    exact h

private theorem diagonal_eq (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (mem : q ∈ ctx.diagonalViews p) : M.denotes ρ p = M.denotes ρ q := by
  unfold Context.diagonalViews at mem
  split at mem
  next h x y =>
    obtain ⟨sent,_,mem⟩ := List.mem_flatMap.mp mem
    split at mem
    next f _ _ _ =>
      obtain ⟨e,src,hit⟩ := List.mem_filterMap.mp mem
      cases found : ctx.info.equations[f.name]? with
      | none => simp [found] at src
      | some es =>
        simp only [found,Option.getD_some] at src
        split at hit
        next yes =>
          cases Option.some.inj hit
          obtain ⟨r,eq,ok⟩ := (Option.any_eq_true _ _).mp yes
          have same := (instance_eq b sorted (b.equations _ _ found e src) eq).trans
            (repeats_eq x r ok)
          funext z
          simp only [Model.denotes] at same ⊢
          simp only [Model.app_binary,same]
        next => contradiction
    next => contradiction
  next => contradiction

theorem memberView (b : Basis ctx M) : Preserves ctx.sig M ctx.memberView := by
  intro s p hp
  unfold Context.memberView
  split
  · split
    next q hit =>
      apply retain hp
      intro ρ sorted
      obtain ⟨t,mem,rest⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hit)
      have h₁ : M.denotes ρ p = M.denotes ρ t := by
        rcases List.mem_cons.mp mem with rfl|more
        · rfl
        obtain ⟨_,_,more⟩ := List.mem_flatMap.mp more
        obtain ⟨_,_,yes⟩ := List.mem_filterMap.mp more
        dsimp only at yes
        split at yes
        next test =>
          cases Option.some.inj yes
          obtain ⟨valid,eq⟩ := (Bool.and_eq_true_iff.mp test).imp_right eq_of_beq
          obtain ⟨_,ty⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp valid).2
          have same := (projectOperand b b.equations _ _ (Checked.of_patternOK ty valid)).meaning ρ sorted
          rw [eq] at same
          exact same.symm
        next => contradiction
      obtain ⟨g,gm,rest⟩ := List.mem_flatMap.mp rest
      have h₂ : M.denotes ρ t = M.denotes ρ g := by
        rcases List.mem_cons.mp gm with rfl|more
        · rfl
        exact member_eq b sorted more
      obtain ⟨r,rm,rest⟩ := List.mem_flatMap.mp rest
      have h₃ : M.denotes ρ g = M.denotes ρ r := by
        rcases List.mem_cons.mp rm with rfl|more
        · rfl
        split at more
        next h x y _ _ =>
          split at more
          next good =>
            obtain rfl := List.mem_singleton.mp more
            simp only [Bool.and_eq_true] at good
            exact b.algebraic.comm _ _ good.1.1 ρ sorted _ _ (lawTyped good.1.2) (lawTyped good.2)
          next => contradiction
        next => contradiction
      rw [h₁,h₂,h₃]
      obtain ⟨u,um,rest⟩ := List.mem_flatMap.mp rest
      have h₄ : M.denotes ρ r = M.denotes ρ u := by
        rcases List.mem_cons.mp um with rfl|more
        · rfl
        exact member_eq b sorted more
      rw [h₄]
      rcases List.mem_cons.mp rest with rfl|more
      · rfl
      exact diagonal_eq b sorted more
    · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize

namespace KoreLean.Exec.Normalize
open Guards
variable {ctx : Context} {M : Model} {ρ : Valuation M} {s : KSort}

private def Identities (M : Model) (s : KSort) (seen : Std.HashSet Head) :=
  ∀ h, seen.contains h = true → ∀ v, M.carrier s v →
    ∀ z, M.rel h [v] z ↔ z = v

private theorem step (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (sent : Sentence) {seen} (known : Identities M s seen) :
    Identities M s (ctx.identityStep s seen sent) := by
  unfold Context.identityStep
  split
  next h =>
    split
    next test =>
      simp only [Option.any_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,
        Option.isNone_iff_eq_none] at test
      obtain ⟨_,src,e,mem,⟨rfl,none⟩,ok⟩ := test
      intro g found v hv z
      simp only [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq] at found
      rcases found with rfl|old
      case inr => exact known _ old _ hv z
      obtain ⟨_,_,law,_⟩ := b.equations _ _ src _ mem
      split at ok
      next x args =>
        simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
        obtain ⟨⟨elem,ty⟩,rhs⟩ := ok
        have car : M.carrier (x.ty.subst KSort.var) v := by rw [ty,KSort.subst_id]; exact hv
        have eq := law _ (sorted.put car) (fun _ h => by rw [none] at h; contradiction)
        rw [args] at eq
        have atV := congrFun eq z
        simp only [Model.denotes,Model.app_unary,Head.subst_id] at atV
        rw [← show (∃ a, M.denote KSort.var (ρ.put x v) (.var x) a ∧ M.rel e.head [a] z) ↔
             M.rel e.head [v] z by simp [Model.denote,elem,Valuation.put],atV]
        rcases Bool.or_eq_true_iff.mp rhs with leaf|more
        · rw [eq_of_beq leaf]
          simp [Model.denote,elem,Valuation.put]
        split at more
        next f g y shape =>
          simp only [Bool.and_eq_true,beq_iff_eq] at more
          obtain ⟨⟨same,hf⟩,hg⟩ := more
          subst y
          rw [shape,Model.app_unary,Head.subst_id]
          simp only [Model.app_unary,Head.subst_id]
          have var (a) : M.denote KSort.var (ρ.put x v) (.var x) a ↔ a = v := by
            simp [Model.denote,elem,Valuation.put]
          simp only [var,exists_eq_left,known _ hg v hv,known _ hf v hv]
        next => contradiction
      next => contradiction
    next => exact known
  next => exact known

theorem contractIdentity (b : Basis ctx M) : Preserves ctx.sig M ctx.contractIdentity := by
  intro s raw hp
  unfold Context.contractIdentity
  split
  next h p =>
    split
    · split
      next t _ =>
        split
        next ok =>
          obtain ⟨mem,ty⟩ := Bool.and_eq_true_iff.mp ok
          apply retain hp
          intro ρ sorted
          have known (ss : List Sentence) (seen : Std.HashSet Head) (good : Identities M t seen) :
              Identities M t (ss.foldl (ctx.identityStep t) seen) := by
            induction ss generalizing seen with
            | nil => exact good
            | cons sent ss ih => exact ih _ (step b sorted sent good)
          have ids := known ctx.sig.sentences {} (by intro g hit; simp at hit)
          have cp := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
          have car (v) (hv : M.denotes ρ p v) : M.carrier t v := by
            simpa only [KSort.subst_id] using (b.sorted sorted cp).inside v hv
          funext z
          apply propext
          rw [Model.denotes,Model.app_unary,Head.subst_id]
          constructor
          · rintro ⟨v,hv,rel⟩
            exact ((ids h mem v (car v hv) z).mp rel).symm ▸ hv
          · exact fun hz => ⟨z,hz,(ids h mem z (car z hz) z).mpr rfl⟩
        · exact .refl hp
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize

namespace KoreLean.Exec.Normalize
open Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M}

private theorem factors (b : Basis ctx M) (fusion : Preserves ctx.sig M ctx.fuse)
    (sorted : ρ.Sorted ctx.sig KSort.var) (x : Var) (p q : Pat) (ok : ctx.factors x p q = true)
    (z : M.Val) (hz : M.denotes ρ p z) :
    ∃ v, M.carrier (x.ty.subst KSort.var) v ∧ M.denotes (ρ.put x v) q z := by
  induction p,q using Context.factors.induct x generalizing z with
  | case1 a c d h y =>
    rw [Context.factors] at ok
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨rfl,nx⟩,tv⟩,te⟩,eq⟩ := ok
    have cv := Checked.of_patternOK (lawTyped tv).1 (lawTyped tv).2
    have ce := Checked.of_patternOK (lawTyped te).1 (lawTyped te).2
    have same := (fusion _ _ ce).meaning ρ sorted
    rw [eq] at same
    rw [← same] at hz
    obtain ⟨v,hv,rel⟩ := Model.app_unary.mp hz
    exact ⟨v,(b.sorted sorted cv).inside _ hv,
      Model.app_unary.mpr ⟨v,by simp [Model.denote,nx,Valuation.put],rel⟩⟩
  | case2 f p g q _ ih =>
    rw [Context.factors] at ok
    · obtain ⟨rfl,rest⟩ := (Bool.and_eq_true_iff.mp ok).imp_left eq_of_beq
      obtain ⟨u,hu,rel⟩ := Model.app_unary.mp hz
      obtain ⟨v,hv,hq⟩ := ih rest u hu
      exact ⟨v,hv,Model.app_unary.mpr ⟨u,hq,rel⟩⟩
    · assumption
  | case3 => rw [Context.factors] at ok <;> first | contradiction | assumption

theorem imageMeet (b : Basis ctx M) (fusion : Preserves ctx.sig M ctx.fuse) :
    Preserves ctx.sig M ctx.imageMeet := by
  intro t p hp
  unfold Context.imageMeet
  split
  next s p u x q =>
    split
    next yes =>
      apply retain hp
      intro ρ sorted
      funext z
      exact propext ⟨And.left,fun hz => ⟨hz,factors b fusion sorted x p q yes z hz⟩⟩
    · exact .refl hp
  next s p _ _ x q =>
    split
    next yes =>
      apply retain hp
      intro ρ sorted
      funext z
      exact propext ⟨fun hz => hz.2.2 (factors b fusion sorted x p q yes z hz.1),False.elim⟩
    · exact .refl hp
  · exact .refl hp

private theorem liveArgument (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {p : Pat} (ok : ctx.liveArgument p = true) : Inhabits (M.denotes ρ p) := by
  obtain ⟨⟨n,es⟩,listed,hit⟩ := List.any_eq_true.mp ok
  obtain ⟨e,mem,test⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at test
  obtain ⟨⟨args,no⟩,yes⟩ := test
  obtain ⟨_,_,law,_,_,rhs,_⟩ := b.equations n es
    (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp listed) _ mem
  obtain ⟨z,hz⟩ := b.inhabited _ sorted _ rhs.2 yes
  rw [← law _ sorted (by simp [no]),args] at hz
  obtain ⟨v,hv,_⟩ := Model.app_unary.mp hz
  exact ⟨v,hv⟩

theorem constantImage (b : Basis ctx M) : Preserves ctx.sig M ctx.constantImage := by
  intro t p hp
  unfold Context.constantImage
  split
  next h g =>
    split
    next es src =>
      split
      next e hit =>
        have test := List.find?_some hit
        obtain ⟨_,_,valid,bound,_,_,prem⟩ :=
          b.equations _ _ src _ (List.mem_of_find?_eq_some hit)
        simp only [Bool.and_eq_true,beq_iff_eq] at test
        obtain ⟨⟨rfl,closed⟩,ok⟩ := test
        split at ok
        next x s args top =>
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
          obtain ⟨⟨⟨elem,ty⟩,_⟩,alive⟩ := ok
          have cp := Checked.of_patternOK (lawTyped ty).1 (lawTyped ty).2
          have sort := (prem _ top).1
          apply retain hp
          intro ρ sorted
          funext z
          have step (v) (hv : M.denotes ρ (.app g []) v) :
              M.rel (e.head.subst KSort.var) [v] z ↔ M.denotes ρ e.rhs z := by
            have same := valid _ (sorted.put ((b.sorted sorted cp).inside _ hv)) (by
              intro r hr
              cases Option.some.inj (hr.symm.trans top)
              simpa only [Model.denotes,Model.denote,KSort.subst_id,Option.some.inj sort] using
                (show Included (M.carrier s) (M.carrier s) from fun _ hz => hz))
            rw [args] at same
            have val := congrFun same z
            unfold Model.denotes at val
            rw [Model.denote_closed _ _ ρ bound.rhs closed,Model.app_unary] at val
            simpa [Model.denotes,Model.denote,Valuation.put,elem] using val
          apply propext
          constructor
          · intro hz
            obtain ⟨v,hv,rel⟩ := Model.app_unary.mp hz
            exact (step v hv).mp rel
          · intro hz
            obtain ⟨v,hv⟩ := liveArgument b sorted alive
            exact Model.app_unary.mpr ⟨v,hv,(step v hv).mpr hz⟩
        next => contradiction
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize
