import KoreLean.Rulings.GenerationProof
import KoreLean.Rulings.Separation
import KoreLean.Rulings.OneElementProof

namespace KoreLean.Rulings.Separation
open Exec Exec.Refute Exec.Normalize Exec.Guards

variable {ctx : Context} {M : Model} {s t a : KSort} {c : Choice} {ρ : Valuation M}
  {std : Standard} {u : Formula → Nat} {p r l : Pat} {z : M.Val}

structure Facts (ctx : Context) (M : Model) (ρ : Valuation M) : Prop where
  basis : Basis ctx M
  separates : Separates ctx M
  sorted : ρ.Sorted ctx.sig KSort.var
  mono : ∀ f : Operation, Written.Profiled ctx.sig f → ctx.injective f.head = true → M.Injective f
  claimed : ∀ i, grounded ctx i = true → Inhabits (M.denotes ρ i.pattern)
  force : ∀ s p, stated ctx s p = true → Included (M.carrier s) (M.denotes ρ p)
  normal : ∀ s p, Checked ctx.sig [] s p → M.denotes ρ p = M.denotes ρ (ctx.normalize p)
  single : ∀ s, OneElement.collapses ctx s = true → Unique M s
  apart : ∀ a s d f, edge ctx a s = true → opOK ctx.sig d f = true → f.result = s →
    (ordinary ctx.sig d = true ∨ (leaf ctx d = true ∧ f.head.name = d.name)) →
    M.Disjoint (injection a s) f
  outsideApart : ∀ a s t p g, edge ctx a s = true → leaf ctx p = true →
    opOK ctx.sig p (unary p a s) = true → twoMembers ctx.sig p g = true →
    opOK ctx.sig g (unary g s s) = true → t ≠ s → ctx.strictlyBelow t s = true →
    ctx.commonLower a t = some [] → ∀ i j k z, M.carrier a i → M.carrier s j → M.carrier t k →
    M.rel (injection t s).head [k] j → M.rel (unary p a s).head [i] z →
    M.rel (unary g s s).head [j] z → False
  covered : ∀ a s p g, edge ctx a s = true → leaf ctx p = true →
    opOK ctx.sig p (unary p a s) = true → twoMembers ctx.sig p g = true →
    opOK ctx.sig g (unary g s s) = true → ∀ i j z, M.carrier a i → M.carrier s j →
    M.rel (unary p a s).head [i] z → M.rel (unary g s s).head [j] z →
    ∃ k, M.carrier a k ∧ M.Cast a s k j
  loose : ∀ d f e g, opOK ctx.sig d f = true → opOK ctx.sig e g = true → looseAt ctx d = true →
    eligible228 ctx.sig e = true → bare e.attrs "constructor" = true →
    unequated ctx.sig e.name = true → f.result = g.result → M.Disjoint f g

theorem loose_sound {x : Request} {host : Builtin.Host} (ext : ExtendsReadings c x.readings)
    (laws : Laws x.signature c M) {d e : SymbolDecl} {f g : Operation}
    (small : opOK x.signature d f = true) (big : opOK x.signature e g = true)
    (test : looseAt (Context.make x host) d = true) (plain : eligible228 x.signature e = true)
    (ctor : bare e.attrs "constructor" = true) (free : unequated x.signature e.name = true)
    (out : f.result = g.result) : M.Disjoint f g := by
  simp only [looseAt,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at test
  obtain ⟨⟨⟨anywhere,mode⟩,meaning⟩,v,sel,hit⟩ := test
  exact laws.loose d f e g (by unfold Declared; exact of_decide_eq_true small)
    (by unfold Declared; exact of_decide_eq_true big) anywhere (ext.of_selected mode)
    (by rw [ext.of_selected sel]; exact hit) (ext.of_selected meaning) plain ctor free out

theorem facts {x : Request} {host : Builtin.Host} (valid : P1.Answerable x)
    (ext : ExtendsReadings c x.readings) (text : ModelsText std x.signature c u M)
    (b : Basis (Context.make x host) M) (sep : Separates (Context.make x host) M)
    (eqs : Equations (Context.make x host) M) (sorted : ρ.Sorted x.signature KSort.var)
    (mono : ∀ f : Operation, Written.Profiled x.signature f →
      (Context.make x host).injective f.head = true → M.Injective f)
    (laws : Laws x.signature c M) : Facts (Context.make x host) M ρ := by
  refine ⟨b,sep,sorted,mono,?_,fun _ _ law _ => forced text sorted law,
    fun _ _ hp => (Normalize.normalize b sep eqs _ _ hp).meaning ρ sorted,
    fun _ ok => OneElement.collapses_sound b sep eqs mono text ext sorted ok,?_,?_,?_,?_⟩
  · intro i check
    obtain ⟨mem,ok⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨_,hf,same⟩ := List.any_eq_true.mp mem
    exact instance_holds b text sorted (of_decide_eq_true same ▸ hf) ok
  · intro a s d f good decl out why
    simp only [edge,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
    obtain ⟨⟨⟨⟨uniq,lt⟩,no⟩,notK⟩,_⟩ := good
    have fixed : Context.GroundEdges (Context.make x host) := (Bool.and_eq_true_iff.mp lt).1
    refine laws.apart uniq a s (Context.strictlyBelow_sound valid lt) (fun le =>
      Bool.false_ne_true (no.symm.trans (List.contains_iff_mem.mpr
        ((Context.lower_iff valid fixed).mpr le)))) notK d f (by unfold Declared; exact of_decide_eq_true decl) out ?_
    rcases why with plain|⟨test,name⟩
    · exact .inl plain
    simp only [leaf,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at test
    obtain ⟨⟨ctor,mode⟩,v,sel,hit⟩ := test
    exact .inr ⟨ctor,ext.of_selected mode,by rw [name,ext.of_selected sel]; exact hit⟩
  · intro a s t p g good test small members big ne lt empty i j k z ci cj ck cast left right
    simp only [edge,Bool.and_eq_true] at good
    have sub := Context.strictlyBelow_sound valid good.1.1.1.2
    simp only [leaf,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at test
    obtain ⟨⟨_,mode⟩,v,sel,hit⟩ := test
    have unc : UncoveredConstructor x.signature c (unary p a s) :=
      ⟨ext.of_selected mode,by rw [ext.of_selected sel]; exact hit⟩
    obtain ⟨u,cu,cover⟩ := laws.covered a s sub p g members
      (by unfold Declared; exact of_decide_eq_true small)
      (by unfold Declared; exact of_decide_eq_true big) unc i j z ci cj left right
    obtain ⟨_,intersection⟩ := Context.commonLower_sound valid empty
    exact Model.no_common_source text.injections good.1.1.1.1 sub (Context.strictlyBelow_sound valid lt)
      (fun r l r' => List.not_mem_nil ((intersection r).mpr ⟨l,r'⟩)) cu ck cover (.inr ⟨ne,cast⟩)
  · intro a s p g good test small members big i j z ci cj left right
    simp only [edge,Bool.and_eq_true] at good
    have sub := Context.strictlyBelow_sound valid good.1.1.1.2
    simp only [leaf,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true] at test
    obtain ⟨⟨_,mode⟩,v,sel,hit⟩ := test
    have unc : UncoveredConstructor x.signature c (unary p a s) :=
      ⟨ext.of_selected mode,by rw [ext.of_selected sel]; exact hit⟩
    exact laws.covered a s sub p g members
      (by unfold Declared; exact of_decide_eq_true small)
      (by unfold Declared; exact of_decide_eq_true big) unc i j z ci cj left right
  · intro d f e g small big test plain ctor free out
    exact loose_sound ext laws small big test plain ctor free out

theorem live (h : Facts ctx M ρ) (test : vertex ctx s p = true) :
    Included (M.denotes ρ p) (M.carrier s) ∧ Inhabits (M.denotes ρ p) := by
  simp only [vertex,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨ty,good⟩,alive⟩ := test
  exact ⟨Model.Sorted.of_patternOK h.basis.model good ty h.sorted,
    h.basis.inhabited ρ h.sorted _ (Checked.of_patternOK ty good).2 alive⟩

theorem whole_sound (hz : M.carrier s z) (ok : whole s p = true) : M.denotes ρ p z := by
  unfold whole at ok
  split at ok <;> try contradiction
  · simp at ok; subst_vars; simpa [Model.denotes,Model.denote,KSort.subst_id] using hz
  · simp at ok; subst_vars; exact ⟨by rwa [KSort.subst_id],fun h => h⟩
  · simp only [elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨rfl,ty,off⟩ := ok
    exact ⟨z,by rw [KSort.subst_id,ty]; exact hz,by simp [Model.denote,Valuation.put,off]⟩

theorem universal_sound (h : Facts ctx M ρ) (ok : universal ctx s = true) : Unique M s := by
  rcases Bool.or_eq_true_iff.mp ok with ok|one
  rotate_left
  · exact h.single s one
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next =>
    simp only [Bool.and_eq_true] at test
    obtain ⟨⟨⟨all,checked⟩,one⟩,eq⟩ := test
    intro y z hy hz
    have same := (h.force _ _ eq y hy).2
    exact h.basis.atMostOne h.sorted (checkedAt_sound checked) one _ _
      ((same _).mpr (whole_sound hy all)) ((same _).mpr (whole_sound hz all))
  next => contradiction

theorem side_eq (ty : Included (M.denotes ρ p) (M.carrier s)) (ok : side s p r = true) :
    M.denotes ρ r = M.denotes ρ p := by
  simp only [side,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok with rfl|rfl
  · rfl
  · exact funext fun y => propext ⟨And.left,fun hit => ⟨hit,by rw [Model.denote,KSort.subst_id]; exact ty y hit⟩⟩

theorem same_eq (h : Facts ctx M ρ) (ty : Included (M.denotes ρ p) (M.carrier s))
    {i} (ok : sameSide ctx s p l i = true) : M.denotes ρ l = M.denotes ρ p := by
  obtain ⟨test,ground⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,claim⟩ := h.claimed i ground
  split at test
  next eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    obtain ⟨⟨rfl,rfl⟩,side⟩ := test
    rw [eq] at claim
    exact (funext fun y => propext (claim.2 y)).trans (side_eq ty side)
  next => contradiction

def Overlap (M : Model) (ρ : Valuation M) (p r : Pat) :=
  ∃ y, M.denotes ρ p y ∧ M.denotes ρ r y

theorem met (h : Facts ctx M ρ) {x y} (ok : meet ctx s t x y p r = true) :
    Overlap M ρ p r := by
  obtain ⟨both,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨ta,u,hu⟩ := live h a
  obtain ⟨tb,v,hv⟩ := live h b
  rcases Bool.or_eq_true_iff.mp test with all|pairs
  · exact ⟨u,hu,(universal_sound h all _ _ (ta _ hu) (tb _ hv)).symm ▸ hv⟩
  obtain ⟨i,_,hit⟩ := List.any_eq_true.mp pairs
  split at hit
  next op _ _ _ _ eq =>
    obtain ⟨ty,parts⟩ := Bool.and_eq_true_iff.mp hit
    rcases Bool.or_eq_true_iff.mp parts with one|two
    · obtain ⟨lr,good⟩ := Bool.and_eq_true_iff.mp one
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp lr
      obtain ⟨_,here⟩ := h.claimed i good
      rw [eq] at here
      have al := side_eq ta left
      have br := side_eq tb right
      cases op with
      | eq => exact ⟨u,hu,by rw [← br]; exact (here.2 _).mp (by rwa [al] : M.denotes ρ _ u)⟩
      | mem =>
        obtain ⟨z,hz,hz'⟩ := here.2
        exact ⟨z,by rw [← al]; exact hz,by rw [← br]; exact hz'⟩
    · obtain ⟨left,other⟩ := Bool.and_eq_true_iff.mp two
      obtain ⟨_,_,right⟩ := List.any_eq_true.mp other
      exact ⟨u,hu,by rw [← same_eq h tb right,same_eq h ta left]; exact hu⟩
  next => contradiction

theorem overlap_arg (h : Facts ctx M ρ) (lp : vertex ctx s p = true)
    (lr : vertex ctx s r = true) {g : Head} (ok : via ctx s p r g t = true) :
    Overlap M ρ p r := by
  simp only [via,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨prof,sorts⟩,inj⟩,hit⟩ := ok
  obtain ⟨y,hy,hy'⟩ := met h hit
  obtain ⟨i,hi,li⟩ := Model.app_unary.mp hy
  obtain ⟨j,hj,lj⟩ := Model.app_unary.mp hy'
  rw [Head.subst_id] at li lj
  have mono := h.mono ⟨g,[s],t⟩ ⟨prof,sorts⟩ inj
  have eq := mono [i] [j] ⟨(live h lp).1 i hi,trivial⟩
    ⟨(live h lr).1 j hj,trivial⟩ y li lj
  cases eq
  exact ⟨i,hi,hj⟩

theorem ordinary_impossible (h : Facts ctx M ρ) {d} (good : edge ctx a s = true)
    (ok : ordinaryClash ctx a s d = true) : False := by
  simp only [ordinaryClash,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨plain,decl⟩,existsP⟩,test⟩ := ok
  obtain ⟨ty,z,hz⟩ := live h existsP
  have apart := h.apart _ _ _ _ good decl rfl (.inl plain)
  apply apart z _ ⟨[],trivial,Model.app_nullary.mp hz⟩
  rcases Bool.or_eq_true_iff.mp test with all|name
  · obtain ⟨_,_,hit⟩ := List.any_eq_true.mp all
    split at hit
    next =>
      simp only [elemVar,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at hit
      obtain ⟨⟨sort,off⟩,claim⟩ := hit
      rcases h.force _ _ claim z (ty _ hz) with ⟨v,hv,cast⟩|bad
      · obtain ⟨w,hw,rel⟩ := Model.app_unary.mp cast
        rw [Head.subst_id] at rel
        rw [KSort.subst_id,sort] at hv
        have same : w = v := by simpa [Model.denote,Valuation.put,off] using hw
        exact ⟨[w],⟨same.symm ▸ hv,trivial⟩,rel⟩
      · contradiction
    next => contradiction
  · obtain ⟨p,_,test⟩ := List.any_eq_true.mp name
    obtain ⟨cast,same⟩ := Bool.and_eq_true_iff.mp test
    have checked {g} (v : vertex ctx s g = true) : Checked ctx.sig [] s g :=
      checkedAt_sound (Bool.and_eq_true_iff.mp v).1
    rw [h.normal _ _ (checked existsP),eq_of_beq same,← h.normal _ _ (checked cast)] at hz
    obtain ⟨v,hv,rel⟩ := Model.app_unary.mp hz
    rw [Head.subst_id] at rel
    obtain ⟨ts,prof,_,args,kids⟩ := P1.checked_app (checked cast).2 (checked cast).1
    have same := Option.some.inj (prof.symm.trans (eq_of_beq (Bool.and_eq_true_iff.mp good).2))
    cases same
    refine ⟨[v],⟨?_,trivial⟩,rel⟩
    exact Model.Sorted.of_every h.basis.model _ _ (kids _ (.head _))
      (P1.checked_args_cons args).1 ρ h.sorted _ hv

theorem binary_impossible (h : Facts ctx M ρ) {d} (good : edge ctx a s = true)
    (ok : binaryClash ctx a s d = true) : False := by
  obtain ⟨first,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨plain,decl⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨z,_,hit⟩ := List.any_eq_true.mp test
  obtain ⟨values,someInstance⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨inZ,cast⟩ := Bool.and_eq_true_iff.mp values
  obtain ⟨_,v,hv⟩ := live h cast
  obtain ⟨i,_,found⟩ := List.any_eq_true.mp someInstance
  split at found
  next eq =>
    simp only [Bool.and_eq_true,beq_iff_eq] at found
    obtain ⟨⟨⟨⟨rfl,rfl⟩,left⟩,right⟩,law⟩ := found
    obtain ⟨_,claim⟩ := h.claimed i law
    rw [eq] at claim
    obtain ⟨j,hj,lj⟩ := Model.app_unary.mp hv
    obtain ⟨x,y,hx,hy,rel⟩ := Model.app_binary.mp ((claim.2 v).mpr hv)
    rw [Head.subst_id] at lj rel
    have ty {p} (check : checkedAt ctx s p = true) :=
      (h.basis.sorted h.sorted (checkedAt_sound check)).2
    apply h.apart _ _ _ _ good decl rfl (.inl plain) v ⟨[j],⟨(live h inZ).1 _ hj,trivial⟩,lj⟩
    refine ⟨[x,y],⟨?_,?_,trivial⟩,rel⟩
    · simpa only [KSort.subst_id] using ty left _ hx
    · simpa only [KSort.subst_id] using ty right _ hy
  next => contradiction

theorem leaf_impossible (h : Facts ctx M ρ) {d z e} (good : edge ctx a s = true)
    (ok : clash ctx a s d z e = true) : False := by
  simp only [clash,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨decl,test⟩,inZ⟩,lp⟩,lr⟩,why⟩ := ok
  have apart := h.apart _ _ _ _ good decl rfl (.inr ⟨test,rfl⟩)
  have hit : Overlap M ρ (.app ⟨d.name,[]⟩ [z]) (.app (injection a s).head [z]) := by
    rcases Bool.or_eq_true_iff.mp why with direct|indirect
    · exact met h (Bool.and_eq_true_iff.mp direct).2
    obtain ⟨_,_,via⟩ := List.any_eq_true.mp indirect
    exact overlap_arg h lp lr (Bool.and_eq_true_iff.mp via).2
  obtain ⟨v,hp,hr⟩ := hit
  obtain ⟨i,hi,li⟩ := Model.app_unary.mp hp
  obtain ⟨j,hj,lj⟩ := Model.app_unary.mp hr
  rw [Head.subst_id] at li lj
  have ty := (live h inZ).1
  exact apart _ ⟨[j],⟨ty _ hj,trivial⟩,lj⟩ ⟨[i],⟨ty _ hi,trivial⟩,li⟩

theorem outside_impossible (h : Facts ctx M ρ) {d} (good : edge ctx a s = true)
    (ok : outside ctx a s d = true) : False := by
  simp only [outside,Bool.and_eq_true,List.any_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨least,small⟩,g,_,⟨members,big⟩,⟨t,_⟩,_,⟨⟨ne,lt⟩,empty⟩,x,_,vx,y,_,⟨vy,vc⟩,hit⟩ := ok
  obtain ⟨z,left,right⟩ := met h hit
  obtain ⟨i,hi,li⟩ := Model.app_unary.mp left
  obtain ⟨j,hj,lj⟩ := Model.app_unary.mp right
  obtain ⟨k,hk,lk⟩ := Model.app_unary.mp hj
  rw [Head.subst_id] at li lj lk
  exact h.outsideApart a s t d g good least small members big ne lt empty i j k z
    ((live h vx).1 _ hi) ((live h vc).1 _ hj) ((live h vy).1 _ hk) lk li lj

theorem halves_sound (h : Facts ctx M ρ) (ok : halves ctx s = true) :
    ∃ i j, ∀ v, M.carrier s v → v = i ∨ v = j := by
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp ok
  split at test
  next first second _ =>
    simp only [Bool.and_eq_true,value] at test
    obtain ⟨⟨⟨lh,sh⟩,lc,sc⟩,law⟩ := test
    have node {p} (v : vertex ctx s p = true) := (checkedAt_sound (Bool.and_eq_true_iff.mp v).1).2
    obtain ⟨i,hi⟩ := h.basis.single ρ h.sorted _ (node lh) sh
    obtain ⟨j,hj⟩ := h.basis.single ρ h.sorted _ (node lc) sc
    refine ⟨i,j,fun v hv => ?_⟩
    have same := (h.force _ _ law v hv).2 v
    by_cases at_j : v = j
    · exact .inr at_j
    · exact .inl ((hi v).mp (same.mpr ⟨by rwa [KSort.subst_id],fun hit => at_j ((hj v).mp hit)⟩))
  next => contradiction

theorem filled_impossible (h : Facts ctx M ρ) {d} (good : edge ctx a s = true)
    (ok : filled ctx a s d = true) : False := by
  simp only [filled,Bool.and_eq_true,List.any_eq_true] at ok
  obtain ⟨⟨⟨test,decl⟩,two⟩,x,_,y,_,z,_,⟨⟨⟨⟨⟨vx,vy⟩,vz⟩,px⟩,py⟩,cast⟩,dis⟩ := ok
  have apart := h.apart _ _ _ _ good decl rfl (.inr ⟨test,rfl⟩)
  obtain ⟨i,j,only⟩ := halves_sound h two
  obtain ⟨tx,u,hu⟩ := live h px
  obtain ⟨ty,v,hv⟩ := live h py
  obtain ⟨tz,w,hw⟩ := live h cast
  have checked {p} (l : vertex ctx s p = true) := checkedAt_sound (Bool.and_eq_true_iff.mp l).1
  have ne : u ≠ v := by
    rintro rfl
    rcases Bool.or_eq_true_iff.mp dis with lt|gt
    · exact h.separates _ _ _ (checked px) (checked py) ρ h.sorted lt _ hu hv
    · exact h.separates _ _ _ (checked py) (checked px) ρ h.sorted gt _ hv hu
  obtain ⟨k,hk,lk⟩ := Model.app_unary.mp hw
  rw [Head.subst_id] at lk
  have left : M.Produces (injection a s) w := ⟨[k],⟨(live h vz).1 _ hk,trivial⟩,lk⟩
  have hit : w = u ∨ w = v := by
    rcases only u (tx _ hu) with rfl|rfl <;> rcases only v (ty _ hv) with rfl|rfl <;>
      rcases only w (tz _ hw) with rfl|rfl <;> simp_all
  rcases hit with rfl|rfl
  · obtain ⟨l,hl,rel⟩ := Model.app_unary.mp hu
    rw [Head.subst_id] at rel
    exact apart _ left ⟨[l],⟨(live h vx).1 _ hl,trivial⟩,rel⟩
  · obtain ⟨l,hl,rel⟩ := Model.app_unary.mp hv
    rw [Head.subst_id] at rel
    exact apart _ left ⟨[l],⟨(live h vy).1 _ hl,trivial⟩,rel⟩

theorem impossible (h : Facts ctx M ρ) {es} (ok : citations ctx = some es) : False := by
  unfold citations at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok
  next hit =>
    obtain ⟨⟨_,_⟩,_,test⟩ := List.any_eq_true.mp hit
    obtain ⟨good,found⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨_,_,bad⟩ := List.any_eq_true.mp found
    rcases Bool.or_eq_true_iff.mp bad with zero|two
    · exact ordinary_impossible h good zero
    · exact binary_impossible h good two
  next =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    next hit =>
      obtain ⟨⟨_,_⟩,_,test⟩ := List.any_eq_true.mp hit
      obtain ⟨good,found⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨_,_,bad⟩ := List.any_eq_true.mp found
      exact outside_impossible h good bad
    obtain ⟨_,found,_⟩ := Option.bind_eq_some_iff.mp ok
    have hit := List.find?_some found
    unfold candidates at hit
    obtain ⟨⟨_,_⟩,_,test⟩ := List.any_eq_true.mp hit
    obtain ⟨good,found⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨_,_,bad⟩ := List.any_eq_true.mp found
    obtain ⟨_,_,bad⟩ := List.any_eq_true.mp bad
    exact leaf_impossible h good bad

theorem packed_impossible (h : Facts ctx M ρ) (ok : packed ctx = true) : False := by
  obtain ⟨⟨_,_⟩,_,test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨good,found⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨_,_,bad⟩ := List.any_eq_true.mp found
  exact filled_impossible h good bad

theorem packed_found {host : Builtin.Host} {x : Request} {es : List Entry}
    (ok : packedCitations host x = some es) : packed (Context.make x host) = true := by
  unfold packedCitations at ok
  split at ok
  next hit => exact hit
  next => contradiction

end KoreLean.Rulings.Separation
