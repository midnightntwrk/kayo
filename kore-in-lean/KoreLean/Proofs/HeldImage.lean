import KoreLean.Rulings.HeldImage
import KoreLean.Proofs.SetImage

namespace KoreLean.Rulings.HeldImage
open Exec Builtin

variable {ctx : Context} {M : Model} {ρ : Valuation M} {q : Image}
  {w : Frame} {std : Standard} {x : Request}

theorem fixed_value (f : Collapse.Facts ctx M ρ) {p : Pat} {l : KSort}
    (ok : fixed ctx l p = true) :
    ∃ i, M.carrier l i ∧ ∀ σ η a, M.denote σ η p a ↔ a = i := by
  simp only [fixed,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at ok
  obtain ⟨⟨⟨ty,check⟩,closed⟩,mode⟩ := ok
  have value : ∃ i, ∀ a, M.denotes ρ p a ↔ a = i := by
    rcases mode with one|empty
    · exact f.b.single ρ f.sorted _ check one
    split at empty
    next =>
      obtain ⟨live,zero⟩ := Bool.and_eq_true_iff.mp empty
      obtain ⟨i,_,val⟩ := Collapse.empty_sound f live (eq_of_beq zero)
      exact ⟨i,fun a => (val a).trans eq_comm⟩
    next => contradiction
  obtain ⟨i,hi⟩ := value
  refine ⟨i,?_,fun σ η a => ?_⟩
  · have h := (f.b.sorted f.sorted (s := l) (p := p) ⟨ty,check⟩).inside i ((hi i).mpr rfl)
    rwa [KSort.subst_id] at h
  · rw [Model.denote_mono_eq σ η p check, Model.denote_closed _ η ρ (P1.binderKinds_of_nodes check) closed]
    exact hi a

theorem restricted_value (f : Collapse.Facts ctx M ρ)
    (prof : Written.Profiled ctx.sig ⟨q.h,[q.l,q.n],q.s⟩)
    (test : ctx.sig.axioms.any (q.restricted ctx) = true) :
    ∃ j, ∀ i k z, M.carrier q.l i → M.carrier q.n k → M.rel q.h [i,k] z → k = j := by
  obtain ⟨g,_,hit⟩ := List.any_eq_true.mp test
  unfold Image.restricted at hit
  split at hit
  next _ _ _ _ a b _ _ _ v _ =>
    obtain ⟨ea,eb,ne,ta,tb,closed,nodes,single,stated⟩ := of_decide_eq_true hit
    obtain ⟨j,one⟩ := f.b.single _ f.sorted _ nodes single
    refine ⟨j,fun i k z hi hk rel => ?_⟩
    let η := (ρ.put a i).put b k
    have sorted : η.Sorted ctx.sig KSort.var :=
      (f.sorted.put (by rw [KSort.subst_id,ta]; exact hi)).put (by rw [KSort.subst_id,tb]; exact hk)
    obtain ⟨_,_,_,text⟩ := f.text
    have hz := f.b.model.symbols _ _ _ prof.1 prof.2 [i,k] ⟨hi,hk,trivial⟩ z rel
    have mem : M.denotes η (.app q.h [.var a,.var b]) z := by
      rw [Model.denotes,Model.app_binary,Head.subst_id]
      exact ⟨i,k,(Model.elem_iff ea).mpr (by simp [η,Valuation.put,ne]),
        (Model.elem_iff eb).mpr (by simp [η,Valuation.put]),rel⟩
    have eq := ((Refute.forced text sorted stated hz).2
      ⟨by rwa [KSort.subst_id],z,mem⟩).2
    have ev := (eq k).mp ((Model.elem_iff eb).mpr (by simp [η,Valuation.put]))
    rw [Model.denote_closed _ η ρ (P1.binderKinds_of_nodes nodes) closed] at ev
    exact (one k).mp ev
  next => contradiction

def held (q : Image) (M : Model) := M.token q.n q.text

theorem mod_one (f : Collapse.Facts ctx M ρ) {g : Head}
    (num : ctx.sig.sortOK [] q.n = true) (ground : q.n.ground = true)
    (mono : g.sorts = []) (dom : domainName? ctx.sig q.n = some integers.hook)
    (hook : Collections.named ctx.sig g [q.n,q.n] q.n "INT.emod" = true) :
    ∃ j, M.carrier q.n j ∧ (∀ a, M.denotes ρ (.dv q.n "0") a ↔ a = j) ∧
      ∀ σ η a, M.denote σ η (q.remainder g) a ↔ Inhabits (held q M) ∧ a = j := by
  obtain ⟨d,decl,attr⟩ := Collections.named_sound hook
  obtain ⟨r⟩ := f.ints _ num dom
  have law := f.b.scalars.division .emod d _ decl attr _ _ rfl dom dom dom r r r
  refine ⟨r.encode 0,(r.carrier _).mpr ⟨_,rfl⟩,
    fun a => ((Scalar.Spells.printInt 0).denotes r ρ a).trans eq_comm,fun σ η a => ?_⟩
  have one (y) : M.denote σ η (.dv q.n "1") y ↔ r.encode 1 = y := by
    simp only [Model.denote,KSort.subst_ground σ _ ground]
    have hit :=
      ((Scalar.Spells.printInt 1).denotes r η y)
    rw [Model.denotes,Model.denote,KSort.subst_id] at hit
    exact hit
  have word (i) : M.denote σ η q.token i ↔ held q M i := by
    simp [Image.token,Model.denote,KSort.subst_ground σ _ ground,held]
  have hg : g.subst σ = g := by cases g; cases mono; rfl
  rw [Image.remainder,Model.app_binary,hg]
  constructor
  · rintro ⟨i,k,hi,hk,h⟩
    have value := (word i).mp hi
    obtain ⟨m,rfl⟩ := (r.carrier _).mp (f.b.model.tokens _ _ num i value)
    rw [← (one k).mp hk] at h
    obtain ⟨z,⟨_,ez⟩,eq⟩ := (law m 1 a).mp h
    exact ⟨⟨_,value⟩,eq.symm.trans (congrArg r.encode (by exact ez.trans (Int.emod_one _)))⟩
  · rintro ⟨⟨i,hi⟩,rfl⟩
    obtain ⟨m,rfl⟩ := (r.carrier _).mp (f.b.model.tokens _ _ num i hi)
    exact ⟨_,_,(word _).mpr hi,(one _).mpr rfl,(law m 1 _).mpr ⟨0,⟨by decide,(Int.emod_one _).symm⟩,rfl⟩⟩

def groundRule (s : KSort) (seed : String) (out : Pat) (attrs : Attrs) : Rule :=
  ⟨[],s,.app ⟨seed,[]⟩ [],out,attrs,none,none⟩

theorem once {s : KSort} {seed : String} {out : Pat} {attrs : Attrs} {ρ : Valuation w.M} (law : w.Lawful) (sorted : ρ.Sorted w.sig KSort.var)
    (block : w.choice Point.blocking.key = "applied-blocks")
    (rules : w.sig.rules = [groundRule s seed out attrs])
    (live : Inhabits (w.M.rel ⟨seed,[]⟩ []))
    {target : Region w.M.Val}
    (rhs : ∀ σ η z, w.M.denote σ η (out) z ↔ target z)
    (unique : ∀ a b, target a → target b → a = b)
    (apart : ∀ z, target z → ¬ w.M.rel ⟨seed,[]⟩ [] z)
    (z) : target z ↔ w.Fin s (w.M.denotes ρ (.app ⟨seed,[]⟩ [])) z := by
  have matched (a) (ha : w.M.rel ⟨seed,[]⟩ [] a) :
      w.MatchAt s (groundRule s seed out attrs) KSort.var ρ a :=
    ⟨by simp [rules],fun _ h => False.elim (List.not_mem_nil h),KSort.subst_id _,sorted,
     Model.app_nullary.mpr ha⟩
  have enabled (a) (ha : w.M.rel ⟨seed,[]⟩ [] a) : w.Enabled s (groundRule s seed out attrs) a :=
    Frame.enabled_single rules ⟨_,_,matched a ha,.inl block⟩
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := live
    have step := Frame.step_of_unique law (enabled a ha) (matched a ha)
      ((rhs _ _ z).mpr hz) (fun y h => unique y z ((rhs _ _ y).mp h) hz)
    refine ⟨⟨a,Model.app_nullary.mpr ha,.cons step (.refl _)⟩,?_⟩
    rintro r ⟨σ,η,⟨mem,_,_,_,l⟩,_⟩
    rw [rules,List.mem_singleton] at mem
    subst r
    exact apart z hz (Model.app_nullary.mp l)
  · rintro ⟨⟨a,ha,path⟩,done⟩
    rcases SetImage.last path with rfl|⟨b,step⟩
    · exact False.elim (done _ (enabled a (Model.app_nullary.mp ha)).1)
    · obtain ⟨r,σ,η,_,⟨mem,_⟩,hit⟩ := law.closure _ _ _ step
      rw [rules,List.mem_singleton] at mem
      subst r
      exact (rhs σ η z).mp hit

theorem solve_sound (laws : Backend.runtime.Supports std) (valid : P1.Answerable x)
    {p : Pat} (ok : solve q (Context.make x (Backend.runtime.host x)) x = some p) :
    P2 std x [p] := by
  unfold solve at ok
  obtain ⟨check,ok⟩ := CheckedCall.guard_some ok
  unfold Image.check at check
  obtain ⟨start,ty,blocking,ps,total,ph,sep,mono,ground,listOK,num,fx⟩ := of_decide_eq_true check
  intro w hw s hs ρ sorted z
  have same := Option.some.inj (hs.symm.trans ty)
  subst s
  have f := Collapse.facts laws valid hw sorted
  have seed := Collapse.profiled ps
  have head := Collapse.profiled ph
  have apart := f.disjoint _ _ seed head rfl sep
  have live := f.total _ seed total [] trivial
  have block := hw.2.2.1 _ _ blocking
  obtain ⟨i,hi,fix⟩ := fixed_value f fx
  have hg (σ) : q.h.subst σ = q.h := by
    unfold Head.subst
    rw [mono]
    exact congrArg (Head.mk q.h.name) mono.symm
  have word (σ η k) : w.M.denote σ η q.token k ↔ held q w.M k := by
    simp [Image.token,Model.denote,KSort.subst_ground σ _ ground,held]
  have wrap (σ η v y) : w.M.denote σ η (q.wrap v) y ↔
      ∃ k, w.M.denote σ η v k ∧ w.M.rel q.h [i,k] y := by
    simp only [Image.wrap,Model.app_binary,hg,fix,exists_eq_left,exists_and_left]
  have carried (k) (h : held q w.M k) := f.b.model.tokens _ _ num k h
  have part (k y) (hk : w.M.carrier q.n k) (hr : w.M.rel q.h [i,k] y) :
      ¬ w.M.rel ⟨q.seed,[]⟩ [] y :=
    fun h => apart y ⟨[],trivial,h⟩ ⟨[i,k],⟨hi,hk,trivial⟩,hr⟩
  have image (σ η y) : w.M.denote σ η (q.wrap q.token) y ↔
      ∃ k, held q w.M k ∧ w.M.rel q.h [i,k] y := by simp only [wrap,word]
  have guardBy (v y) : w.M.denotes ρ (q.guardBy v) y ↔
      w.M.denotes ρ v y ∧ w.M.carrier q.s y ∧ Inhabits (held q w.M) := by
    change _ ∧ w.M.carrier (q.s.subst KSort.var) y ∧ Inhabits (w.M.denotes ρ q.token) ↔ _
    rw [KSort.subst_id]
    simp only [Inhabits,Model.denotes,word]
  simp only [Model.unionOf,List.mem_singleton,exists_eq_left,start]
  split at ok
  next r _ =>
    split at ok
    next _ _ g _ _ =>
      obtain ⟨pass,eq⟩ := CheckedCall.guard_some ok
      obtain ⟨rules,mg,dom,hook,fn⟩ := of_decide_eq_true pass
      cases Option.some.inj eq
      obtain ⟨j,hj,zero,modOne⟩ := mod_one (q := q) f num ground mg dom hook
      have func := Context.functional_sound (host := Backend.runtime.host x) valid hw
        (op := ⟨q.h,[q.l,q.n],q.s⟩) (by rw [hw.2.1]; exact head) fn
      have rhs (σ η y) : w.M.denote σ η (q.wrap (q.remainder g)) y ↔
          Inhabits (held q w.M) ∧ w.M.rel q.h [i,j] y := by
        simp only [wrap,modOne,and_assoc,exists_and_left,exists_eq_left]
      refine Iff.trans ?_ (once (s := q.s) (seed := q.seed) (attrs := q.attrs) (out := _) hw.2.2.2 sorted block (hw.2.1.symm ▸ rules) live rhs
        (fun a b ha hb => func.2 [i,j] ⟨hi,hj,trivial⟩ a b ha.2 hb.2)
        (fun y h => part j y hj h.2) z)
      rw [Image.reduced,guardBy,Model.denotes,wrap]
      constructor
      · rintro ⟨⟨k,hk,h⟩,_,inh⟩
        exact ⟨inh,(zero k).mp hk ▸ h⟩
      · exact fun h => ⟨⟨j,(zero j).mpr rfl,h.2⟩,
          f.b.model.symbols _ _ _ head.1 head.2 [i,j] ⟨hi,hj,trivial⟩ z h.2,h.1⟩
    next =>
      obtain ⟨pass,eq⟩ := CheckedCall.guard_some ok
      obtain ⟨rules,decls,test⟩ := of_decide_eq_true pass
      cases Option.some.inj eq
      obtain ⟨j,only⟩ := restricted_value f head test
      obtain ⟨d,_,found⟩ := List.any_eq_true.mp decls
      obtain ⟨fn,decl⟩ := Bool.and_eq_true_iff.mp found
      have hd : Declared (Context.make x (Backend.runtime.host x)).sig d ⟨q.h,[q.l,q.n],q.s⟩ := by unfold Declared; exact of_decide_eq_true decl
      obtain ⟨_,_,_,text⟩ := f.text
      have bound := text.attributes.functionBound _ _ hd fn
      rw [Model.denotes,image]
      refine once (s := q.s) (seed := q.seed) (attrs := q.attrs) (out := _) hw.2.2.2 sorted block (hw.2.1.symm ▸ rules) live image ?_ ?_ z
      · rintro a b ⟨k,hk,h⟩ ⟨l,hl,g⟩
        have same := (only i k a hi (carried k hk) h).trans (only i l b hi (carried l hl) g).symm
        subst l
        exact bound [i,k] ⟨hi,carried k hk,trivial⟩ a b h g
      · rintro y ⟨k,hk,h⟩
        exact part k y (carried k hk) h
  next r₀ r _ =>
    split at ok
    next _ a b _ =>
      split at ok
      next d _ =>
        obtain ⟨pass,eq⟩ := CheckedCall.guard_some ok
        obtain ⟨rules,ea,eb,ne,ta,tb,full,pd,fn,sd,dh⟩ := of_decide_eq_true pass
        cases Option.some.inj eq
        clear ok eq
        let u := q.rule q.token
        let v := q.nextRule a b d.name r.attrs
        have rs : w.sig.rules = [u,v] := hw.2.1.symm ▸ rules
        have dst := Collapse.profiled pd
        have last := Context.functional_sound (host := Backend.runtime.host x) valid hw
          (op := ⟨⟨d.name,[]⟩,[],q.s⟩) (by rw [hw.2.1]; exact dst) fn
        have dis := f.disjoint _ _ seed dst rfl sd
        have away := f.disjoint _ _ dst head rfl dh
        have splitRule (t) (m : t ∈ w.sig.rules) : t = u ∨ t = v := by simpa [rs] using m
        have headAt (σ η y) (m : w.MatchAt q.s v σ η y) :
            w.M.Produces ⟨q.h,[q.l,q.n],q.s⟩ y := by
          have sorted' := m.2.2.2.1.identity
          rw [hw.2.1] at sorted'
          have ca := (sorted' a (by rw [KSort.subst_id,ta]; exact listOK)).1
          have cb := (sorted' b (by rw [KSort.subst_id,tb]; exact num)).1
          rw [KSort.subst_id,ta] at ca
          rw [KSort.subst_id,tb] at cb
          have app : w.M.denote σ η (.app q.h [.var a,.var b]) y := m.2.2.2.2
          obtain ⟨i,k,left,right,h⟩ := Model.app_binary.mp app
          rw [hg,(Model.elem_iff ea).mp left,(Model.elem_iff eb).mp right] at h
          exact ⟨[η.elem a,η.elem b],⟨ca,cb,trivial⟩,h⟩
        have first (y) (hy : w.M.denotes ρ q.start y) :
            w.Enabled q.s u y ∧ w.MatchAt q.s u KSort.var ρ y := by
          have matchU : w.MatchAt q.s u KSort.var ρ y :=
            ⟨by simp [rs],fun _ h => False.elim (List.not_mem_nil h),KSort.subst_id _,sorted,hy⟩
          refine ⟨⟨⟨_,_,matchU,.inl block⟩,?_⟩,matchU⟩
          rintro t lt ⟨σ,η,m,_⟩
          rcases splitRule _ m.1 with rfl|rfl
          · exact (Int.lt_irrefl _ lt)
          · exact apart y ⟨[],trivial,Model.app_nullary.mp hy⟩ (headAt σ η y m)
        have second (y) (h : ∃ k, held q w.M k ∧ w.M.rel q.h [i,k] y) :
            w.Enabled q.s v y ∧ ∃ η, w.MatchAt q.s v KSort.var η y := by
          obtain ⟨k,hk,rel⟩ := h
          let η := (ρ.put a i).put b k
          have hη : η.Sorted w.sig KSort.var :=
            (sorted.put (by rw [KSort.subst_id,ta]; exact hi)).put
              (by rw [KSort.subst_id,tb]; exact carried k hk)
          have matchV : w.MatchAt q.s v KSort.var η y := by
            refine ⟨by simp [rs],fun _ h => False.elim (List.not_mem_nil h),KSort.subst_id _,hη,?_⟩
            change w.M.denote KSort.var η (.app q.h [.var a,.var b]) y
            rw [Model.app_binary,Head.subst_id]
            exact ⟨i,k,(Model.elem_iff ea).mpr (by simp [η,Valuation.put,ne]),
              (Model.elem_iff eb).mpr (by simp [η,Valuation.put]),rel⟩
          refine ⟨⟨⟨_,_,matchV,.inl block⟩,?_⟩,η,matchV⟩
          rintro t lt ⟨σ,ν,m,_⟩
          rcases splitRule _ m.1 with rfl|rfl
          · exact part k y (carried k hk) rel (Model.app_nullary.mp m.2.2.2.2)
          · exact Int.lt_irrefl _ lt
        rw [guardBy,Model.denotes,Model.app_nullary]
        constructor
        · rintro ⟨endVal,_,k,hk⟩
          obtain ⟨src,hsrc⟩ := live
          obtain ⟨en,m⟩ := first src (Model.app_nullary.mpr hsrc)
          obtain ⟨y,hy⟩ := f.total _ head full [i,k] ⟨hi,carried k hk,trivial⟩
          obtain ⟨mid,step,hm⟩ := hw.2.2.2.positive _ _ _ _ _ en m
            ⟨y,(image _ _ y).mpr ⟨k,hk,hy⟩⟩
          obtain ⟨active,η,matchV⟩ := second mid ((image _ _ mid).mp hm)
          have step' := Frame.step_of_unique hw.2.2.2 active matchV
            (y := z) (Model.app_nullary.mpr endVal)
            (fun t h => last.2 [] trivial t z (Model.app_nullary.mp h) endVal)
          refine ⟨⟨src,Model.app_nullary.mpr hsrc,.cons step (.cons step' (.refl _))⟩,?_⟩
          rintro t ⟨σ,ν,mt,_⟩
          rcases splitRule _ mt.1 with rfl|rfl
          · exact dis z ⟨[],trivial,Model.app_nullary.mp mt.2.2.2.2⟩ ⟨[],trivial,endVal⟩
          · exact away z ⟨[],trivial,endVal⟩ (headAt σ ν z mt)
        · rintro ⟨⟨src,hsrc,path⟩,done⟩
          have inh : Inhabits (held q w.M) := by
            cases path with
            | refl => exact False.elim (done _ (first _ hsrc).1.1)
            | cons step _ =>
              obtain ⟨t,σ,η,_,m,rhs⟩ := hw.2.2.2.closure _ _ _ step
              rcases splitRule _ m.1 with rfl|rfl
              · obtain ⟨k,hk,_⟩ := (image σ η _).mp rhs
                exact ⟨k,hk⟩
              · exact False.elim (apart _ ⟨[],trivial,Model.app_nullary.mp hsrc⟩ (headAt σ η _ m))
          rcases SetImage.last path with rfl|⟨y,h⟩
          · exact False.elim (done _ (first _ hsrc).1.1)
          obtain ⟨t,σ,η,_,m,rhs⟩ := hw.2.2.2.closure _ _ _ h
          rcases splitRule _ m.1 with rfl|rfl
          · exact False.elim (done _ (second z ((image σ η _).mp rhs)).1.1)
          · have endVal := Model.app_nullary.mp (show w.M.denote σ η (.app ⟨d.name,[]⟩ []) z from rhs)
            exact ⟨endVal,f.b.model.symbols _ _ _ dst.1 dst.2 [] trivial z endVal,inh⟩
      next => contradiction
    next => contradiction
  next => contradiction

theorem binary_sound (laws : Backend.runtime.Supports std) (valid : P1.Answerable x)
    {e : End} (hit : binary (Backend.runtime.host x) x = some e) :
    ∃ fs, e = .finals fs ∧ Writable x fs ∧ P2 std x fs := by
  unfold binary at hit
  repeat' first | split at hit | contradiction
  obtain ⟨_,_,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨_,ok,hit⟩ := CheckedCall.bind_some hit
  obtain ⟨write,eq⟩ := CheckedCall.guard_some hit
  exact ⟨_,(Option.some.inj eq).symm,(writable_iff _ _).mp write,solve_sound laws valid ok⟩

theorem dropped_sound (laws : Backend.runtime.Supports std) (valid : P1.Answerable x)
    {d : Drop} (ok : d.check (Context.make x (Backend.runtime.host x)) x = true) :
    P2 std x [d.out] := by
  obtain ⟨start,ty,rules,blocking,ps,total,ph,sep,fn,closed,nodes,tv,nv,ts,ns,
    num,integer,list,role,elem,range,_,_⟩ := of_decide_eq_true ok
  intro w hw s hs ρ sorted z
  have same := Option.some.inj (hs.symm.trans ty)
  subst s
  have f := Collapse.facts laws valid hw sorted
  have all : Backend.conversions.hooks x.signature w.choice w.M := laws.laws hw
  have coll : Backend.collections.hooks x.signature w.choice w.M := all.1.1.1.1.1.1
  obtain ⟨g⟩ := coll.2.2.1.observers _ list _ role (Collections.named_sound elem)
  obtain ⟨ri⟩ := f.ints _ num integer
  have empty (a) (ha : w.M.denotes ρ d.slice a) : g.pack [] = a := by
    obtain ⟨l,i,j,hl,hi,hj,rel⟩ := RangeMap.Runtime.ternary_parts ha
    rw [Model.denotes,Model.app_unary,Head.subst_id] at hl
    obtain ⟨v,hv,app⟩ := hl
    have typed := (f.b.sorted f.sorted (s := Collections.item) (p := d.input) ⟨tv,nv⟩).inside v hv
    rw [KSort.subst_id] at typed
    have eq := (g.elem _ (Collections.named_sound elem) v typed l).mp app
    rw [← eq,← ((Scalar.Spells.printInt 1).denotes ri ρ _).mp hi,
      ← ((Scalar.Spells.printInt 0).denotes ri ρ _).mp hj] at rel
    exact (g.range _ _ _ (Collections.named_sound range) integer integer ri ri [v] 1 0
      (by simpa using typed) (by decide) (by decide) (by simp) a).mp rel
  have prof := Collapse.profiled ph
  have seed := Collapse.profiled ps
  have unique := Context.functional_sound (host := Backend.runtime.host x) valid hw
    (op := ⟨d.wrap,[d.l],d.s⟩) (by rw [hw.2.1]; exact prof) fn
  have out (a) (ha : w.M.denotes ρ d.out a) :
      w.M.carrier d.l (g.pack []) ∧ w.M.rel d.wrap [g.pack []] a := by
    rw [Drop.out,Model.denotes,Model.app_unary,Head.subst_id] at ha
    obtain ⟨v,hv,rel⟩ := ha
    rw [empty _ hv]
    have typed := (f.b.sorted f.sorted (s := d.l) (p := d.slice) ⟨ts,ns⟩).inside v hv
    rw [KSort.subst_id] at typed
    exact ⟨typed,rel⟩
  simp only [Model.unionOf,List.mem_singleton,exists_eq_left,start]
  refine once (s := d.s) (seed := d.seed) (attrs := d.attrs) (out := d.out)
    hw.2.2.2 sorted (hw.2.2.1 _ _ blocking) (hw.2.1.symm ▸ rules)
    (f.total _ seed total [] trivial) ?_ ?_ ?_ z
  · intro σ η y
    rw [Model.denote_mono_eq σ η _ nodes,Model.denote_closed _ η ρ (P1.binderKinds_of_nodes nodes) closed]
    rfl
  · intro a b ha hb
    exact unique.2 [_] ⟨(out a ha).1,trivial⟩ a b (out a ha).2 (out b hb).2
  · intro y hy src
    exact f.disjoint _ _ seed prof rfl sep y ⟨[],trivial,src⟩
      ⟨[_],⟨(out y hy).1,trivial⟩,(out y hy).2⟩

theorem sound (laws : Backend.runtime.Supports std) (valid : P1.Answerable x)
    {e : End} (hit : detect (Backend.runtime.host x) x = some e) :
    ∃ fs, e = .finals fs ∧ Writable x fs ∧ P2 std x fs := by
  unfold detect at hit
  cases h : binary (Backend.runtime.host x) x with
  | some b =>
    rw [h] at hit
    exact binary_sound laws valid (h.trans hit)
  | none =>
    rw [h] at hit
    change dropped _ _ = _ at hit
    unfold dropped at hit
    obtain ⟨_,_,rest⟩ := CheckedCall.bind_some hit
    obtain ⟨test,eq⟩ := CheckedCall.guard_some rest
    obtain ⟨check,write⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨_,(Option.some.inj eq).symm,(writable_iff _ _).mp write,dropped_sound laws valid check⟩

end KoreLean.Rulings.HeldImage
