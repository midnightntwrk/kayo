import KoreLean.Backend.Runtime
import KoreLean.Proofs.Alternatives
import KoreLean.Rulings.Collapse
import KoreLean.Proofs.Results

namespace KoreLean.Rulings.Collapse
open Builtin Builtin.Collections Exec Exec.Refute Exec.Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M} {s t : KSort} {h a : Head}
  {p q : Pat} {ts : List KSort} {d : SymbolDecl}

structure Facts (ctx : Context) (M : Model) (ρ : Valuation M) : Prop where
  b : Normalize.Basis ctx M
  sorted : ρ.Sorted ctx.sig KSort.var
  text : ∃ std c u, ModelsText std ctx.sig c u M
  total : ∀ op, Written.Profiled ctx.sig op → ctx.total op.head = true → M.Total op
  disjoint : ∀ op op', Written.Profiled ctx.sig op → Written.Profiled ctx.sig op' →
    op.result = op'.result → ctx.separated op.head op'.head = true → M.Disjoint op op'
  lists : ListLaw ctx.sig M
  bools : Interprets booleans ctx.sig M
  ints : Interprets integers ctx.sig M

theorem profiled (ok : profile ctx h ts s = true) : Written.Profiled ctx.sig ⟨h,ts,s⟩ := by
  simpa only [profile,Bool.and_eq_true,beq_iff_eq,Written.Profiled] using ok

theorem direct_sound (extra : Extra ctx.sig ctx.readings M) (f : Facts ctx M ρ)
    (ok : direct ctx s = true) : Unique M s := by
  obtain ⟨_,_,_,text⟩ := f.text
  simp only [direct,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,
    List.any_eq_true] at ok
  rcases ok with old|⟨d,mem,localTest⟩
  case inr =>
    simp only [localBound,Bool.and_eq_true,List.contains_iff_mem] at localTest
    obtain ⟨⟨⟨reading,site⟩,single⟩,nodes⟩ := localTest
    obtain ⟨_,ext,cover⟩ := extra.cover
    obtain ⟨i,one⟩ := f.b.single _ f.sorted _ nodes single
    have hit (z) (hz : M.carrier s z) : z = i :=
      (one z).mp (Model.app_nullary.mpr (cover (ext _ _ reading) s d mem site z hz))
    exact fun a b ha hb => (hit a ha).trans (hit b hb).symm
  rcases old with ((⟨g,_,all⟩|mem)|⟨g,_,bound⟩)|⟨rfl,⟨d,_,bound⟩|⟨d,_,bound⟩⟩
  · unfold universal at all
    split at all
    next h x _ =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true] at all
      obtain ⟨⟨⟨elem,ty⟩,law⟩,d,_,fn,decl⟩ := all
      have hd : Declared ctx.sig d ⟨h,[x.ty],s⟩ := by unfold Declared; exact of_decide_eq_true decl
      have one := text.attributes.functionBound _ _ hd fn
      have v := (f.sorted x (by rwa [KSort.subst_id])).1
      rw [KSort.subst_id] at v
      have allValues (z) (hz : M.carrier s z) : M.rel h [ρ.elem x] z := by
        have value := forced text f.sorted law hz
        simpa [Model.denotes,Model.app_unary,Model.elem_iff elem,Head.subst_id] using value
      exact fun a b ha hb => one [ρ.elem x] ⟨v,trivial⟩ a b (allValues a ha) (allValues b hb)
    next => contradiction
  · exact f.b.oneSort s mem
  · unfold constantBound at bound
    split at bound
    next _ _ x h _ =>
      simp only [elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at bound
      obtain ⟨⟨ty,elem⟩,law⟩ := bound
      have one (v) (hv : M.carrier s v) : ∀ z, z = v ↔ M.rel h [] z := by
        have sorted : (ρ.put x v).Sorted ctx.sig KSort.var :=
          f.sorted.put (by rw [KSort.subst_id,ty]; exact hv)
        have same := (forced text sorted law hv).2
        intro z
        simpa only [Model.elem_iff elem,Model.app_nullary,Head.subst_id,Valuation.put,
          beq_self_eq_true,ite_true] using same z
      exact fun u v hu hv => (one v hv u).mpr ((one u hu u).mp rfl)
    · exact limited f.b text f.sorted bound
    · contradiction
  · unfold emptyBound at bound
    split at bound
    next n _ =>
      simp only [Bool.and_eq_true,beq_iff_eq] at bound
      obtain ⟨⟨⟨⟨⟨⟨name,num⟩,ty⟩,dom⟩,element⟩,prof⟩,mono⟩ := bound
      obtain ⟨z,_,empty,_⟩ := f.lists _ dom element
      obtain ⟨r⟩ := f.ints _ ty num
      have inj := f.b.injective _ (profiled prof) mono
      have zero := (r.carrier _).mpr ⟨(0:Int),rfl⟩
      intro x y hx hy
      have eq := inj [r.encode 0,x] [r.encode 0,y] ⟨zero,hx,trivial⟩ ⟨zero,hy,trivial⟩ z
        ((empty _ _ (named_sound name) num r x hx z).mpr rfl)
        ((empty _ _ (named_sound name) num r y hy z).mpr rfl)
      exact (List.cons.inj (List.cons.inj eq).2).1
    next => contradiction

  · unfold lookupBound at bound
    split at bound
    next t _ =>
      simp only [Bool.and_eq_true,beq_iff_eq] at bound
      obtain ⟨⟨⟨⟨dom,element⟩,name⟩,prof⟩,mono⟩ := bound
      have values := extra.lookup _ dom element _ (named_sound name)
      intro x y hx hy
      obtain ⟨a,ha,left⟩ := values x x hx hx
      obtain ⟨b,hb,right⟩ := values y x hy hx
      have eq := f.b.injective _ (profiled prof) mono [a,x] [b,y]
        ⟨ha,hx,trivial⟩ ⟨hb,hy,trivial⟩ x left right
      exact (List.cons.inj (List.cons.inj eq).2).1
    next => contradiction

theorem through_sound (extra : Extra ctx.sig ctx.readings M) (f : Facts ctx M ρ)
    (ok : through ctx s t h = true) : Unique M s := by
  simp only [through,projection,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨profile,full⟩,inj⟩,single⟩ := ok
  have prof := profiled profile
  have total := f.total _ prof full
  intro x y hx hy
  obtain ⟨v,l⟩ := total [x] ⟨hx,trivial⟩
  obtain ⟨u,r⟩ := total [y] ⟨hy,trivial⟩
  have typed := f.b.model.symbols _ _ _ prof.1 prof.2
  have eq := direct_sound extra f single v u (typed [x] ⟨hx,trivial⟩ v l) (typed [y] ⟨hy,trivial⟩ u r)
  subst u
  exact (List.cons.inj (f.b.injective _ prof inj [x] [y] ⟨hx,trivial⟩ ⟨hy,trivial⟩ v l r)).1

theorem boolean_sound (f : Facts ctx M ρ) {g : Head} (ok : boolean ctx s t h g = true) :
    Unique M s := by
  simp only [boolean,projection,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨dom,ty⟩,⟨ph,full⟩,inj⟩,pg⟩,other⟩,sep⟩ := ok
  obtain ⟨r⟩ := f.bools t ty dom
  have a := profiled ph
  have b := profiled pg
  have diff := f.disjoint _ _ a b rfl sep
  intro x y hx hy
  obtain ⟨u,hu⟩ := f.total _ a full [x] ⟨hx,trivial⟩
  obtain ⟨v,hv⟩ := f.total _ a full [y] ⟨hy,trivial⟩
  obtain ⟨w,hw⟩ := f.total _ b other [x] ⟨hx,trivial⟩
  have uw : u ≠ w := fun e => diff w ⟨[x],⟨hx,trivial⟩,e ▸ hu⟩ ⟨[x],⟨hx,trivial⟩,hw⟩
  have vw : v ≠ w := fun e => diff w ⟨[y],⟨hy,trivial⟩,e ▸ hv⟩ ⟨[x],⟨hx,trivial⟩,hw⟩
  have out := f.b.model.symbols _ _ _ a.1 a.2
  obtain ⟨i,rfl⟩ := (r.carrier u).mp (out [x] ⟨hx,trivial⟩ _ hu)
  obtain ⟨j,rfl⟩ := (r.carrier v).mp (out [y] ⟨hy,trivial⟩ _ hv)
  obtain ⟨k,rfl⟩ := (r.carrier w).mp (f.b.model.symbols _ _ _ b.1 b.2 [x] ⟨hx,trivial⟩ _ hw)
  have same : i = j := by
    change Bool at i j k
    cases i <;> cases j <;> cases k <;> first | rfl | contradiction
  subst j
  exact (List.cons.inj (f.b.injective _ a inj [x] [y] ⟨hx,trivial⟩ ⟨hy,trivial⟩ _ hu hv)).1

theorem singleton_sound (extra : Extra ctx.sig ctx.readings M) (f : Facts ctx M ρ)
    (ok : singleton ctx s = true) : Unique M s := by
  rcases Bool.or_eq_true_iff.mp ok with first | rest
  · exact direct_sound extra f first
  obtain ⟨_,_,either⟩ := List.any_eq_true.mp rest
  rcases Bool.or_eq_true_iff.mp either with legs|test
  · exact (Bool.or_eq_true_iff.mp legs).elim (through_sound extra f) (through_sound extra f)
  obtain ⟨_,_,bound⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp test).2
  exact boolean_sound f bound

theorem vertex_sound (f : Facts ctx M ρ) (ok : vertex ctx s p = true) :
    Inhabits (M.denotes ρ p) ∧ Included (M.denotes ρ p) (M.carrier s) := by
  simp only [vertex,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨f.b.inhabited ρ f.sorted _ (Checked.of_patternOK ok.1.1 ok.1.2).2 ok.2,
    Model.Sorted.of_patternOK f.b.model ok.1.2 ok.1.1 f.sorted⟩

theorem empty_sound (f : Facts ctx M ρ) {n : KSort} {text : String} {v : Pat}
    (live : vertex ctx item v = true)
    (ok : Unwritten.emptyMake ctx.sig ctx.inhabited (.app h [.dv n text,v]) = some t) :
    ∃ z, M.carrier t z ∧ Value M ρ (.app h [.dv n text,v]) z := by
  simp only [Unwritten.emptyMake] at ok
  split at ok
  next l _ =>
    split at ok
    next good =>
      cases Option.some.inj ok
      obtain ⟨name,ty,num,dom,element,_,zero,_⟩ := good
      obtain ⟨z,hz,empty,_⟩ := f.lists _ dom element
      obtain ⟨r⟩ := f.ints n ty num
      obtain ⟨⟨a,ha⟩,typed⟩ := vertex_sound f live
      have count : Value M ρ (.dv n text) (r.encode 0) := (Scalar.Spells.int zero).denotes r ρ
      refine ⟨z,hz,fun y => ?_⟩
      rw [Model.denotes,Model.app_binary,Head.subst_id]
      constructor
      · rintro ⟨k,b,hk,hb,hit⟩
        rw [← (count k).mp hk] at hit
        exact (empty _ _ (named_sound name) num r b (typed b hb) y).mp hit
      · exact fun eq => ⟨_,a,(count _).mpr rfl,ha,(empty _ _ (named_sound name) num r a (typed _ ha) y).mpr eq⟩
    next => contradiction
  next => contradiction

theorem image_sound (f : Facts ctx M ρ) {g : Formula}
    (law : constantImage ctx s t h a g = true)
    (live : vertex ctx s (.app a []) = true) {v : M.Val} (hv : M.carrier t v) :
    ∀ z, M.rel h [v] z ↔ M.denotes ρ (.app a []) z := by
  unfold constantImage at law
  split at law
  next _ _ _ _ x _ =>
    simp only [elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at law
    obtain ⟨⟨ty,elem⟩,eq⟩ := law
    obtain ⟨_,_,_,text⟩ := f.text
    obtain ⟨⟨u,hu⟩,typed⟩ := vertex_sound f live
    have sorted : (ρ.put x v).Sorted ctx.sig KSort.var :=
      f.sorted.put (by rw [KSort.subst_id,ty]; exact hv)
    intro z
    have same := (forced text sorted eq (typed u hu)).2 z
    have fit : M.rel a [] z → M.carrier s z := by
      intro hz
      exact typed _ (Model.app_nullary.mpr (by rw [Head.subst_id]; exact hz))
    change (M.denote KSort.var (ρ.put x v) (.app a []) z ∧ M.carrier (s.subst KSort.var) z) ↔
      M.denote KSort.var (ρ.put x v) (.app h [.var x]) z at same
    simp [Model.app_nullary,Model.app_unary,Head.subst_id,KSort.subst_id,
      Model.elem_iff elem,Valuation.put] at same
    rw [Model.denotes,Model.app_nullary,Head.subst_id]
    exact same.symm.trans (and_iff_left_of_imp fit)
  next => contradiction

theorem replaceable_sound (extra : Extra ctx.sig ctx.readings M) (f : Facts ctx M ρ)
    (ok : replaceable ctx a p = true) :
    M.denotes ρ p = M.denotes ρ (.app a []) := by
  unfold replaceable at ok
  split at ok
  next h g n text v =>
    split at ok
    next s l _ _ =>
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,List.any_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨prof,full⟩,live⟩,arg⟩,made⟩,test⟩ := ok
      obtain ⟨x,hx,val⟩ := empty_sound f arg made
      funext z
      apply propext
      refine (val.unary h z).trans ?_
      rcases test with single | ⟨_,_,law⟩
      · obtain ⟨⟨u,hu⟩,typed⟩ := vertex_sound f live
        have one := singleton_sound extra f single
        have hp := profiled prof
        have fits := f.b.model.symbols _ _ _ hp.1 hp.2 [x] ⟨hx,trivial⟩
        obtain ⟨w,hw⟩ := f.total _ hp full [x] ⟨hx,trivial⟩
        exact ⟨fun hz => one u z (typed u hu) (fits z hz) ▸ hu,
          fun hz => one w z (fits w hw) (typed z hz) ▸ hw⟩
      · exact image_sound f law live hx z
    next => contradiction
  next => contradiction

theorem rewrite_sound (extra : Extra ctx.sig ctx.readings M) (f : Facts ctx M ρ)
    (ok : rewrite ctx p = some q) :
    M.denotes ρ p = M.denotes ρ q := by
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some ok
  dsimp only at hit
  split at hit
  next good =>
    cases Option.some.inj hit
    exact replaceable_sound extra f (Bool.and_eq_true_iff.mp good).2
  next => contradiction

theorem inside_sound (extra : Extra ctx.sig ctx.readings M) (f : Facts ctx M ρ)
    (ok : inside ctx p = some q) :
    M.denotes ρ p = M.denotes ρ q := by
  unfold inside at ok
  cases first : rewrite ctx p with
  | some r =>
    rw [first] at ok
    cases Option.some.inj ok
    exact rewrite_sound extra f first
  | none =>
    rw [first] at ok
    change under ctx p = some q at ok
    unfold under at ok
    split at ok
    next =>
      obtain ⟨r,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
      have eq := rewrite_sound extra f hit
      unfold Model.denotes at *
      funext z
      apply propext
      rw [Model.app_unary,Model.app_unary,eq]
    next => contradiction

theorem facts {std : Standard} {x : Request} {w : Frame} {ρ : Valuation w.M}
    (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var) :
    Facts (Context.make x (Backend.runtime.host x)) w.M ρ := by
  have laws : Backend.conversions.hooks x.signature w.choice w.M := support.laws hw
  let ctx := Context.make x (Backend.runtime.host x)
  have sig : w.sig = ctx.sig := hw.2.1
  have text := hw.2.2.2.text
  rw [sig] at text hρ
  exact ⟨Backend.runtime_sound.basis support valid w hw,hρ,⟨_,_,_,text⟩,
    fun op prof total => Context.total_sound (host := Backend.runtime.host x) valid hw
      (sig.symm ▸ prof) total,
    fun _ _ a b e test => Context.separated_sound (host := Backend.runtime.host x) valid hw
      (sig.symm ▸ a) (sig.symm ▸ b) e test,
    laws.1.2,(Backend.runtime_sound.tokens laws).bools,(Backend.runtime_sound.tokens laws).ints⟩

end KoreLean.Rulings.Collapse
