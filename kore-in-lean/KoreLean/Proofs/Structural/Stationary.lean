import KoreLean.Backend.Runtime
import KoreLean.Proofs.Backend
import KoreLean.Rulings.Stationary

namespace KoreLean.Rulings.Stationary
open Builtin Exec

variable {x : Request} {std : Standard} {w : Frame} {host : Host}
  {ρ η : Valuation w.M} {σ : SortEnv} {z : w.M.Val}

theorem sameArgs (valid : P1.Answerable x) (hw : w.Realizes std x)
    (hρ : ρ.Sorted w.sig KSort.var) (hη : η.Sorted w.sig σ)
    {h : Head} {ps qs : List Pat}
    (inj : (Context.make x host).injective h = true)
    (tp : (Pat.app h ps).every (P1.nodeOK w.sig []) = true)
    (tq : (Pat.app h qs).every (P1.nodeOK w.sig []) = true)
    (left : w.M.denotes ρ (.app h ps) z) (right : w.M.denote σ η (.app h qs) z) :
    ∃ xs, w.M.denoteArgs KSort.var ρ ps xs ∧ w.M.denoteArgs KSort.var η qs xs := by
  obtain ⟨ts,_,prof,args,kids⟩ := Context.app_profile tp
  obtain ⟨us,_,other,types,children⟩ := Context.app_profile tq
  have eq : ts = us := congrArg Prod.fst (Option.some.inj (prof.1.symm.trans other.1))
  subst us
  rw [Model.denotes,Model.denote,Head.subst_id] at left
  rw [Model.denote,show h.subst σ = h from Context.head_fixed prof σ] at right
  obtain ⟨xs,hx,l⟩ := left
  obtain ⟨ys,hy,r⟩ := right
  have sorted := hw.2.2.2.text.sorted
  have same := Context.injective_sound (host := host) valid hw prof inj xs ys
    (sorted.args_of_every ps ts kids args ρ hρ xs hx)
    (sorted.args_of_every qs ts children types η hη ys hy) z l r
  subst ys
  rw [Model.denoteArgs_mono σ η qs children] at hy
  exact ⟨xs,hx,hy⟩

private theorem buffer (support : Backend.runtime.Supports std) (hw : w.Realizes std x)
    {p q : Pat} {s : KSort} (ok : buffersApart x.signature s p q = true)
    (left : w.M.denotes ρ p z) (right : w.M.denotes ρ q z) : False := by
  have h : Backend.conversions.hooks x.signature w.choice w.M := support.laws hw
  have laws : Buffer.Laws x.signature w.M := h.1.1.2
  unfold buffersApart at ok
  split at ok
  next known =>
    obtain ⟨r⟩ := laws.values s known.1 known.2
    split at ok
    next a b ha hb =>
      have l := (Buffer.read_sound laws r ha (ρ := ρ)).2
      have t := (Buffer.read_sound laws r hb (ρ := ρ)).2
      exact (bne_iff_ne.mp ok) (r.injective _ _ (((l z).mp left).trans ((t z).mp right).symm))
    next => contradiction
  next => contradiction

private theorem basis (support : Backend.runtime.Supports std) (hw : w.Realizes std x)
    (hρ : ρ.Sorted w.sig KSort.var) :
    Nonempty (RangeMap.Basis (ranges (Context.make x host)) w.choice w.M ρ) := by
  have h : Backend.conversions.hooks x.signature w.choice w.M := support.laws hw
  have c : Backend.collections.hooks x.signature w.choice w.M := h.1.1.1.1.1.1
  have d : defaultPlugin.spec x.signature w.choice w.M := c.1.1.1
  have spec : rangeMapPlugin.spec x.signature w.choice w.M := d.2.2.2.1
  have sorted := hw.2.2.2.text.sorted
  rw [hw.2.1] at sorted hρ
  obtain ⟨atoms⟩ := RangeMap.reader_sound _ x.readings _ hw.2.2.1 _ sorted spec.2 ρ hρ
  exact ⟨⟨spec.1,spec.2.2.2.2.1,hw.2.2.1,sorted,atoms⟩⟩

theorem wrapped_sound (support : Backend.runtime.Supports std)
    (valid : P1.Answerable x) (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var)
    {h : Head} {p q : Pat} {f : Formula}
    (ok : wrapped (Context.make x (Backend.runtime.host x)) h p q f = true)
    (tp : (Pat.app h [p]).every (P1.nodeOK w.sig []) = true)
    (tq : (Pat.app h [q]).every (P1.nodeOK w.sig []) = true)
    (l : w.M.denotes ρ (.app h [p]) z) (r : w.M.denotes ρ (.app h [q]) z) : False := by
  unfold wrapped at ok
  split at ok
  next s _ _ _ _ u _ v _ _ =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨ne,eu,ev,ty⟩,profile⟩,heads⟩,ps⟩,qs⟩,apart⟩,law⟩ := ok
    have b := Backend.runtime_sound.basis support valid w hw
    have prof : Written.Profiled x.signature (Written.operation KSort.var h [u] s) := by
      simp only [Written.Profiled,Written.operation,Written.argumentSorts,Head.subst_id,
        List.map_cons,List.map_nil,KSort.subst_id]
      exact ⟨profile,heads⟩
    have inj := Written.injective (ws := [v]) (t := s)
      (zs := [.bin .conj u.ty (.var u) (.var v)]) b.model prof
      (fun ν sorted y hy => (b.stated _ _ law ν sorted y (by rwa [KSort.subst_id] at hy)).2)
      (by simp [Written.Elements,eu]) (by simp [Written.Elements,ev]) (by simp [ne])
      (by simp [Written.argumentSorts,ty]) (.cons (.inl ⟨rfl,rfl⟩) .nil)
    simp only [Written.operation,Written.argumentSorts,Head.subst_id,
      List.map_cons,List.map_nil,KSort.subst_id] at inj
    rw [hw.2.1] at tp tq hρ
    obtain ⟨_,_,_,_,kids⟩ := Context.app_profile tp
    obtain ⟨_,_,_,_,other⟩ := Context.app_profile tq
    rw [Model.denotes,Model.app_unary,Head.subst_id] at l r
    obtain ⟨a,ha,ra⟩ := l
    obtain ⟨d,hd,rd⟩ := r
    have ca := b.model.of_every _ _ (kids _ (.head _)) ps ρ hρ a ha
    have cd := b.model.of_every _ _ (other _ (.head _)) qs ρ hρ d hd
    cases (List.cons.inj (inj [a] [d] ⟨ca,trivial⟩ ⟨cd,trivial⟩ z ra rd)).1
    exact Normalize.separates valid hw b.tokens _ _ _ ⟨ps,kids _ (.head _)⟩
      ⟨qs,other _ (.head _)⟩ ρ hρ apart a ha hd
  next => contradiction

theorem excludes_sound (support : Backend.runtime.Supports std)
    (valid : P1.Answerable x) (hw : w.Realizes std x)
    (hρ : ρ.Sorted w.sig KSort.var) (hη : η.Sorted w.sig σ)
    {p q : Pat} (ok : excludes (Context.make x (Backend.runtime.host x)) p q = true)
    (tp : p.every (P1.nodeOK w.sig []) = true) (tq : q.every (P1.nodeOK w.sig []) = true)
    (left : w.M.denotes ρ p z) (right : w.M.denote σ η q z) : False := by
  obtain ⟨base⟩ := basis (host := Backend.runtime.host x) support hw hρ
  unfold excludes at ok
  split at ok
  next =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.or_eq_true] at ok
    obtain ⟨⟨⟨⟨rfl,inj⟩,rfl⟩,elem⟩,apart⟩ := ok
    obtain ⟨_,l,r⟩ := sameArgs (host := Backend.runtime.host x) valid hw hρ hη inj tp tq left right
    simp only [Model.denoteArgs,Model.elem_iff elem] at l r
    obtain ⟨a,_,rfl,ha,b,_,rfl,hb,rfl⟩ := l
    obtain ⟨_,_,eq,ea,_,_,eq',eb,_⟩ := r
    cases eq
    cases eq'
    have eq : a = b := ea.trans eb.symm
    rw [← eq] at hb
    exact apart.elim (fun buf => buffer support hw buf ha hb)
      (fun maps => maps.elim (fun keys => RangeMap.Runtime.apartKeys_sound base keys ha hb)
        (fun binds => RangeMap.Runtime.apartBindings_sound base binds ha hb))
  next =>
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨rfl,closed⟩,kind⟩,test⟩ := ok
    rcases Bool.or_eq_true_iff.mp test with keys|wrapped
    case inr =>
      obtain ⟨_,_,yes⟩ := List.any_eq_true.mp wrapped
      rw [Model.denote_mono σ η tq,Model.denotes,Model.app_unary,Head.subst_id] at right
      obtain ⟨a,ha,hit⟩ := right
      rw [Model.denote_closed KSort.var η ρ kind closed] at ha
      exact wrapped_sound support valid hw hρ yes tp tq left
        (Model.app_unary.mpr ⟨a,ha,by rw [Head.subst_id]; exact hit⟩)
    obtain ⟨inj,apart⟩ := Bool.and_eq_true_iff.mp keys
    obtain ⟨_,l,r⟩ := sameArgs (host := Backend.runtime.host x) valid hw hρ hη inj tp tq left right
    rw [Model.denoteArgs] at l r
    obtain ⟨a,_,rfl,ha,_⟩ := l
    obtain ⟨_,_,eq,hb,_⟩ := r
    cases eq
    rw [Model.denote_closed KSort.var η ρ kind closed] at hb
    exact RangeMap.Runtime.apartKeys_sound base apart ha hb
  next => contradiction

theorem sound (support : Backend.runtime.Supports std) (valid : P1.Answerable x)
    (ok : check (Context.make x (Backend.runtime.host x)) x.start = true) : P2 std x [x.start] := by
  unfold check at ok
  split at ok
  · exact P2.no_rules (by assumption)
  next r rules =>
    obtain ⟨⟨test,tp⟩,tq⟩ := (by simp only [Bool.and_eq_true] at ok; exact ok :
      (excludes (Context.make x (Backend.runtime.host x)) x.start r.lhs = true ∧
        x.start.every (P1.nodeOK x.signature []) = true) ∧ r.lhs.every (P1.nodeOK x.signature []) = true)
    intro w hw s _ ρ hρ z
    have fixed := Frame.stationary hw.2.2.2 (s := s) (a := w.M.denotes ρ x.start) (by
      rintro y hy t ⟨σ,η,⟨mem,_,_,hη,hit⟩,_⟩
      have eq : w.sig.rules = [r] := by rw [hw.2.1]; exact rules
      rw [eq,List.mem_singleton] at mem
      subst t
      rw [← hw.2.1] at tp tq
      exact excludes_sound support valid hw hρ hη test tp tq hy hit)
    rw [fixed z]
    simp [Model.unionOf]
  next => contradiction

end KoreLean.Rulings.Stationary
