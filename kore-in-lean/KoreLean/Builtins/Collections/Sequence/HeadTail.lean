import KoreLean.Builtins.Collections.Sequence.Compact
import KoreLean.Builtins.Collections.Meet.Sound

namespace KoreLean.Builtin.Collections.Sequence.Compact

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
  {c : Call} {r : Roles}

/-- Match a head and a frame without enumerating all cuts of a repeated list. -/
def headTail (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [.app unit [], .bin .conj s (.app cat [.app elem [p],q]) src@(.app mk [.dv t text,a])] =>
    More.withRole u .list s fun r =>
    number u t text fun n =>
      if c.op.head = r.concat ∧ unit = r.unit ∧ cat = r.concat ∧ elem = r.elem ∧
          named u.sig mk [t,item] r.sort "LIST.make" = true ∧ u.accept a = true ∧ 0 < n ∧
          u.sig.result? p = some item ∧ p.every (P1.nodeOK u.sig []) = true ∧
          u.sig.result? q = some r.sort ∧ q.every (P1.nodeOK u.sig []) = true ∧
          u.sig.result? src = some r.sort ∧ src.every (P1.nodeOK u.sig []) = true then
        let tail := Pat.app mk [.dv t (toString (n-1)),a]
        .value (Meet.render r.sort src [[(item,p,a),(r.sort,q,tail)]])
      else .unknown
  | _ => .unknown

private theorem cons_iff (g : More.Library u.sig M .list r) {p q : Pat}
    (lp : Included (M.denotes ρ p) (M.carrier item))
    (lq : Included (M.denotes ρ q) (M.carrier r.sort))
    {x : M.Val} {xs : Rows M.Val} (ty : M.carrier item x) (ready : Ready .list (M.carrier item) xs) :
    M.denotes ρ (.app r.concat [.app r.elem [p],q]) (g.pack ((x,x)::xs)) ↔
      M.denotes ρ p x ∧ M.denotes ρ q (g.pack xs) := by
  have one (y) (hy : M.carrier item y) : Ready .list (M.carrier item) [(y,y)] := by
    simp [Ready,hy]
  have cons (y) (hy : M.carrier item y) (ys) (hys : Ready .list (M.carrier item) ys) :
      Ready .list (M.carrier item) ((y,y)::ys) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · exact ⟨hy,hy,fun _ => rfl⟩
    · exact hys e mem
  simp only [Model.denotes,Model.app_binary,Model.app_unary,Head.subst_id]
  constructor
  · rintro ⟨a,b,⟨y,hy,elem⟩,hb,rel⟩
    have yt := lp _ hy
    obtain ⟨ys,hys,_,eq⟩ := g.generated _ (lq _ hb)
    rw [← (g.single (by decide) _ yt _).mp elem,← eq] at rel
    have packed := ((g.join _ _ (one y yt) hys (.inl rfl) (.inl rfl) _).mp rel).2
    have same := (g.faithful _ _ (cons y yt ys hys) (.inl rfl) (cons x ty xs ready)
      (.inl rfl) packed).2 rfl
    obtain ⟨xy,rfl⟩ := List.cons.inj same
    exact ⟨(Prod.mk.inj xy).1 ▸ hy,eq.symm ▸ hb⟩
  · rintro ⟨hx,hxs⟩
    exact ⟨_,_,⟨x,hx,(g.single (by decide) _ ty _).mpr rfl⟩,hxs,
      (g.join _ _ (one x ty) ready (.inl rfl) (.inl rfl) _).mpr ⟨.inl rfl,rfl⟩⟩

private theorem render_cons (g : More.Library u.sig M .list r) {p q src a tail : Pat}
    (lp : Included (M.denotes ρ p) (M.carrier item))
    (lq : Included (M.denotes ρ q) (M.carrier r.sort))
    (ls : Included (M.denotes ρ src) (M.carrier r.sort))
    {x : M.Val} {xs : Rows M.Val} (ty : M.carrier item x) (ready : Ready .list (M.carrier item) xs)
    (va : Value M ρ a x) (vt : Value M ρ tail (g.pack xs))
    (vs : Value M ρ src (g.pack ((x,x)::xs))) :
    SameRegion (M.denotes ρ (.app r.concat [.app r.unit [],
      .bin .conj r.sort (.app r.concat [.app r.elem [p],q]) src]))
      (M.denotes ρ (Meet.render r.sort src [[(item,p,a),(r.sort,q,tail)]])) := by
  have good : Ready .list (M.carrier item) ((x,x)::xs) := by
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · exact ⟨ty,ty,fun _ => rfl⟩
    · exact ready _ mem
  intro z
  rw [Meet.render_iff _ (ls z),vs]
  have join := g.join [] _ (by simp [Ready]) good (.inl rfl) (.inl rfl) z
  have con := cons_iff g lp lq ty ready
  rw [Model.denotes,Model.app_binary,Head.subst_id]
  constructor
  · rintro ⟨v,w,hv,hw,rel⟩
    rw [Model.app_nullary,Head.subst_id,g.unit] at hv
    rw [Model.denote,Model.binary] at hw
    obtain ⟨hp,rfl⟩ := And.intro hw.1 ((vs w).mp hw.2)
    rw [← hv] at rel
    obtain ⟨hx,hxs⟩ := con.mp hp
    refine ⟨(join.mp rel).2,_,.head _,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · exact ⟨x,hx,(va _).mpr rfl⟩
    · cases List.mem_singleton.mp mem
      exact ⟨_,hxs,(vt _).mpr rfl⟩
  · rintro ⟨eq,sol,mem,joint⟩
    cases List.mem_singleton.mp mem
    obtain ⟨v,hp,hv⟩ := joint _ (.head _)
    obtain ⟨w,hq,hw⟩ := joint _ (.tail _ (.head _))
    refine ⟨g.pack [],_,?_,?_,join.mpr ⟨.inl rfl,eq⟩⟩
    · rw [Model.app_nullary,Head.subst_id,g.unit]
    · rw [Model.denote,Model.binary]
      exact ⟨con.mpr ⟨((va v).mp hv).symm ▸ hp, ((vt w).mp hw).symm ▸ hq⟩,(vs _).mpr rfl⟩

theorem headTail_correct (b : Basis u choice M ρ c) (laws : RangeLaws u.sig choice M)
    (sorted : M.Sorted u.sig) (typed : ρ.Sorted u.sig KSort.var) :
    CorrectResult M ρ c (headTail u c) := by
  unfold headTail
  split
  next unit s cat elem p q mk t text a args =>
    apply More.withRole_correct b
    intro r sort g
    apply number_correct b
    intro dom ri n vn
    split
    next ok =>
      obtain ⟨head,rfl,rfl,rfl,mark,ha,pos,sp,tp,sq,tq,ss,ts⟩ := ok
      subst s
      have ty := b.atoms.typed _ ha
      have va : Value M ρ a (b.atoms.value a) := b.atoms.exactValue _ ha
      have make (m : Int) (ge : 0 ≤ m) := laws.make _ g _ _ (named_sound mark) dom ri m _ ty
        (some m.toNat) (.inl (by simp [makeWindow,ge]))
      have vt : Value M ρ (.dv t (toString (n-1))) (ri.encode (n-1)) :=
        (Scalar.Spells.printInt (n-1)).denotes ri ρ
      have vs : Value M ρ (.app mk [.dv t text,a])
          (g.pack (List.replicate n.toNat (b.atoms.value a,b.atoms.value a))) :=
        fun z => (vn.binary va _ z).trans (make n (by omega) z)
      rw [show n.toNat = (n-1).toNat + 1 by omega,List.replicate_succ] at vs
      change SameRegion (M.denotes ρ (.app c.op.head c.args)) _
      rw [args,head]
      refine render_cons g (sorted.of_every _ _ tp sp ρ typed) (sorted.of_every _ _ tq sq ρ typed)
        (sorted.of_every _ _ ts ss ρ typed) ty ?_ va
        (fun z => (vt.binary va _ z).trans (make (n-1) (by omega) z)) vs
      intro e he
      rw [List.eq_of_mem_replicate he]
      exact ⟨ty,ty,fun _ => rfl⟩
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.Sequence.Compact
