module

public import KayoPrelude.Refine

@[expose] public section
namespace KayoPrelude

def leakTrace {Ev L : Type} (leak : Ev → Option L) (es : List Ev) : List L := es.filterMap leak

theorem leakTrace_append {Ev L : Type} (leak : Ev → Option L) (es1 es2 : List Ev) :
    leakTrace leak (es1 ++ es2) = leakTrace leak es1 ++ leakTrace leak es2 :=
  List.filterMap_append

def RunObs.filterEv {E : Iface} {Ev L : Type} (f : Ev → Option L) : RunObs E Ev → Option (RunObs E L)
  | .ev e => (f e).map .ev
  | .ret => some .ret
  | .abort => some .abort
  | .call q => some (.call q)
  | .answer q r => some (.answer q r)

def leakView {E : Iface} {Ev L : Type} (leak : Ev → Option L) (o : List (RunObs E Ev)) :
    List (RunObs E L) :=
  o.filterMap (RunObs.filterEv leak)

section View

variable {E F : Iface} {Ev L L' : Type}

theorem leakView_append (leak : Ev → Option L) (o1 o2 : List (RunObs E Ev)) :
    leakView leak (o1 ++ o2) = leakView leak o1 ++ leakView leak o2 :=
  List.filterMap_append

theorem leakView_evs (leak : Ev → Option L) (es : List Ev) :
    leakView (E := E) leak (RunObs.evs es) = RunObs.evs (leakTrace leak es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ih' : List.filterMap (RunObs.filterEv (E := E) leak) (List.map RunObs.ev es) =
        List.map RunObs.ev (List.filterMap leak es) := ih
    simp only [leakView, leakTrace, RunObs.evs, List.map_cons, List.filterMap_cons,
      RunObs.filterEv]
    cases leak e with
    | none => exact ih'
    | some l => exact congrArg (RunObs.ev l :: ·) ih'

theorem leakView_end (leak : Ev → Option L) (k : End E F) :
    leakView leak [(k.obs : RunObs E Ev)] = [(k.obs : RunObs E L)] := by
  cases k <;> rfl

theorem leakView_bind (leak : Ev → Option L) (g : L → Option L') (o : List (RunObs E Ev)) :
    leakView (fun e => (leak e).bind g) o = (leakView leak o).filterMap (RunObs.filterEv g) := by
  simp only [leakView, List.filterMap_filterMap]
  congr 1
  funext x
  cases x with
  | ev e => simp only [RunObs.filterEv]; cases leak e <;> rfl
  | ret => rfl
  | abort => rfl
  | call q => rfl
  | answer q r => rfl

inductive ObsCompat : List (RunObs E L) → List (RunObs E L) → Prop where
  | nil_left (b : List (RunObs E L)) : ObsCompat [] b
  | nil_right (a : List (RunObs E L)) : ObsCompat a []
  | cons (x : RunObs E L) {a b : List (RunObs E L)} : ObsCompat a b → ObsCompat (x :: a) (x :: b)
  | diverge {q : E.Q} {r1 r2 : Out (E.R q)} (a b : List (RunObs E L)) :
      r1 ≠ r2 → ObsCompat (.answer q r1 :: a) (.answer q r2 :: b)

namespace ObsCompat

theorem symm {a b : List (RunObs E L)} (h : ObsCompat a b) : ObsCompat b a := by
  induction h with
  | nil_left b => exact .nil_right b
  | nil_right a => exact .nil_left a
  | cons x _ ih => exact .cons x ih
  | diverge a b hne => exact .diverge b a (Ne.symm hne)

theorem prefix_left (a c : List (RunObs E L)) : ObsCompat a (a ++ c) := by
  induction a with
  | nil => exact .nil_left _
  | cons x a ih => exact .cons x ih

theorem refl (a : List (RunObs E L)) : ObsCompat a a := by
  have := prefix_left a []
  rwa [List.append_nil] at this

theorem filterMap (g : L → Option L') {a b : List (RunObs E L)} (h : ObsCompat a b) :
    ObsCompat (a.filterMap (RunObs.filterEv g)) (b.filterMap (RunObs.filterEv g)) := by
  induction h with
  | nil_left b => exact .nil_left _
  | nil_right a => exact .nil_right _
  | cons x _ ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    cases RunObs.filterEv g x with
    | none => exact ih
    | some y => exact .cons y ih
  | diverge a b hne =>
    simp only [List.filterMap_cons, RunObs.filterEv]
    exact .diverge _ _ hne

theorem of_prefix {a a' b b' : List (RunObs E L)} (h : ObsCompat a' b')
    (ha : a <+: a') (hb : b <+: b') : ObsCompat a b := by
  induction h generalizing a b with
  | nil_left _ =>
    cases List.prefix_nil.mp ha
    exact .nil_left b
  | nil_right _ =>
    cases List.prefix_nil.mp hb
    exact .nil_right a
  | cons x _ ih =>
    cases a with
    | nil => exact .nil_left b
    | cons y a =>
      cases b with
      | nil => exact .nil_right _
      | cons z b =>
        obtain ⟨rfl, ha'⟩ := List.cons_prefix_cons.mp ha
        obtain ⟨rfl, hb'⟩ := List.cons_prefix_cons.mp hb
        exact .cons _ (ih ha' hb')
  | diverge _ _ hne =>
    cases a with
    | nil => exact .nil_left b
    | cons y a =>
      cases b with
      | nil => exact .nil_right _
      | cons z b =>
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp ha
        obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hb
        exact .diverge _ _ hne

theorem evs_of_prefix {a b : List L} (h : a <+: b) (c : List (RunObs E L)) :
    ObsCompat (RunObs.evs a) (RunObs.evs b ++ c) := by
  obtain ⟨t, rfl⟩ := h
  have := prefix_left (E := E) (RunObs.evs a) (RunObs.evs t ++ c)
  simpa only [RunObs.evs, List.map_append, List.append_assoc] using this

theorem of_evs_evs {a b : List L} (h : ObsCompat (E := E) (RunObs.evs a) (RunObs.evs b)) :
    a <+: b ∨ b <+: a := by
  induction a generalizing b with
  | nil => exact .inl List.nil_prefix
  | cons x a ih =>
    cases b with
    | nil => exact .inr List.nil_prefix
    | cons y b =>
      simp only [RunObs.evs, List.map_cons] at h
      cases h with
      | cons _ h' =>
        exact (ih h').imp (fun p => List.cons_prefix_cons.mpr ⟨rfl, p⟩)
          (fun p => List.cons_prefix_cons.mpr ⟨rfl, p⟩)

theorem of_evs_end {a b : List L} {x : RunObs E L} (hx : x.IsEnd)
    (h : ObsCompat (RunObs.evs a) (RunObs.evs b ++ [x])) : a <+: b := by
  induction a generalizing b with
  | nil => exact List.nil_prefix
  | cons y a ih =>
    cases b with
    | nil =>
      simp only [RunObs.evs, List.map_cons, List.map_nil, List.nil_append] at h
      cases h with
      | cons _ _ => exact hx.elim
    | cons z b =>
      simp only [RunObs.evs, List.map_cons, List.cons_append] at h
      cases h with
      | cons _ h' => exact List.cons_prefix_cons.mpr ⟨rfl, ih h'⟩

theorem of_end_end {a b : List L} {x y : RunObs E L} (hx : x.IsEnd) (hy : y.IsEnd)
    (h : ObsCompat (RunObs.evs a ++ [x]) (RunObs.evs b ++ [y])) : a = b ∧ x = y := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      simp only [RunObs.evs, List.map_nil, List.nil_append] at h
      cases h with
      | cons _ _ => exact ⟨rfl, rfl⟩
      | diverge _ _ _ => exact hx.elim
    | cons z b =>
      simp only [RunObs.evs, List.map_cons, List.map_nil, List.nil_append, List.cons_append] at h
      cases h with
      | cons _ _ => exact hx.elim
  | cons z a ih =>
    cases b with
    | nil =>
      simp only [RunObs.evs, List.map_cons, List.map_nil, List.nil_append, List.cons_append] at h
      cases h with
      | cons _ _ => exact hy.elim
    | cons w b =>
      simp only [RunObs.evs, List.map_cons, List.cons_append] at h
      cases h with
      | cons _ h' =>
        obtain ⟨h1, h2⟩ := ih h'
        exact ⟨by rw [h1], h2⟩

end ObsCompat

end View

section Leak

variable {E F : Iface} {Ev : Type}

structure NonInterferent {Pub L : Type} (S : Sem E F Ev) (disclosed : S.St → Pub)
    (leak : Ev → Option L) : Prop where
  runs : ∀ q1 q2 s1 s2 o1 o2,
    S.init q1 s1 → S.init q2 s2 → disclosed s1 = disclosed s2 →
    S.Run s1 o1 → S.Run s2 o2 → ObsCompat (leakView leak o1) (leakView leak o2)

namespace NonInterferent

variable {Pub L : Type} {S : Sem E F Ev} {d : S.St → Pub} {leak : Ev → Option L}

theorem ends (h : NonInterferent S d leak) {q1 q2 : F.Q} {s1 s2 s1' s2' : S.St}
    {es1 es2 : List Ev} {k1 k2 : End E F} (hi1 : S.init q1 s1) (hi2 : S.init q2 s2)
    (hd : d s1 = d s2) (he1 : S.EndsWith s1 es1 k1 s1') (he2 : S.EndsWith s2 es2 k2 s2') :
    leakTrace leak es1 = leakTrace leak es2 ∧ (k1.obs : RunObs E L) = k2.obs := by
  have := h.runs q1 q2 s1 s2 _ _ hi1 hi2 hd (.ends he1) (.ends he2)
  rw [leakView_append, leakView_append, leakView_evs, leakView_evs, leakView_end,
    leakView_end] at this
  exact ObsCompat.of_end_end k1.obs_isEnd k2.obs_isEnd this

theorem steps (h : NonInterferent S d leak) {q1 q2 : F.Q} {s1 s2 s1' s2' : S.St}
    {es1 es2 : List Ev} (hi1 : S.init q1 s1) (hi2 : S.init q2 s2)
    (hd : d s1 = d s2) (hs1 : S.Steps s1 es1 s1') (hs2 : S.Steps s2 es2 s2') :
    leakTrace leak es1 <+: leakTrace leak es2 ∨ leakTrace leak es2 <+: leakTrace leak es1 := by
  have := h.runs q1 q2 s1 s2 _ _ hi1 hi2 hd (.steps hs1) (.steps hs2)
  rw [leakView_evs, leakView_evs] at this
  exact ObsCompat.of_evs_evs this

theorem mixed (h : NonInterferent S d leak) {q1 q2 : F.Q} {s1 s2 s1' s2' : S.St}
    {es1 es2 : List Ev} {k2 : End E F} (hi1 : S.init q1 s1) (hi2 : S.init q2 s2)
    (hd : d s1 = d s2) (hs1 : S.Steps s1 es1 s1') (he2 : S.EndsWith s2 es2 k2 s2') :
    leakTrace leak es1 <+: leakTrace leak es2 := by
  have := h.runs q1 q2 s1 s2 _ _ hi1 hi2 hd (.steps hs1) (.ends he2)
  rw [leakView_append, leakView_evs, leakView_evs, leakView_end] at this
  exact ObsCompat.of_evs_end k2.obs_isEnd this

theorem ofClosed {F : Iface} {S : Sem Iface.empty F Ev} {d : S.St → Pub} {leak : Ev → Option L}
    (ends : ∀ q1 q2 s1 s2 es1 es2 k1 k2 s1' s2',
      S.init q1 s1 → S.init q2 s2 → d s1 = d s2 →
      S.EndsWith s1 es1 k1 s1' → S.EndsWith s2 es2 k2 s2' →
      leakTrace leak es1 = leakTrace leak es2 ∧ (k1.obs : RunObs Iface.empty L) = k2.obs)
    (steps : ∀ q1 q2 s1 s2 es1 es2 s1' s2',
      S.init q1 s1 → S.init q2 s2 → d s1 = d s2 →
      S.Steps s1 es1 s1' → S.Steps s2 es2 s2' →
      leakTrace leak es1 <+: leakTrace leak es2 ∨ leakTrace leak es2 <+: leakTrace leak es1)
    (mixed : ∀ q1 q2 s1 s2 es1 es2 k2 s1' s2',
      S.init q1 s1 → S.init q2 s2 → d s1 = d s2 →
      S.Steps s1 es1 s1' → S.EndsWith s2 es2 k2 s2' →
      leakTrace leak es1 <+: leakTrace leak es2) : NonInterferent S d leak where
  runs q1 q2 s1 s2 o1 o2 hi1 hi2 hd hr1 hr2 := by
    cases hr1 with
    | @resume _ _ _ _ q _ _ _ _ _ => exact q.elim
    | steps hs1 =>
      cases hr2 with
      | @resume _ _ _ _ q _ _ _ _ _ => exact q.elim
      | steps hs2 =>
        rw [leakView_evs, leakView_evs]
        rcases steps _ _ _ _ _ _ _ _ hi1 hi2 hd hs1 hs2 with hp | hp
        · have := ObsCompat.evs_of_prefix (E := Iface.empty) hp []
          rwa [List.append_nil] at this
        · have := ObsCompat.evs_of_prefix (E := Iface.empty) hp []
          rw [List.append_nil] at this
          exact this.symm
      | ends he2 =>
        rw [leakView_append, leakView_evs, leakView_evs, leakView_end]
        exact ObsCompat.evs_of_prefix (mixed _ _ _ _ _ _ _ _ _ hi1 hi2 hd hs1 he2) _
    | ends he1 =>
      cases hr2 with
      | @resume _ _ _ _ q _ _ _ _ _ => exact q.elim
      | steps hs2 =>
        rw [leakView_append, leakView_evs, leakView_evs, leakView_end]
        exact (ObsCompat.evs_of_prefix (mixed _ _ _ _ _ _ _ _ _ hi2 hi1 hd.symm hs2 he1) _).symm
      | ends he2 =>
        rw [leakView_append, leakView_append, leakView_evs, leakView_evs, leakView_end,
          leakView_end]
        obtain ⟨h1, h2⟩ := ends _ _ _ _ _ _ _ _ _ _ hi1 hi2 hd he1 he2
        rw [h1, h2]
        exact ObsCompat.refl _

theorem onDomain (h : NonInterferent S d leak) (D : F.Q → Prop) :
    NonInterferent (S.onDomain D) d leak where
  runs q1 q2 s1 s2 o1 o2 hi1 hi2 hd hr1 hr2 :=
    h.runs q1 q2 s1 s2 o1 o2 hi1.2 hi2.2 hd hr1.ofDomain hr2.ofDomain

theorem postLeak {L' : Type} (g : L → Option L') (h : NonInterferent S d leak) :
    NonInterferent S d (fun e => (leak e).bind g) where
  runs q1 q2 s1 s2 o1 o2 hi1 hi2 hd hr1 hr2 := by
    rw [leakView_bind, leakView_bind]
    exact (h.runs q1 q2 s1 s2 o1 o2 hi1 hi2 hd hr1 hr2).filterMap g

end NonInterferent

structure HEdge {PubI PubS : Type} (impl spec : Sem E F Ev)
    (dI : impl.St → PubI) (dS : spec.St → PubS) where
  sim : SimUp impl spec
  up : PubI → PubS
  init_disclosed : ∀ q s1, impl.init q s1 →
    ∃ i s2, spec.init q s2 ∧ sim.R i s1 s2 ∧ dS s2 = up (dI s1)

namespace HEdge

variable {P1 P2 P3 L : Type} {M1 M2 M3 : Sem E F Ev}
variable {d1 : M1.St → P1} {d2 : M2.St → P2} {d3 : M3.St → P3}

def refl (S : Sem E F Ev) {P : Type} (d : S.St → P) : HEdge S S d d where
  sim := SimUp.refl S
  up := id
  init_disclosed _ s1 hinit := ⟨(), s1, hinit, rfl, rfl⟩

def trans (e1 : HEdge M1 M2 d1 d2) (e2 : HEdge M2 M3 d2 d3) : HEdge M1 M3 d1 d3 where
  sim := e1.sim.trans e2.sim
  up p := e2.up (e1.up p)
  init_disclosed q s1 hinit := by
    obtain ⟨i, s2, hi2, hR, hd⟩ := e1.init_disclosed q s1 hinit
    obtain ⟨j, s3, hi3, hR', hd'⟩ := e2.init_disclosed q s2 hi2
    exact ⟨(j, i), s3, hi3, ⟨s2, hR, hR'⟩, hd'.trans (congrArg e2.up hd)⟩

def onDomain (e : HEdge M1 M2 d1 d2) (D : F.Q → Prop) :
    HEdge (M1.onDomain D) (M2.onDomain D) d1 d2 where
  sim := e.sim.onDomain D
  up := e.up
  init_disclosed q s1 h := by
    obtain ⟨i, s2, h2, hR, hd⟩ := e.init_disclosed q s1 h.2
    exact ⟨i, s2, ⟨h.1, h2⟩, hR, hd⟩

theorem transfer (e : HEdge M1 M2 d1 d2) {leak : Ev → Option L}
    (h : NonInterferent M2 d2 leak) : NonInterferent M1 d1 leak where
  runs q1 q2 s1 s2 o1 o2 hi1 hi2 hd hr1 hr2 := by
    obtain ⟨i1, t1, ht1, hR1, hd1⟩ := e.init_disclosed q1 s1 hi1
    obtain ⟨i2, t2, ht2, hR2, hd2⟩ := e.init_disclosed q2 s2 hi2
    exact h.runs q1 q2 t1 t2 o1 o2 ht1 ht2 (by rw [hd1, hd2, hd])
      (e.sim.run hR1 hr1) (e.sim.run hR2 hr2)

theorem transfer₂ (e1 : HEdge M1 M2 d1 d2) (e2 : HEdge M2 M3 d2 d3) {leak : Ev → Option L}
    (h : NonInterferent M3 d3 leak) : NonInterferent M1 d1 leak :=
  (e1.trans e2).transfer h

end HEdge

theorem NonInterferent.coarsen {Pub Pub' L : Type} {S : Sem E F Ev} {d : S.St → Pub}
    {d' : S.St → Pub'} {leak : Ev → Option L} (f : Pub' → Pub) (hf : ∀ s, d s = f (d' s))
    (h : NonInterferent S d leak) : NonInterferent S d' leak :=
  HEdge.transfer (d1 := d') (d2 := d)
    { sim := SimUp.refl S, up := f, init_disclosed := fun _ s1 hinit => ⟨(), s1, hinit, rfl, hf s1⟩ } h

structure UBFreeOn (D : F.Q → Prop) (P : UInt16 → Prop) (S : Sem E F Ev) where
  Inv : S.St → Prop
  init : ∀ q s, D q → S.init q s → Inv s
  step : ∀ s es s', Inv s → S.step s es s' → Inv s'
  call : ∀ s es q sc r s', Inv s → S.call s es q sc → S.afterCall q sc r s' → Inv s'
  noUB : ∀ q s es l, Inv s → P l → ¬ S.ret q s es (.undef l)

namespace UBFreeOn

variable {D : F.Q → Prop} {P : UInt16 → Prop} {S : Sem E F Ev}

theorem steps (u : UBFreeOn D P S) {x t : (S.absorbUB P).St} {es : List Ev}
    (h : (S.absorbUB P).Steps x es t) :
    ∀ s, x = some s → u.Inv s → ∃ s', t = some s' ∧ S.Steps s es s' ∧ u.Inv s' := by
  induction h with
  | refl x => exact fun s hx hI => ⟨s, hx, .refl s, hI⟩
  | @cons s1 s2 s3 es es1 es2 hs _ he ih =>
    intro s hx hI
    subst hx
    cases s2 with
    | none =>
      obtain ⟨q, l, hl, hret⟩ := hs
      exact (u.noUB q s _ l hI hl hret).elim
    | some b =>
      obtain ⟨s', ht, hst, hI'⟩ := ih b rfl (u.step _ _ _ hI hs)
      exact ⟨s', ht, .cons hs hst he, hI'⟩

theorem plus (u : UBFreeOn D P S) {x t : (S.absorbUB P).St} {es : List Ev}
    (h : (S.absorbUB P).Plus x es t) :
    ∀ s, x = some s → u.Inv s → ∃ s', t = some s' ∧ S.Plus s es s' ∧ u.Inv s' := by
  induction h with
  | @single s1 s2 es hs =>
    intro s hx hI
    subst hx
    cases s2 with
    | none =>
      obtain ⟨q, l, hl, hret⟩ := hs
      exact (u.noUB q s _ l hI hl hret).elim
    | some b => exact ⟨b, rfl, .single hs, u.step _ _ _ hI hs⟩
  | @cons s1 s2 s3 es es1 es2 hs _ he ih =>
    intro s hx hI
    subst hx
    cases s2 with
    | none =>
      obtain ⟨q, l, hl, hret⟩ := hs
      exact (u.noUB q s _ l hI hl hret).elim
    | some b =>
      obtain ⟨s', ht, hst, hI'⟩ := ih b rfl (u.step _ _ _ hI hs)
      exact ⟨s', ht, .cons hs hst he, hI'⟩

def Pending (u : UBFreeOn D P S) (q : E.Q) (sc : S.St) : Prop :=
  ∃ sm es, u.Inv sm ∧ S.call sm es q sc

theorem endsWith (u : UBFreeOn D P S) {s : S.St} {x t : (S.absorbUB P).St} {es : List Ev}
    {k : End E F} (hx : x = some s) (hI : u.Inv s)
    (h : (S.absorbUB P).EndsWith x es k t) :
    ∃ s', S.EndsWith s es k s' ∧ ∀ q, k = .call q → t = some s' ∧ u.Pending q s' := by
  cases h with
  | intro hst ht he =>
    obtain ⟨sm, hm, hst', hIm⟩ := u.steps hst s hx hI
    subst hm
    cases ht with
    | ret hr => exact ⟨sm, .intro hst' (.ret hr) he, fun _ hk => by cases hk⟩
    | abort ha => exact ⟨sm, .intro hst' (.abort ha) he, fun _ hk => by cases hk⟩
    | call hc =>
      cases t with
      | none => exact hc.elim
      | some b =>
        refine ⟨b, .intro hst' (.call hc) he, fun q' hk => ?_⟩
        cases hk
        exact ⟨rfl, sm, _, hIm, hc⟩

def strip (u : UBFreeOn D P S) {impl : Sem E F Ev} (sim : SimUp impl (S.absorbUB P)) :
    SimUp (impl.onDomain D) (S.onDomain D) where
  Idx := sim.Idx
  ord := sim.ord
  wf := sim.wf
  R i s1 s2 := u.Inv s2 ∧ sim.R i s1 (some s2)
  Rc q s1 s2 := u.Pending q s2 ∧ sim.Rc q s1 (some s2)
  init_sim q s1 h := by
    obtain ⟨i, t, ⟨s0, h0, rfl⟩, hR⟩ := sim.init_sim q s1 h.2
    exact ⟨i, s0, ⟨h.1, h0⟩, u.init q s0 h.1 h0, hR⟩
  step_sim i s1 es s1' s2 hR hs := by
    rcases sim.step_sim i s1 es s1' (some s2) hR.2 hs with ⟨i', t, hp, hR'⟩ | ⟨he, i', hlt, hR'⟩
    · obtain ⟨s2', rfl, hp', hI'⟩ := u.plus hp s2 rfl hR.1
      exact .inl ⟨i', s2', hp'.toDomain, hI', hR'⟩
    · exact .inr ⟨he, i', hlt, hR.1, hR'⟩
  ends_sim i s1 es k s1' s2 hR ht := by
    obtain ⟨t, he, hrc⟩ := sim.ends_sim i s1 es k s1' (some s2) hR.2 ht.ofDomain
    obtain ⟨s2', he', hcall⟩ := u.endsWith rfl hR.1 he
    refine ⟨s2', he'.toDomain, fun q hk => ?_⟩
    obtain ⟨rfl, hpend⟩ := hcall q hk
    exact ⟨hpend, hrc q hk⟩
  after_call_sim q s1 r s1' s2 hRc ha := by
    obtain ⟨⟨sm, es, hIm, hc⟩, hrc⟩ := hRc
    obtain ⟨i, t, ha2, hR⟩ := sim.after_call_sim q s1 r s1' (some s2) hrc ha
    cases t with
    | none => exact ha2.elim
    | some b => exact ⟨i, b, ha2, u.call _ _ _ _ _ _ hIm hc ha2, hR⟩

def hedge (u : UBFreeOn D P S) {impl : Sem E F Ev} {PubI PubS : Type}
    (sim : SimUp impl (S.absorbUB P)) (dI : impl.St → PubI) (dS : S.St → PubS)
    (up : PubI → PubS)
    (hinit : ∀ q s1, impl.init q s1 →
      ∃ i s2, S.init q s2 ∧ sim.R i s1 (some s2) ∧ dS s2 = up (dI s1)) :
    HEdge (impl.onDomain D) (S.onDomain D) dI dS where
  sim := u.strip sim
  up := up
  init_disclosed q s1 h := by
    obtain ⟨i, s2, h2, hR, hd⟩ := hinit q s1 h.2
    exact ⟨i, s2, ⟨h.1, h2⟩, ⟨u.init q s2 h.1 h2, hR⟩, hd⟩

theorem refines (u : UBFreeOn D P S) {impl : Sem E F Ev} (h : Refines impl (S.absorbUB P)) :
    Refines (impl.onDomain D) (S.onDomain D) :=
  ⟨h.total.onDomain D, fun q ha => ⟨h.accepts_mono q ha.1, ha.2⟩,
    h.sim.elim fun sim => ⟨u.strip sim⟩⟩

end UBFreeOn

end Leak

end KayoPrelude
