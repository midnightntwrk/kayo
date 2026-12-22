module

public import KayoPrelude.V2

@[expose] public section
namespace KayoPrelude

variable {E F : Iface} {Ev : Type}

def Sem.onDomain (D : F.Q → Prop) (S : Sem E F Ev) : Sem E F Ev where
  St := S.St
  accepts q := S.accepts q ∧ D q
  init q s := D q ∧ S.init q s
  step := S.step
  ret := S.ret
  abort := S.abort
  call := S.call
  afterCall := S.afterCall
  fair := S.fair

section Convert

variable {S : Sem E F Ev} {D : F.Q → Prop}

theorem Sem.Steps.toDomain {s s' : S.St} {es : List Ev} (h : S.Steps s es s') :
    (S.onDomain D).Steps s es s' := by
  induction h with
  | refl s => exact .refl (S := S.onDomain D) s
  | cons hs _ he ih => exact .cons (S := S.onDomain D) hs ih he

theorem Sem.Steps.ofDomain {s s' : (S.onDomain D).St} {es : List Ev} (h : (S.onDomain D).Steps s es s') :
    S.Steps s es s' := by
  induction h with
  | refl s => exact .refl (S := S) s
  | cons hs _ he ih => exact .cons (S := S) hs ih he

theorem Sem.Plus.toDomain {s s' : S.St} {es : List Ev} (h : S.Plus s es s') :
    (S.onDomain D).Plus s es s' := by
  induction h with
  | single hs => exact .single (S := S.onDomain D) hs
  | cons hs _ he ih => exact .cons (S := S.onDomain D) hs ih he

theorem Sem.Term.toDomain {s s' : S.St} {es : List Ev} {k : End E F} (h : S.Term s es k s') :
    (S.onDomain D).Term s es k s' := by
  cases h with
  | ret h => exact .ret (S := S.onDomain D) h
  | abort h => exact .abort (S := S.onDomain D) h
  | call h => exact .call (S := S.onDomain D) h

theorem Sem.Term.ofDomain {s s' : (S.onDomain D).St} {es : List Ev} {k : End E F}
    (h : (S.onDomain D).Term s es k s') : S.Term s es k s' := by
  cases h with
  | ret h => exact .ret (S := S) h
  | abort h => exact .abort (S := S) h
  | call h => exact .call (S := S) h

theorem Sem.EndsWith.toDomain {s s' : S.St} {es : List Ev} {k : End E F}
    (h : S.EndsWith s es k s') : (S.onDomain D).EndsWith s es k s' := by
  cases h with
  | intro hs ht he => exact .intro (S := S.onDomain D) hs.toDomain ht.toDomain he

theorem Sem.EndsWith.ofDomain {s s' : (S.onDomain D).St} {es : List Ev} {k : End E F}
    (h : (S.onDomain D).EndsWith s es k s') : S.EndsWith s es k s' := by
  cases h with
  | intro hs ht he => exact .intro (S := S) hs.ofDomain ht.ofDomain he

end Convert

def SimUp.onDomain {impl spec : Sem E F Ev} (sim : SimUp impl spec) (D : F.Q → Prop) :
    SimUp (impl.onDomain D) (spec.onDomain D) where
  Idx := sim.Idx
  ord := sim.ord
  wf := sim.wf
  R := sim.R
  Rc := sim.Rc
  init_sim q s1 h := by
    obtain ⟨i, s2, h2, hR⟩ := sim.init_sim q s1 h.2
    exact ⟨i, s2, ⟨h.1, h2⟩, hR⟩
  step_sim i s1 es s1' s2 hR hs := by
    rcases sim.step_sim i s1 es s1' s2 hR hs with ⟨i', s2', hp, hR'⟩ | h
    · exact .inl ⟨i', s2', hp.toDomain, hR'⟩
    · exact .inr h
  ends_sim i s1 es k s1' s2 hR ht := by
    obtain ⟨s2', he, hrc⟩ := sim.ends_sim i s1 es k s1' s2 hR ht.ofDomain
    exact ⟨s2', he.toDomain, hrc⟩
  after_call_sim := sim.after_call_sim

def HEdge.onDomain {PubI PubS : Type} {impl spec : Sem E F Ev} {dI : impl.St → PubI}
    {dS : spec.St → PubS} (e : HEdge impl spec dI dS) (D : F.Q → Prop) :
    HEdge (impl.onDomain D) (spec.onDomain D) dI dS where
  sim := e.sim.onDomain D
  up := e.up
  init_disclosed q s1 h := by
    obtain ⟨i, s2, h2, hR, hd⟩ := e.init_disclosed q s1 h.2
    exact ⟨i, s2, ⟨h.1, h2⟩, hR, hd⟩

theorem NonInterferent.onDomain {Pub L : Type} {S : Sem E F Ev} {d : S.St → Pub}
    {leak : Ev → Option L} (h : NonInterferent S d leak) (D : F.Q → Prop) :
    NonInterferent (S.onDomain D) d leak where
  ends q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1 hi2 hd he1 he2 :=
    h.ends q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1.2 hi2.2 hd he1.ofDomain he2.ofDomain
  steps q1 q2 s1 s2 es1 es2 s1' s2' hi1 hi2 hd hs1 hs2 :=
    h.steps q1 q2 s1 s2 es1 es2 s1' s2' hi1.2 hi2.2 hd hs1.ofDomain hs2.ofDomain

theorem NonInterferent.postLeak {Pub L L' : Type} {S : Sem E F Ev} {d : S.St → Pub}
    {leak : Ev → Option L} (g : L → Option L') (h : NonInterferent S d leak) :
    NonInterferent S d (fun e => (leak e).bind g) where
  ends q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1 hi2 hd he1 he2 := by
    have := h.ends q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1 hi2 hd he1 he2
    simp only [leakTrace] at this ⊢
    rw [← List.filterMap_filterMap, ← List.filterMap_filterMap, this]
  steps q1 q2 s1 s2 es1 es2 s1' s2' hi1 hi2 hd hs1 hs2 := by
    have := h.steps q1 q2 s1 s2 es1 es2 s1' s2' hi1 hi2 hd hs1 hs2
    simp only [leakTrace] at this ⊢
    rw [← List.filterMap_filterMap, ← List.filterMap_filterMap]
    exact this.imp (List.IsPrefix.filterMap g ·) (List.IsPrefix.filterMap g ·)

structure UBFreeOn {F : Iface} (D : F.Q → Prop) (P : UInt16 → Prop)
    (S : Sem Iface.empty F Ev) where
  Inv : S.St → Prop
  init : ∀ q s, D q → S.init q s → Inv s
  step : ∀ s es s', Inv s → S.step s es s' → Inv s'
  noUB : ∀ q s es l, Inv s → P l → ¬ S.ret q s es (.undef l)

namespace UBFreeOn

variable {F : Iface} {D : F.Q → Prop} {P : UInt16 → Prop} {S : Sem Iface.empty F Ev}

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

theorem endsWith (u : UBFreeOn D P S) {s : S.St} {x t : (S.absorbUB P).St} {es : List Ev}
    {k : End Iface.empty F} (hx : x = some s) (hI : u.Inv s)
    (h : (S.absorbUB P).EndsWith x es k t) : ∃ s', S.EndsWith s es k s' := by
  cases h with
  | intro hst ht he =>
    obtain ⟨sm, hm, hst', _⟩ := u.steps hst s hx hI
    subst hm
    cases ht with
    | ret hr => exact ⟨sm, .intro hst' (.ret hr) he⟩
    | abort ha => exact ⟨sm, .intro hst' (.abort ha) he⟩
    | call hc =>
      rename_i q
      exact q.elim

def strip (u : UBFreeOn D P S) {impl : Sem Iface.empty F Ev} (sim : SimUp impl (S.absorbUB P)) :
    SimUp (impl.onDomain D) (S.onDomain D) where
  Idx := sim.Idx
  ord := sim.ord
  wf := sim.wf
  R i s1 s2 := u.Inv s2 ∧ sim.R i s1 (some s2)
  Rc q _ _ := q.elim
  init_sim q s1 h := by
    obtain ⟨i, t, ⟨s0, h0, rfl⟩, hR⟩ := sim.init_sim q s1 h.2
    exact ⟨i, s0, ⟨h.1, h0⟩, u.init q s0 h.1 h0, hR⟩
  step_sim i s1 es s1' s2 hR hs := by
    rcases sim.step_sim i s1 es s1' (some s2) hR.2 hs with ⟨i', t, hp, hR'⟩ | ⟨he, i', hlt, hR'⟩
    · obtain ⟨s2', rfl, hp', hI'⟩ := u.plus hp s2 rfl hR.1
      exact .inl ⟨i', s2', hp'.toDomain, hI', hR'⟩
    · exact .inr ⟨he, i', hlt, hR.1, hR'⟩
  ends_sim i s1 es k s1' s2 hR ht := by
    obtain ⟨t, he, _⟩ := sim.ends_sim i s1 es k s1' (some s2) hR.2 ht.ofDomain
    obtain ⟨s2', he'⟩ := u.endsWith rfl hR.1 he
    exact ⟨s2', he'.toDomain, fun q => q.elim⟩
  after_call_sim q := q.elim

def hedge (u : UBFreeOn D P S) {impl : Sem Iface.empty F Ev} {PubI PubS : Type}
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

end UBFreeOn

end KayoPrelude
