module

public import KayoPrelude.Refine

@[expose] public section
namespace KayoPrelude

def leakTrace {Ev L : Type} (leak : Ev → Option L) (es : List Ev) : List L := es.filterMap leak

theorem leakTrace_append {Ev L : Type} (leak : Ev → Option L) (es1 es2 : List Ev) :
    leakTrace leak (es1 ++ es2) = leakTrace leak es1 ++ leakTrace leak es2 :=
  List.filterMap_append

section Leak

variable {E F : Iface} {Ev : Type}

structure NonInterferent {Pub L : Type} (S : Sem E F Ev) (disclosed : S.St → Pub)
    (leak : Ev → Option L) : Prop where
  ends : ∀ q1 q2 s1 s2 es1 es2 k1 k2 s1' s2',
    S.init q1 s1 → S.init q2 s2 → disclosed s1 = disclosed s2 →
    S.EndsWith s1 es1 k1 s1' → S.EndsWith s2 es2 k2 s2' →
    leakTrace leak es1 = leakTrace leak es2
  steps : ∀ q1 q2 s1 s2 es1 es2 s1' s2',
    S.init q1 s1 → S.init q2 s2 → disclosed s1 = disclosed s2 →
    S.Steps s1 es1 s1' → S.Steps s2 es2 s2' →
    leakTrace leak es1 <+: leakTrace leak es2 ∨ leakTrace leak es2 <+: leakTrace leak es1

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

theorem transfer (e : HEdge M1 M2 d1 d2) {leak : Ev → Option L}
    (h : NonInterferent M2 d2 leak) : NonInterferent M1 d1 leak where
  ends q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1 hi2 hd he1 he2 := by
    obtain ⟨i1, t1, ht1, hR1, hd1⟩ := e.init_disclosed q1 s1 hi1
    obtain ⟨i2, t2, ht2, hR2, hd2⟩ := e.init_disclosed q2 s2 hi2
    obtain ⟨t1', he1', _⟩ := e.sim.endsWith hR1 he1
    obtain ⟨t2', he2', _⟩ := e.sim.endsWith hR2 he2
    exact h.ends q1 q2 t1 t2 es1 es2 k1 k2 t1' t2' ht1 ht2 (by rw [hd1, hd2, hd]) he1' he2'
  steps q1 q2 s1 s2 es1 es2 s1' s2' hi1 hi2 hd hs1 hs2 := by
    obtain ⟨i1, t1, ht1, hR1, hd1⟩ := e.init_disclosed q1 s1 hi1
    obtain ⟨i2, t2, ht2, hR2, hd2⟩ := e.init_disclosed q2 s2 hi2
    obtain ⟨_, t1', hs1', _⟩ := e.sim.steps hR1 hs1
    obtain ⟨_, t2', hs2', _⟩ := e.sim.steps hR2 hs2
    exact h.steps q1 q2 t1 t2 es1 es2 t1' t2' ht1 ht2 (by rw [hd1, hd2, hd]) hs1' hs2'

theorem transfer₂ (e1 : HEdge M1 M2 d1 d2) (e2 : HEdge M2 M3 d2 d3) {leak : Ev → Option L}
    (h : NonInterferent M3 d3 leak) : NonInterferent M1 d1 leak :=
  (e1.trans e2).transfer h

end HEdge

theorem NonInterferent.coarsen {Pub Pub' L : Type} {S : Sem E F Ev} {d : S.St → Pub}
    {d' : S.St → Pub'} {leak : Ev → Option L} (f : Pub' → Pub) (hf : ∀ s, d s = f (d' s))
    (h : NonInterferent S d leak) : NonInterferent S d' leak :=
  HEdge.transfer (d1 := d') (d2 := d)
    { sim := SimUp.refl S, up := f, init_disclosed := fun _ s1 hinit => ⟨(), s1, hinit, rfl, hf s1⟩ } h

end Leak

end KayoPrelude
