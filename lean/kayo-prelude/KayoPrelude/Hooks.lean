module

public import KayoPrelude.Refine
public import KayoPrelude.RefineLayer

@[expose] public section
namespace KayoPrelude

structure Oracle (E : Iface) where
  eval : (q : E.Q) → Out (E.R q) → Prop
  functional : ∀ q r1 r2, eval q r1 → eval q r2 → r1 = r2

structure HookEntry (E : Iface) where
  q : E.Q
  r : Out (E.R q)

abbrev HookTape (E : Iface) : Type := List (HookEntry E)

namespace HookTape

variable {E : Iface}

def Consistent (O : Oracle E) (t : HookTape E) : Prop := ∀ e, e ∈ t → O.eval e.q e.r

def Functional (t : HookTape E) : Prop := ∀ e1 e2, e1 ∈ t → e2 ∈ t → e1.q = e2.q → e1 = e2

theorem Consistent.nil (O : Oracle E) : Consistent O [] := fun _ h => nomatch h

theorem Consistent.cons {O : Oracle E} {t : HookTape E} {q : E.Q} {r : Out (E.R q)}
    (hr : O.eval q r) (ht : Consistent O t) : Consistent O (⟨q, r⟩ :: t) := by
  intro e he
  cases he with
  | head => exact hr
  | tail _ h => exact ht e h

theorem Consistent.functional {O : Oracle E} {t : HookTape E} (h : Consistent O t) :
    Functional t := by
  intro e1 e2 h1 h2 hq
  have he1 := h e1 h1
  have he2 := h e2 h2
  cases e1 with
  | mk q1 r1 =>
    cases e2 with
    | mk q2 r2 =>
      obtain rfl : q1 = q2 := hq
      rw [O.functional q1 r1 r2 he1 he2]

end HookTape

def Oracle.ofTape {E : Iface} (t : HookTape E) (h : HookTape.Functional t) : Oracle E where
  eval q r := ⟨q, r⟩ ∈ t
  functional q r1 r2 h1 h2 := by
    have heq := h _ _ h1 h2 rfl
    cases heq
    rfl

theorem Oracle.ofTape_consistent {E : Iface} (t : HookTape E) (h : HookTape.Functional t) :
    HookTape.Consistent (Oracle.ofTape t h) t := fun _ he => he

theorem Oracle.congr {E : Iface} (O : Oracle E) {t : HookTape E} (h : HookTape.Consistent O t)
    {q : E.Q} {r1 r2 : Out (E.R q)} (h1 : ⟨q, r1⟩ ∈ t) (h2 : ⟨q, r2⟩ ∈ t) : r1 = r2 :=
  O.functional q r1 r2 (h _ h1) (h _ h2)

namespace Hook

variable {E F : Iface} {Ev : Type} (S : Sem E F Ev) (O : Oracle E)

inductive Step : S.St × HookTape E → List Ev → S.St × HookTape E → Prop where
  | run {s s' : S.St} {es : List Ev} {t : HookTape E} : S.step s es s' → Step (s, t) es (s', t)
  | hook {s sc s' : S.St} {es : List Ev} {q : E.Q} {r : Out (E.R q)} {t : HookTape E} :
      S.call s es q sc → O.eval q r → S.afterCall q sc r s' → Step (s, t) es (s', ⟨q, r⟩ :: t)

end Hook

def Sem.withOracle {E F : Iface} {Ev : Type} (S : Sem E F Ev) (O : Oracle E) :
    Sem Iface.empty F Ev where
  St := S.St × HookTape E
  accepts := S.accepts
  init q st := ∃ s, S.init q s ∧ st = (s, [])
  step := Hook.Step S O
  ret q st es o := S.ret q st.1 es o
  abort st es c := S.abort st.1 es c
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

namespace Hook

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {O : Oracle E}

theorem step_consistent {st st' : S.St × HookTape E} {es : List Ev} (h : Step S O st es st')
    (hc : HookTape.Consistent O st.2) : HookTape.Consistent O st'.2 := by
  cases h with
  | run _ => exact hc
  | hook _ heval _ => exact HookTape.Consistent.cons heval hc

theorem steps_consistent {st st' : (S.withOracle O).St} {es : List Ev}
    (h : (S.withOracle O).Steps st es st') (hc : HookTape.Consistent O st.2) :
    HookTape.Consistent O st'.2 := by
  induction h with
  | refl s => exact hc
  | cons hstep _ _ ih => exact ih (step_consistent hstep hc)

theorem reach_consistent {st : (S.withOracle O).St} (h : (S.withOracle O).Reach st) :
    HookTape.Consistent O st.2 := by
  induction h with
  | init _ hinit =>
    obtain ⟨s, _, rfl⟩ := hinit
    exact HookTape.Consistent.nil O
  | step _ hstep ih => exact step_consistent hstep ih
  | afterCall _ hcall _ _ => exact hcall.elim

theorem reach_functional {st : (S.withOracle O).St} (h : (S.withOracle O).Reach st) :
    HookTape.Functional st.2 :=
  (reach_consistent h).functional

theorem reach_congr {st : (S.withOracle O).St} (h : (S.withOracle O).Reach st)
    {q : E.Q} {r1 r2 : Out (E.R q)} (h1 : ⟨q, r1⟩ ∈ st.2) (h2 : ⟨q, r2⟩ ∈ st.2) : r1 = r2 :=
  O.congr (reach_consistent h) h1 h2

theorem steps_run {s s' : S.St} {es : List Ev} {t : HookTape E} (hs : S.Steps s es s') :
    (S.withOracle O).Steps (s, t) es (s', t) := by
  induction hs with
  | refl s => exact .refl _
  | cons h1 _ he ih => exact .cons (S := S.withOracle O) (Step.run h1) ih he

theorem plus_run {s s' : S.St} {es : List Ev} {t : HookTape E} (hs : S.Plus s es s') :
    (S.withOracle O).Plus (s, t) es (s', t) := by
  induction hs with
  | single h1 => exact .single (S := S.withOracle O) (Step.run h1)
  | cons h1 _ he ih => exact .cons (S := S.withOracle O) (Step.run h1) ih he

end Hook

def Oracle.Total {E : Iface} (O : Oracle E) : Prop := ∀ q, ∃ r, O.eval q r

namespace Hook

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {O : Oracle E}

theorem reach_base {st : (S.withOracle O).St} (h : (S.withOracle O).Reach st) : S.Reach st.1 := by
  induction h with
  | init hacc hinit =>
    obtain ⟨s, hs, rfl⟩ := hinit
    exact .init hacc hs
  | step _ hstep ih =>
    cases hstep with
    | run h => exact .step ih h
    | hook hcall _ hafter => exact .afterCall ih hcall hafter
  | afterCall _ hcall _ _ => exact hcall.elim

end Hook

theorem Sem.withOracle_total {E F : Iface} {Ev : Type} {S : Sem E F Ev} {O : Oracle E}
    (hS : S.Total) (hO : O.Total) : (S.withOracle O).Total where
  init_total q hacc := by
    obtain ⟨s, hs⟩ := hS.init_total q hacc
    exact ⟨(s, []), s, hs, rfl⟩
  progress st hreach := by
    obtain ⟨s, t⟩ := st
    have hr : S.Reach s := Hook.reach_base hreach
    rcases hS.progress s hr with ⟨es, s', hstep⟩ | ⟨es, k, s', hterm⟩
    · exact .inl ⟨es, (s', t), Hook.Step.run hstep⟩
    · cases hterm with
      | ret hret => exact .inr ⟨es, .ret _ _, (s, t), .ret (S := S.withOracle O) hret⟩
      | abort hab => exact .inr ⟨es, .abort _, (s, t), .abort (S := S.withOracle O) hab⟩
      | call hcall =>
        have key : ∀ (q : E.Q) (sc : S.St), S.call s es q sc →
            (S.withOracle O).Enabled (s, t) := by
          intro q sc hc
          obtain ⟨r, hr'⟩ := hO q
          obtain ⟨s'', hafter⟩ := hS.receptive s es q sc hr hc r
          exact .inl ⟨es, (s'', ⟨q, r⟩ :: t), Hook.Step.hook hc hr' hafter⟩
        exact key _ _ hcall
  receptive _ _ q := q.elim

def SimUp.withOracle {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (sim : SimUp impl spec) (O : Oracle E) : SimUp (impl.withOracle O) (spec.withOracle O) where
  Idx := sim.Idx
  ord := sim.ord
  wf := sim.wf
  R i a b := sim.R i a.1 b.1 ∧ a.2 = b.2
  Rc q _ _ := q.elim
  init_sim q s1 hinit := by
    obtain ⟨a, hinit1, rfl⟩ := hinit
    obtain ⟨i, b, hinit2, hR⟩ := sim.init_sim q a hinit1
    exact ⟨i, (b, []), ⟨b, hinit2, rfl⟩, hR, rfl⟩
  step_sim i s1 es s1' s2 hR hs := by
    obtain ⟨b, t2⟩ := s2
    obtain ⟨hR, ht⟩ := hR
    cases hs with
    | run hstep =>
      obtain rfl : _ = t2 := ht
      rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨i', b', hp, hR'⟩ | ⟨he, i', hlt, hR'⟩
      · exact .inl ⟨i', (b', _), Hook.plus_run hp, hR', rfl⟩
      · exact .inr ⟨he, i', hlt, hR', rfl⟩
    | hook hcall heval hafter =>
      obtain rfl : _ = t2 := ht
      obtain ⟨bc, hends, hrc⟩ := sim.ends_sim _ _ _ _ _ _ hR (.call hcall)
      cases hends with
      | intro hs2 ht2 he2 =>
        cases ht2 with
        | call hcall2 =>
          subst he2
          obtain ⟨i', b', hafter2, hR'⟩ := sim.after_call_sim _ _ _ _ _ (hrc _ rfl) hafter
          exact .inl ⟨i', (b', _),
            Sem.Steps.snoc (Hook.steps_run hs2) (Hook.Step.hook hcall2 heval hafter2), hR', rfl⟩
  ends_sim i s1 es k s1' s2 hR ht := by
    obtain ⟨b, t2⟩ := s2
    obtain ⟨hR, htape⟩ := hR
    cases ht with
    | ret hret =>
      obtain ⟨b', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.ret hret)
      cases hends with
      | intro hs2 ht2 he2 =>
        cases ht2 with
        | ret hret2 =>
          exact ⟨(_, t2), .intro (Hook.steps_run hs2) (.ret (S := spec.withOracle O) hret2) he2,
            fun q _ => q.elim⟩
    | abort hab =>
      obtain ⟨b', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.abort hab)
      cases hends with
      | intro hs2 ht2 he2 =>
        cases ht2 with
        | abort hab2 =>
          exact ⟨(_, t2), .intro (Hook.steps_run hs2) (.abort (S := spec.withOracle O) hab2) he2,
            fun q _ => q.elim⟩
    | call hcall => exact hcall.elim
  after_call_sim q := q.elim

theorem Refines.withOracle {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (h : Refines impl spec) (O : Oracle E) (hO : O.Total) :
    Refines (impl.withOracle O) (spec.withOracle O) :=
  ⟨Sem.withOracle_total h.total hO, h.accepts_mono, h.sim.elim fun a => ⟨a.withOracle O⟩⟩

end KayoPrelude
