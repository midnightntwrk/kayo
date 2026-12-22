module

public import KayoPrelude.Refine

@[expose] public section
namespace KayoPrelude

inductive SumOrd {α β : Type} (r : α → α → Prop) (s : β → β → Prop) : α ⊕ β → α ⊕ β → Prop where
  | inl {a a' : α} : r a a' → SumOrd r s (.inl a) (.inl a')
  | inr {b b' : β} : s b b' → SumOrd r s (.inr b) (.inr b')

theorem SumOrd.wf {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellFounded r) (hs : WellFounded s) : WellFounded (SumOrd r s) := by
  have hl : ∀ a, Acc (SumOrd r s) (.inl a) := by
    intro a
    induction hr.apply a with
    | intro a _ ih => exact ⟨_, fun y hy => by cases hy with | inl h => exact ih _ h⟩
  have hrr : ∀ b, Acc (SumOrd r s) (.inr b) := by
    intro b
    induction hs.apply b with
    | intro b _ ih => exact ⟨_, fun y hy => by cases hy with | inr h => exact ih _ h⟩
  exact ⟨fun x => match x with | .inl a => hl a | .inr b => hrr b⟩

def noOrd : Unit → Unit → Prop := fun _ _ => False

theorem noOrd.wf : WellFounded noOrd := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩

namespace Sem

variable {E F : Iface} {Ev : Type}

theorem Steps.snoc {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Steps s1 es1 s2) (h2 : S.step s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h1 with
  | refl s => exact .single h2
  | cons hs _ he ih =>
    subst he
    exact .cons hs (ih h2) (List.append_assoc _ _ _)

theorem Plus.uncons {S : Sem E F Ev} {s s' : S.St} {es : List Ev} (h : S.Plus s es s') :
    ∃ e1 s1 es', S.step s e1 s1 ∧ S.Steps s1 es' s' ∧ es = e1 ++ es' := by
  cases h with
  | single hs => exact ⟨_, _, [], hs, .refl _, (List.append_nil _).symm⟩
  | cons hs hp he => exact ⟨_, _, _, hs, hp.toSteps, he⟩

theorem Reach.steps {S : Sem E F Ev} {s s' : S.St} {es : List Ev}
    (hr : S.Reach s) (hs : S.Steps s es s') : S.Reach s' := by
  induction hs with
  | refl s => exact hr
  | cons h _ _ ih => exact ih (.step hr h)

inductive ReachFrom (S : Sem E F Ev) (q : F.Q) : S.St → Prop where
  | init {s : S.St} : S.accepts q → S.init q s → ReachFrom S q s
  | step {s s' : S.St} {es : List Ev} : ReachFrom S q s → S.step s es s' → ReachFrom S q s'
  | afterCall {s sc s' : S.St} {es : List Ev} {e : E.Q} {r : Out (E.R e)} :
      ReachFrom S q s → S.call s es e sc → S.afterCall e sc r s' → ReachFrom S q s'

theorem ReachFrom.reach {S : Sem E F Ev} {q : F.Q} {s : S.St} (h : S.ReachFrom q s) :
    S.Reach s := by
  induction h with
  | init ha hi => exact .init ha hi
  | step _ hs ih => exact .step ih hs
  | afterCall _ hc ha ih => exact .afterCall ih hc ha

structure Det (S : Sem E F Ev) : Prop where
  init_det : ∀ q s1 s2, S.init q s1 → S.init q s2 → s1 = s2
  step_det : ∀ s es1 s1 es2 s2, S.step s es1 s1 → S.step s es2 s2 → es1 = es2 ∧ s1 = s2
  term_det : ∀ s es1 k1 s1 es2 k2 s2, S.Term s es1 k1 s1 → S.Term s es2 k2 s2 →
    es1 = es2 ∧ k1 = k2 ∧ s1 = s2
  step_term : ∀ s es s' et k s'', S.step s es s' → S.Term s et k s'' → False
  after_det : ∀ q s r s1 s2, S.afterCall q s r s1 → S.afterCall q s r s2 → s1 = s2

theorem Det.steps_term_unique {S : Sem E F Ev} (hd : S.Det)
    {s sm s' : S.St} {es0 es1 : List Ev} {k : End E F}
    (hs : S.Steps s es0 sm) (ht : S.Term sm es1 k s') :
    ∀ {tm t' : S.St} {fs0 fs1 : List Ev} {k' : End E F},
      S.Steps s fs0 tm → S.Term tm fs1 k' t' →
      es0 = fs0 ∧ sm = tm ∧ es1 = fs1 ∧ k = k' ∧ s' = t' := by
  induction hs with
  | refl s =>
    intro tm t' fs0 fs1 k' hs2 ht2
    cases hs2 with
    | refl =>
      obtain ⟨h1, h2, h3⟩ := hd.term_det _ _ _ _ _ _ _ ht ht2
      exact ⟨rfl, rfl, h1, h2, h3⟩
    | cons hstep _ _ => exact (hd.step_term _ _ _ _ _ _ hstep ht).elim
  | cons hstep _ he ih =>
    intro tm t' fs0 fs1 k' hs2 ht2
    subst he
    cases hs2 with
    | refl => exact (hd.step_term _ _ _ _ _ _ hstep ht2).elim
    | cons hstep2 hrest2 he2 =>
      subst he2
      obtain ⟨h1, h2⟩ := hd.step_det _ _ _ _ _ hstep hstep2
      subst h1 h2
      obtain ⟨a, b, c, d, e⟩ := ih ht hrest2 ht2
      exact ⟨by rw [a], b, c, d, e⟩

theorem Det.endsWith_unique {S : Sem E F Ev} (hd : S.Det)
    {s s1 s2 : S.St} {es1 es2 : List Ev} {k1 k2 : End E F}
    (h1 : S.EndsWith s es1 k1 s1) (h2 : S.EndsWith s es2 k2 s2) :
    es1 = es2 ∧ k1 = k2 ∧ s1 = s2 := by
  cases h1 with
  | intro hs1 ht1 he1 =>
    cases h2 with
    | intro hs2 ht2 he2 =>
      obtain ⟨a, _, c, d, e⟩ := hd.steps_term_unique hs1 ht1 hs2 ht2
      exact ⟨by rw [he1, he2, a, c], d, e⟩

end Sem

structure SimDown {E F : Iface} {Ev : Type} (impl spec : Sem E F Ev) where
  R : spec.St → impl.St → Prop
  Rc : E.Q → spec.St → impl.St → Prop
  init_sim : ∀ q s2, impl.accepts q → spec.init q s2 → ∃ s1, impl.init q s1 ∧ R s2 s1
  ends_sim : ∀ s2 es k s2' s1, R s2 s1 → spec.EndsWith s2 es k s2' →
    ∃ s1', impl.EndsWith s1 es k s1' ∧ (∀ q, k = .call q → Rc q s2' s1')
  after_call_sim : ∀ q s2 r s2' s1, Rc q s2 s1 → spec.afterCall q s2 r s2' →
    ∃ s1', impl.afterCall q s1 r s1' ∧ R s2' s1'

namespace SimDown

variable {E F : Iface} {Ev : Type}

theorem behav {impl spec : Sem E F Ev} (sim : SimDown impl spec)
    {q : F.Q} {s2 s2' : spec.St} {es : List Ev} {k : End E F}
    (ha : impl.accepts q) (hi : spec.init q s2) (he : spec.EndsWith s2 es k s2') :
    ∃ s1 s1', impl.init q s1 ∧ impl.EndsWith s1 es k s1' := by
  obtain ⟨s1, hi1, hR⟩ := sim.init_sim q s2 ha hi
  obtain ⟨s1', hends, _⟩ := sim.ends_sim s2 es k s2' s1 hR he
  exact ⟨s1, s1', hi1, hends⟩

def refl (S : Sem E F Ev) : SimDown S S where
  R a b := b = a
  Rc _ a b := b = a
  init_sim q s2 _ h := ⟨s2, h, rfl⟩
  ends_sim s2 es k s2' s1 hR he := by
    subst hR
    exact ⟨s2', he, fun _ _ => rfl⟩
  after_call_sim q s2 r s2' s1 hRc ha := by
    subst hRc
    exact ⟨s2', ha, rfl⟩

def trans {M1 M2 M3 : Sem E F Ev} (h12 : SimDown M1 M2) (h23 : SimDown M2 M3)
    (hacc : ∀ q, M1.accepts q → M2.accepts q) : SimDown M1 M3 where
  R s3 s1 := ∃ s2, h23.R s3 s2 ∧ h12.R s2 s1
  Rc q s3 s1 := ∃ s2, h23.Rc q s3 s2 ∧ h12.Rc q s2 s1
  init_sim q s3 ha hi := by
    obtain ⟨s2, hi2, hR23⟩ := h23.init_sim q s3 (hacc q ha) hi
    obtain ⟨s1, hi1, hR12⟩ := h12.init_sim q s2 ha hi2
    exact ⟨s1, hi1, s2, hR23, hR12⟩
  ends_sim s3 es k s3' s1 hR he := by
    obtain ⟨s2, hR23, hR12⟩ := hR
    obtain ⟨s2', he2, hrc23⟩ := h23.ends_sim s3 es k s3' s2 hR23 he
    obtain ⟨s1', he1, hrc12⟩ := h12.ends_sim s2 es k s2' s1 hR12 he2
    exact ⟨s1', he1, fun q hk => ⟨s2', hrc23 q hk, hrc12 q hk⟩⟩
  after_call_sim q s3 r s3' s1 hRc ha := by
    obtain ⟨s2, hRc23, hRc12⟩ := hRc
    obtain ⟨s2', ha2, hR23⟩ := h23.after_call_sim q s3 r s3' s2 hRc23 ha
    obtain ⟨s1', ha1, hR12⟩ := h12.after_call_sim q s2 r s2' s1 hRc12 ha2
    exact ⟨s1', ha1, s2', hR23, hR12⟩

end SimDown

namespace SimUp

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}

def FlipGoal (sim : SimUp impl spec) (et : List Ev) (k : End E F) (b' : spec.St)
    (b : spec.St) (es : List Ev) : Prop :=
  ∀ i a, impl.Reach a → sim.R i a b →
    ∃ a', impl.EndsWith a (es ++ et) k a' ∧
      ∀ q, k = .call q → sim.Rc q a' b' ∧ ∃ s es', impl.Reach s ∧ impl.call s es' q a'

theorem flipGoal_of_succ (sim : SimUp impl spec) (hd : spec.Det) (ht : impl.Total)
    {b bm b' : spec.St} {es et : List Ev} {k : End E F}
    (hpath : spec.Steps b es bm) (hterm : spec.Term bm et k b')
    (hsucc : ∀ b3 ea, spec.Plus b ea b3 →
      ∃ es3, es = ea ++ es3 ∧ sim.FlipGoal et k b' b3 es3) :
    sim.FlipGoal et k b' b es := by
  intro i
  induction sim.wf.apply i with
  | intro i _ ih =>
  intro a hreach hR
  rcases ht.progress a hreach with ⟨ea, a1, hstep⟩ | ⟨ea, k', a1, hterm'⟩
  · rcases sim.step_sim i a ea a1 b hR hstep with ⟨i', b3, hplus, hR'⟩ | ⟨he, i', hlt, hR'⟩
    · obtain ⟨es3, hes, hgood⟩ := hsucc b3 ea hplus
      obtain ⟨a', hends, hcall⟩ := hgood i' a1 (.step hreach hstep) hR'
      refine ⟨a', ?_, hcall⟩
      have hpre := Sem.EndsWith.prepend (Sem.Steps.single hstep) hends
      rw [hes, List.append_assoc]
      exact hpre
    · subst he
      obtain ⟨a', hends, hcall⟩ := ih i' hlt a1 (.step hreach hstep) hR'
      have hpre := Sem.EndsWith.prepend (Sem.Steps.single hstep) hends
      exact ⟨a', hpre, hcall⟩
  · obtain ⟨b2, hends2, hrc⟩ := sim.ends_sim i a ea k' a1 b hR hterm'
    obtain ⟨h1, h2, h3⟩ := hd.endsWith_unique hends2 (.intro hpath hterm rfl)
    subst h1 h2 h3
    refine ⟨a1, .ofTerm hterm', ?_⟩
    intro q hk
    subst hk
    refine ⟨hrc q rfl, ?_⟩
    cases hterm' with
    | call hc => exact ⟨a, _, hreach, hc⟩

theorem flipGoal_all (sim : SimUp impl spec) (hd : spec.Det) (ht : impl.Total)
    {b bm b' : spec.St} {es et : List Ev} {k : End E F}
    (hpath : spec.Steps b es bm) (hterm : spec.Term bm et k b') :
    ∀ b3 es1, spec.Steps b es1 b3 → ∃ es3, es = es1 ++ es3 ∧ sim.FlipGoal et k b' b3 es3 := by
  induction hpath with
  | refl s =>
    intro b3 es1 hs
    cases hs with
    | cons hstep _ _ => exact (hd.step_term _ _ _ _ _ _ hstep hterm).elim
    | refl =>
      refine ⟨[], rfl, ?_⟩
      refine flipGoal_of_succ sim hd ht (.refl _) hterm ?_
      intro b3 ea hplus
      obtain ⟨e1, s1, es', hstep, _, _⟩ := hplus.uncons
      exact (hd.step_term _ _ _ _ _ _ hstep hterm).elim
  | @cons c1 c2 c3 fs fs1 fs2 hstep hrest he ih =>
    intro b3 es1 hs
    subst he
    have hself : sim.FlipGoal et k b' c1 (fs1 ++ fs2) := by
      refine flipGoal_of_succ sim hd ht (.cons hstep hrest rfl) hterm ?_
      intro b4 ea hplus
      obtain ⟨e1, s1, es', hstep', hsteps', hea⟩ := hplus.uncons
      obtain ⟨h1, h2⟩ := hd.step_det _ _ _ _ _ hstep hstep'
      subst h1 h2 hea
      obtain ⟨es3, hes3, hg⟩ := ih hterm b4 es' hsteps'
      exact ⟨es3, by rw [hes3, List.append_assoc], hg⟩
    cases hs with
    | refl => exact ⟨_, rfl, hself⟩
    | cons hstep' hsteps' he' =>
      subst he'
      obtain ⟨h1, h2⟩ := hd.step_det _ _ _ _ _ hstep hstep'
      subst h1 h2
      obtain ⟨es3, hes3, hg⟩ := ih hterm b3 _ hsteps'
      exact ⟨es3, by rw [hes3, List.append_assoc], hg⟩

def toSimDown (sim : SimUp impl spec) (hd : spec.Det) (ht : impl.Total) :
    SimDown impl spec where
  R b a := impl.Reach a ∧ ∃ i, sim.R i a b
  Rc q b a := sim.Rc q a b ∧ ∃ s es, impl.Reach s ∧ impl.call s es q a
  init_sim q b hacc hinit := by
    obtain ⟨a, ha⟩ := ht.init_total q hacc
    obtain ⟨i, b2, hi2, hR⟩ := sim.init_sim q a ha
    cases hd.init_det q _ _ hinit hi2
    exact ⟨a, ha, .init hacc ha, i, hR⟩
  ends_sim b es k b' a hR he := by
    obtain ⟨hreach, i, hR⟩ := hR
    cases he with
    | intro hs htm heq =>
      subst heq
      obtain ⟨es3, hes, hg⟩ := sim.flipGoal_all hd ht hs htm _ [] (.refl _)
      subst hes
      exact hg i a hreach hR
  after_call_sim q b r b' a hRc ha := by
    obtain ⟨hrc, s, es, hreach, hcall⟩ := hRc
    obtain ⟨a', ha'⟩ := ht.receptive s es q a hreach hcall r
    obtain ⟨i, b2, ha2, hR⟩ := sim.after_call_sim q a r a' b hrc ha'
    cases hd.after_det q _ _ _ _ ha ha2
    exact ⟨a', ha', .afterCall hreach hcall ha', i, hR⟩

end SimUp

theorem Refines.toSimDown {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (h : Refines impl spec) (hd : spec.Det) : Nonempty (SimDown impl spec) :=
  h.sim.elim fun sim => ⟨sim.toSimDown hd h.total⟩

inductive LayerSt (H L Q : Type) where
  | top : H → LayerSt H L Q
  | run : Q → H → L → LayerSt H L Q

namespace Layer

variable {E M F : Iface} {Ev : Type} (hi : Sem M F Ev) (lo : Sem E M Ev)

abbrev St : Type := LayerSt hi.St lo.St M.Q

inductive Step : St hi lo → List Ev → St hi lo → Prop where
  | up {h h' : hi.St} {es : List Ev} : hi.step h es h' → Step (.top h) es (.top h')
  | enter {h hc : hi.St} {l : lo.St} {es : List Ev} {q : M.Q} :
      hi.call h es q hc → lo.init q l → Step (.top h) es (.run q hc l)
  | down {q : M.Q} {hc : hi.St} {l l' : lo.St} {es : List Ev} :
      lo.step l es l' → Step (.run q hc l) es (.run q hc l')
  | leave {q : M.Q} {hc h' : hi.St} {l : lo.St} {es : List Ev} {o : Out (M.R q)} :
      lo.ret q l es o → hi.afterCall q hc o h' → Step (.run q hc l) es (.top h')

inductive Ret (q : F.Q) : St hi lo → List Ev → Out (F.R q) → Prop where
  | mk {h : hi.St} {es : List Ev} {o : Out (F.R q)} : hi.ret q h es o → Ret q (.top h) es o

inductive Abort : St hi lo → List Ev → UInt16 → Prop where
  | up {h : hi.St} {es : List Ev} {c : UInt16} : hi.abort h es c → Abort (.top h) es c
  | down {q : M.Q} {hc : hi.St} {l : lo.St} {es : List Ev} {c : UInt16} :
      lo.abort l es c → Abort (.run q hc l) es c

inductive Call : St hi lo → List Ev → E.Q → St hi lo → Prop where
  | mk {q : M.Q} {hc : hi.St} {l lc : lo.St} {es : List Ev} {e : E.Q} :
      lo.call l es e lc → Call (.run q hc l) es e (.run q hc lc)

inductive AfterCall (e : E.Q) : St hi lo → Out (E.R e) → St hi lo → Prop where
  | mk {q : M.Q} {hc : hi.St} {lc l' : lo.St} {r : Out (E.R e)} :
      lo.afterCall e lc r l' → AfterCall e (.run q hc lc) r (.run q hc l')

end Layer

def Sem.layer {E M F : Iface} {Ev : Type} (hi : Sem M F Ev) (lo : Sem E M Ev) : Sem E F Ev where
  St := Layer.St hi lo
  accepts := hi.accepts
  init q s := ∃ h, hi.init q h ∧ s = .top h
  step := Layer.Step hi lo
  ret := Layer.Ret hi lo
  abort := Layer.Abort hi lo
  call := Layer.Call hi lo
  afterCall := Layer.AfterCall hi lo

namespace Layer

variable {E M F : Iface} {Ev : Type} {hi : Sem M F Ev} {lo : Sem E M Ev}

theorem steps_top {h h' : hi.St} {es : List Ev} (hs : hi.Steps h es h') :
    (hi.layer lo).Steps (.top h) es (.top h') := by
  induction hs with
  | refl s => exact .refl _
  | cons h1 _ he ih => exact .cons (S := hi.layer lo) (Step.up h1) ih he

theorem plus_top {h h' : hi.St} {es : List Ev} (hs : hi.Plus h es h') :
    (hi.layer lo).Plus (.top h) es (.top h') := by
  induction hs with
  | single h1 => exact .single (S := hi.layer lo) (Step.up h1)
  | cons h1 _ he ih => exact .cons (S := hi.layer lo) (Step.up h1) ih he

theorem steps_run {q : M.Q} {hc : hi.St} {l l' : lo.St} {es : List Ev} (hs : lo.Steps l es l') :
    (hi.layer lo).Steps (.run q hc l) es (.run q hc l') := by
  induction hs with
  | refl s => exact .refl _
  | cons h1 _ he ih => exact .cons (S := hi.layer lo) (Step.down h1) ih he

theorem plus_run {q : M.Q} {hc : hi.St} {l l' : lo.St} {es : List Ev} (hs : lo.Plus l es l') :
    (hi.layer lo).Plus (.run q hc l) es (.run q hc l') := by
  induction hs with
  | single h1 => exact .single (S := hi.layer lo) (Step.down h1)
  | cons h1 _ he ih => exact .cons (S := hi.layer lo) (Step.down h1) ih he

inductive Inv (hi : Sem M F Ev) (lo : Sem E M Ev) : St hi lo → Prop where
  | top {h : hi.St} : hi.Reach h → Inv hi lo (.top h)
  | run {h hc : hi.St} {es : List Ev} {q : M.Q} {l : lo.St} :
      hi.Reach h → hi.call h es q hc → lo.ReachFrom q l → Inv hi lo (.run q hc l)

end Layer

structure Sem.LayerCompat {E M F : Iface} {Ev : Type} (hi : Sem M F Ev) (lo : Sem E M Ev) :
    Prop where
  accepts : ∀ h es q hc, hi.Reach h → hi.call h es q hc → lo.accepts q
  answers : ∀ q l q' es (o : Out (M.R q')), lo.ReachFrom q l → lo.ret q' l es o → q' = q

section LayerSim

variable {E M F : Iface} {Ev : Type}
variable {hi1 hi2 : Sem M F Ev} {lo1 lo2 : Sem E M Ev}

inductive LayerR (simH : SimUp hi1 hi2) (simL : SimUp lo1 lo2) :
    simH.Idx ⊕ simL.Idx → Layer.St hi1 lo1 → Layer.St hi2 lo2 → Prop where
  | top {i : simH.Idx} {h1 : hi1.St} {h2 : hi2.St} :
      simH.R i h1 h2 → LayerR simH simL (.inl i) (.top h1) (.top h2)
  | run {j : simL.Idx} {q : M.Q} {hc1 : hi1.St} {hc2 : hi2.St} {l1 : lo1.St} {l2 : lo2.St} :
      simH.Rc q hc1 hc2 → simL.R j l1 l2 →
      LayerR simH simL (.inr j) (.run q hc1 l1) (.run q hc2 l2)

inductive LayerRc (simH : SimUp hi1 hi2) (simL : SimUp lo1 lo2) :
    E.Q → Layer.St hi1 lo1 → Layer.St hi2 lo2 → Prop where
  | run {e : E.Q} {q : M.Q} {hc1 : hi1.St} {hc2 : hi2.St} {lc1 : lo1.St} {lc2 : lo2.St} :
      simH.Rc q hc1 hc2 → simL.Rc e lc1 lc2 →
      LayerRc simH simL e (.run q hc1 lc1) (.run q hc2 lc2)

def SimUp.layer (simH : SimUp hi1 hi2) (simL : SimUp lo1 lo2) :
    SimUp (hi1.layer lo1) (hi2.layer lo2) where
  Idx := simH.Idx ⊕ simL.Idx
  ord := SumOrd simH.ord simL.ord
  wf := SumOrd.wf simH.wf simL.wf
  R := LayerR simH simL
  Rc := LayerRc simH simL
  init_sim q s1 hinit := by
    obtain ⟨h1, hinit1, rfl⟩ := hinit
    obtain ⟨i, h2, hinit2, hR⟩ := simH.init_sim q h1 hinit1
    exact ⟨.inl i, .top h2, ⟨h2, hinit2, rfl⟩, .top hR⟩
  step_sim idx s1 es s1' s2 hR hs := by
    cases hs with
    | up hstep =>
      cases hR with
      | top hR =>
        rcases simH.step_sim _ _ _ _ _ hR hstep with ⟨i', h2', hp, hR'⟩ | ⟨he, i', hlt, hR'⟩
        · exact .inl ⟨.inl i', .top h2', Layer.plus_top hp, .top hR'⟩
        · exact .inr ⟨he, .inl i', .inl hlt, .top hR'⟩
    | enter hcall hinit =>
      cases hR with
      | top hR =>
        obtain ⟨hc2, hends, hrc⟩ := simH.ends_sim _ _ _ _ _ _ hR (.call hcall)
        obtain ⟨j, l2, hinit2, hRl⟩ := simL.init_sim _ _ hinit
        cases hends with
        | intro hs2 ht2 he2 =>
          cases ht2 with
          | call hcall2 =>
            subst he2
            exact .inl ⟨.inr j, .run _ hc2 l2,
              Sem.Steps.snoc (Layer.steps_top hs2) (Layer.Step.enter hcall2 hinit2),
              .run (hrc _ rfl) hRl⟩
    | down hstep =>
      cases hR with
      | run hRc hRl =>
        rcases simL.step_sim _ _ _ _ _ hRl hstep with ⟨j', l2', hp, hR'⟩ | ⟨he, j', hlt, hR'⟩
        · exact .inl ⟨.inr j', .run _ _ l2', Layer.plus_run hp, .run hRc hR'⟩
        · exact .inr ⟨he, .inr j', .inr hlt, .run hRc hR'⟩
    | leave hret hafter =>
      cases hR with
      | run hRc hRl =>
        obtain ⟨l2', hends, _⟩ := simL.ends_sim _ _ _ _ _ _ hRl (.ret hret)
        cases hends with
        | intro hs2 ht2 he2 =>
          cases ht2 with
          | ret hret2 =>
            subst he2
            obtain ⟨i, h2', hafter2, hR'⟩ := simH.after_call_sim _ _ _ _ _ hRc hafter
            exact .inl ⟨.inl i, .top h2',
              Sem.Steps.snoc (Layer.steps_run hs2) (Layer.Step.leave hret2 hafter2), .top hR'⟩
  ends_sim idx s1 es k s1' s2 hR ht := by
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret =>
        cases hR with
        | top hR =>
          obtain ⟨h2', hends, _⟩ := simH.ends_sim _ _ _ _ _ _ hR (.ret hret)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | ret hret2 =>
              exact ⟨.top _, .intro (Layer.steps_top hs2) (.ret (Layer.Ret.mk hret2)) he2,
                fun _ hk => by cases hk⟩
    | abort habort =>
      cases habort with
      | up hab =>
        cases hR with
        | top hR =>
          obtain ⟨h2', hends, _⟩ := simH.ends_sim _ _ _ _ _ _ hR (.abort hab)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | abort hab2 =>
              exact ⟨.top _, .intro (Layer.steps_top hs2) (.abort (Layer.Abort.up hab2)) he2,
                fun _ hk => by cases hk⟩
      | down hab =>
        cases hR with
        | run hRc hRl =>
          obtain ⟨l2', hends, _⟩ := simL.ends_sim _ _ _ _ _ _ hRl (.abort hab)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | abort hab2 =>
              exact ⟨.run _ _ _,
                .intro (Layer.steps_run hs2) (.abort (Layer.Abort.down hab2)) he2,
                fun _ hk => by cases hk⟩
    | call hcall =>
      cases hcall with
      | mk hc =>
        cases hR with
        | run hRc hRl =>
          obtain ⟨lc2, hends, hrc⟩ := simL.ends_sim _ _ _ _ _ _ hRl (.call hc)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | call hc2 =>
              exact ⟨.run _ _ lc2,
                .intro (Layer.steps_run hs2) (.call (Layer.Call.mk hc2)) he2,
                fun e hk => by cases hk; exact .run hRc (hrc _ rfl)⟩
  after_call_sim e s1 r s1' s2 hRc ha := by
    cases ha with
    | mk h =>
      cases hRc with
      | run hRcH hRcL =>
        obtain ⟨j, l2', h2, hRl⟩ := simL.after_call_sim _ _ _ _ _ hRcL h
        exact ⟨.inr j, .run _ _ l2', .mk h2, .run hRcH hRl⟩

end LayerSim

namespace Sem

variable {E M F : Iface} {Ev : Type} {hi : Sem M F Ev} {lo : Sem E M Ev}

theorem layer_inv (hc : LayerCompat hi lo) {s : (hi.layer lo).St}
    (h : (hi.layer lo).Reach s) : Layer.Inv hi lo s := by
  induction h with
  | init hacc hinit =>
    obtain ⟨h, hinit', rfl⟩ := hinit
    exact .top (.init hacc hinit')
  | step _ hstep ih =>
    cases hstep with
    | up h => cases ih with | top hr => exact .top (.step hr h)
    | enter hcall hinit =>
      cases ih with
      | top hr => exact .run hr hcall (.init (hc.accepts _ _ _ _ hr hcall) hinit)
    | down h => cases ih with | run hr hcall hl => exact .run hr hcall (.step hl h)
    | leave hret hafter =>
      cases ih with | run hr hcall hl => exact .top (.afterCall hr hcall hafter)
  | afterCall _ hcall hafter ih =>
    cases hcall with
    | mk h1 =>
      cases hafter with
      | mk h2 => cases ih with | run hr hcall hl => exact .run hr hcall (.afterCall hl h1 h2)

theorem layer_total (hH : hi.Total) (hL : lo.Total) (hc : LayerCompat hi lo) :
    (hi.layer lo).Total where
  init_total q hacc := by
    obtain ⟨h, hinit⟩ := hH.init_total q hacc
    exact ⟨.top h, h, hinit, rfl⟩
  progress s hreach := by
    cases layer_inv hc hreach with
    | top hr =>
      rcases hH.progress _ hr with ⟨es, h', hstep⟩ | ⟨es, k, h', hterm⟩
      · exact .inl ⟨es, .top h', Layer.Step.up hstep⟩
      · cases hterm with
        | ret hret => exact .inr ⟨es, .ret _ _, _, .ret (Layer.Ret.mk hret)⟩
        | abort hab => exact .inr ⟨es, .abort _, _, .abort (Layer.Abort.up hab)⟩
        | call hcall =>
          obtain ⟨l, hinit⟩ := hL.init_total _ (hc.accepts _ _ _ _ hr hcall)
          exact .inl ⟨es, .run _ _ l, Layer.Step.enter hcall hinit⟩
    | run hr hcall hl =>
      rcases hL.progress _ hl.reach with ⟨es, l', hstep⟩ | ⟨es, k, l', hterm⟩
      · exact .inl ⟨es, .run _ _ l', Layer.Step.down hstep⟩
      · cases hterm with
        | ret hret =>
          cases hc.answers _ _ _ _ _ hl hret
          obtain ⟨h', hafter⟩ := hH.receptive _ _ _ _ hr hcall _
          exact .inl ⟨es, .top h', Layer.Step.leave hret hafter⟩
        | abort hab => exact .inr ⟨es, .abort _, _, .abort (Layer.Abort.down hab)⟩
        | call hcall' => exact .inr ⟨es, .call _, _, .call (Layer.Call.mk hcall')⟩
  receptive s es e sc hreach hcall r := by
    cases hcall with
    | mk h =>
      cases layer_inv hc hreach with
      | run hr hcall hl =>
        obtain ⟨l', h'⟩ := hL.receptive _ _ _ _ hl.reach h r
        exact ⟨.run _ _ l', .mk h'⟩

end Sem

theorem Refines.layer {E M F : Iface} {Ev : Type} {hi1 hi2 : Sem M F Ev} {lo1 lo2 : Sem E M Ev}
    (hH : Refines hi1 hi2) (hL : Refines lo1 lo2) (hc : Sem.LayerCompat hi1 lo1) :
    Refines (hi1.layer lo1) (hi2.layer lo2) :=
  ⟨Sem.layer_total hH.total hL.total hc,
    hH.sim.elim fun a => hL.sim.elim fun b => ⟨a.layer b⟩⟩

structure CrashModel (St Ev : Type) where
  Disk : Type
  crash : St → Disk → Prop
  recover : Disk → List Ev → St → Prop

inductive CrashSt (St Disk : Type) where
  | up : St → CrashSt St Disk
  | down : Disk → CrashSt St Disk

namespace Crash

variable {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev)

abbrev St : Type := CrashSt S.St C.Disk

inductive Step : St S C → List Ev → St S C → Prop where
  | run {s s' : S.St} {es : List Ev} : S.step s es s' → Step (.up s) es (.up s')
  | crash {s : S.St} {d : C.Disk} : C.crash s d → Step (.up s) [] (.down d)
  | recover {d : C.Disk} {es : List Ev} {s : S.St} : C.recover d es s → Step (.down d) es (.up s)

inductive Ret (q : F.Q) : St S C → List Ev → Out (F.R q) → Prop where
  | mk {s : S.St} {es : List Ev} {o : Out (F.R q)} : S.ret q s es o → Ret q (.up s) es o

inductive Abort : St S C → List Ev → UInt16 → Prop where
  | mk {s : S.St} {es : List Ev} {c : UInt16} : S.abort s es c → Abort (.up s) es c

inductive Call : St S C → List Ev → E.Q → St S C → Prop where
  | mk {s sc : S.St} {es : List Ev} {e : E.Q} : S.call s es e sc → Call (.up s) es e (.up sc)

inductive AfterCall (e : E.Q) : St S C → Out (E.R e) → St S C → Prop where
  | mk {sc s' : S.St} {r : Out (E.R e)} :
      S.afterCall e sc r s' → AfterCall e (.up sc) r (.up s')

end Crash

def Sem.withCrash {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev) :
    Sem E F Ev where
  St := Crash.St S C
  accepts := S.accepts
  init q s := ∃ s0, S.init q s0 ∧ s = .up s0
  step := Crash.Step S C
  ret := Crash.Ret S C
  abort := Crash.Abort S C
  call := Crash.Call S C
  afterCall := Crash.AfterCall S C

namespace Crash

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem steps_up {s s' : S.St} {es : List Ev} (hs : S.Steps s es s') :
    (S.withCrash C).Steps (.up s) es (.up s') := by
  induction hs with
  | refl s => exact .refl _
  | cons h1 _ he ih => exact .cons (S := S.withCrash C) (Step.run h1) ih he

theorem plus_up {s s' : S.St} {es : List Ev} (hs : S.Plus s es s') :
    (S.withCrash C).Plus (.up s) es (.up s') := by
  induction hs with
  | single h1 => exact .single (S := S.withCrash C) (Step.run h1)
  | cons h1 _ he ih => exact .cons (S := S.withCrash C) (Step.run h1) ih he

inductive Inv (S : Sem E F Ev) (C : CrashModel S.St Ev) : St S C → Prop where
  | up {s : S.St} : S.Reach s → Inv S C (.up s)
  | down (d : C.Disk) : Inv S C (.down d)

end Crash

structure CrashSim {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    (Ci : CrashModel impl.St Ev) (Cs : CrashModel spec.St Ev) where
  D : Ci.Disk → Cs.Disk → Prop
  crash_sim : ∀ i s1 s2 d1, sim.R i s1 s2 → Ci.crash s1 d1 → ∃ d2, Cs.crash s2 d2 ∧ D d1 d2
  recover_sim : ∀ d1 d2 es s1, D d1 d2 → Ci.recover d1 es s1 →
    ∃ i s2, Cs.recover d2 es s2 ∧ sim.R i s1 s2

section CrashSimulation

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}

inductive CrashR (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    sim.Idx ⊕ Unit → Crash.St impl Ci → Crash.St spec Cs → Prop where
  | up {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} :
      sim.R i s1 s2 → CrashR sim cs (.inl i) (.up s1) (.up s2)
  | down {d1 : Ci.Disk} {d2 : Cs.Disk} :
      cs.D d1 d2 → CrashR sim cs (.inr ()) (.down d1) (.down d2)

inductive CrashRc (sim : SimUp impl spec) (Ci : CrashModel impl.St Ev)
    (Cs : CrashModel spec.St Ev) : E.Q → Crash.St impl Ci → Crash.St spec Cs → Prop where
  | up {e : E.Q} {s1 : impl.St} {s2 : spec.St} :
      sim.Rc e s1 s2 → CrashRc sim Ci Cs e (.up s1) (.up s2)

def SimUp.withCrash (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    SimUp (impl.withCrash Ci) (spec.withCrash Cs) where
  Idx := sim.Idx ⊕ Unit
  ord := SumOrd sim.ord noOrd
  wf := SumOrd.wf sim.wf noOrd.wf
  R := CrashR sim cs
  Rc := CrashRc sim Ci Cs
  init_sim q s1 hinit := by
    obtain ⟨a, hinit1, rfl⟩ := hinit
    obtain ⟨i, b, hinit2, hR⟩ := sim.init_sim q a hinit1
    exact ⟨.inl i, .up b, ⟨b, hinit2, rfl⟩, .up hR⟩
  step_sim idx s1 es s1' s2 hR hs := by
    cases hs with
    | run hstep =>
      cases hR with
      | up hR =>
        rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨i', b', hp, hR'⟩ | ⟨he, i', hlt, hR'⟩
        · exact .inl ⟨.inl i', .up b', Crash.plus_up hp, .up hR'⟩
        · exact .inr ⟨he, .inl i', .inl hlt, .up hR'⟩
    | crash hcr =>
      cases hR with
      | up hR =>
        obtain ⟨d2, hcr2, hD⟩ := cs.crash_sim _ _ _ _ hR hcr
        exact .inl ⟨.inr (), .down d2,
          .single (S := spec.withCrash Cs) (Crash.Step.crash hcr2), .down hD⟩
    | recover hrec =>
      cases hR with
      | down hD =>
        obtain ⟨i, b, hrec2, hR'⟩ := cs.recover_sim _ _ _ _ hD hrec
        exact .inl ⟨.inl i, .up b,
          .single (S := spec.withCrash Cs) (Crash.Step.recover hrec2), .up hR'⟩
  ends_sim idx s1 es k s1' s2 hR ht := by
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret =>
        cases hR with
        | up hR =>
          obtain ⟨b', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.ret hret)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | ret hret2 =>
              exact ⟨.up _, .intro (Crash.steps_up hs2) (.ret (Crash.Ret.mk hret2)) he2,
                fun _ hk => by cases hk⟩
    | abort habort =>
      cases habort with
      | mk hab =>
        cases hR with
        | up hR =>
          obtain ⟨b', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.abort hab)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | abort hab2 =>
              exact ⟨.up _, .intro (Crash.steps_up hs2) (.abort (Crash.Abort.mk hab2)) he2,
                fun _ hk => by cases hk⟩
    | call hcall =>
      cases hcall with
      | mk hc =>
        cases hR with
        | up hR =>
          obtain ⟨bc, hends, hrc⟩ := sim.ends_sim _ _ _ _ _ _ hR (.call hc)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | call hc2 =>
              exact ⟨.up bc, .intro (Crash.steps_up hs2) (.call (Crash.Call.mk hc2)) he2,
                fun e hk => by cases hk; exact .up (hrc _ rfl)⟩
  after_call_sim e s1 r s1' s2 hRc ha := by
    cases ha with
    | mk h =>
      cases hRc with
      | up hRc =>
        obtain ⟨i, b', h2, hR⟩ := sim.after_call_sim _ _ _ _ _ hRc h
        exact ⟨.inl i, .up b', .mk h2, .up hR⟩

end CrashSimulation

namespace Sem

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem withCrash_inv (hrec : ∀ d es s, C.recover d es s → S.Reach s)
    {s : (S.withCrash C).St} (h : (S.withCrash C).Reach s) : Crash.Inv S C s := by
  induction h with
  | init hacc hinit =>
    obtain ⟨s0, hinit', rfl⟩ := hinit
    exact .up (.init hacc hinit')
  | step _ hstep ih =>
    cases hstep with
    | run h => cases ih with | up hr => exact .up (.step hr h)
    | crash _ => exact .down _
    | recover h => exact .up (hrec _ _ _ h)
  | afterCall _ hcall hafter ih =>
    cases hcall with
    | mk h1 =>
      cases hafter with
      | mk h2 => cases ih with | up hr => exact .up (.afterCall hr h1 h2)

theorem withCrash_total (hS : S.Total) (hcrash : ∀ s, ∃ d, C.crash s d)
    (hlive : ∀ d, ∃ es s, C.recover d es s) (hrec : ∀ d es s, C.recover d es s → S.Reach s) :
    (S.withCrash C).Total where
  init_total q hacc := by
    obtain ⟨s, hinit⟩ := hS.init_total q hacc
    exact ⟨.up s, s, hinit, rfl⟩
  progress s _ := by
    cases s with
    | up s =>
      obtain ⟨d, hd⟩ := hcrash s
      exact .inl ⟨[], .down d, Crash.Step.crash hd⟩
    | down d =>
      obtain ⟨es, s, hr⟩ := hlive d
      exact .inl ⟨es, .up s, Crash.Step.recover hr⟩
  receptive s es e sc hreach hcall r := by
    cases hcall with
    | mk h =>
      cases withCrash_inv hrec hreach with
      | up hr =>
        obtain ⟨s', h'⟩ := hS.receptive _ _ _ _ hr h r
        exact ⟨.up s', .mk h'⟩

end Sem

theorem Refines.withCrash {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (ht : (impl.withCrash Ci).Total) (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    Refines (impl.withCrash Ci) (spec.withCrash Cs) :=
  ⟨ht, ⟨sim.withCrash cs⟩⟩

namespace Ref

theorem layer {E M F : Iface} {Ev : Type} {hi1 hi2 : Sem M F Ev} {lo1 lo2 : Sem E M Ev}
    (hH : Refines hi1 hi2) (hL : Refines lo1 lo2) (hc : Sem.LayerCompat hi1 lo1) :
    Refines (hi1.layer lo1) (hi2.layer lo2) :=
  Refines.layer hH hL hc

theorem withCrash {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (ht : (impl.withCrash Ci).Total) (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    Refines (impl.withCrash Ci) (spec.withCrash Cs) :=
  Refines.withCrash ht sim cs

end Ref

def Conv.stack {A A' : Iface} (c : Conv A A') : Conv A A' where
  W := c.W × List c.W
  acc w w' := c.acc w.1 w'.1 ∧ w.2 = w'.2
  q w := c.q w.1
  r w := c.r w.1

def Conv.push {A A' : Iface} (c : Conv A A') (w : c.stack.W) (w0 : c.W) : c.stack.W :=
  (w0, w.1 :: w.2)

def Conv.pop {A A' : Iface} (c : Conv A A') (w : c.stack.W) : Option c.stack.W :=
  match w.2 with
  | [] => none
  | w1 :: ws => some (w1, ws)

namespace Link

variable {A : Iface} {Ev : Type} (L : Bool → Sem A A Ev)

structure Frame where
  who : Bool
  q : A.Q
  st : (L who).St

def Accepts (q : A.Q) : Prop := ∃ i, (L i).accepts q

inductive Step : List (Frame L) → List Ev → List (Frame L) → Prop where
  | inner {i : Bool} {q : A.Q} {s s' : (L i).St} {es : List Ev} {rest : List (Frame L)} :
      (L i).step s es s' → Step (⟨i, q, s⟩ :: rest) es (⟨i, q, s'⟩ :: rest)
  | push {i j : Bool} {q q' : A.Q} {s sc : (L i).St} {s0 : (L j).St} {es : List Ev}
      {rest : List (Frame L)} :
      (L i).call s es q' sc → (L j).accepts q' → (L j).init q' s0 →
      Step (⟨i, q, s⟩ :: rest) es (⟨j, q', s0⟩ :: ⟨i, q, sc⟩ :: rest)
  | pop {i j : Bool} {q q' : A.Q} {s : (L j).St} {sc s' : (L i).St} {es : List Ev}
      {o : Out (A.R q')} {rest : List (Frame L)} :
      (L j).ret q' s es o → (L i).afterCall q' sc o s' →
      Step (⟨j, q', s⟩ :: ⟨i, q, sc⟩ :: rest) es (⟨i, q, s'⟩ :: rest)

inductive Ret (q : A.Q) : List (Frame L) → List Ev → Out (A.R q) → Prop where
  | mk {i : Bool} {s : (L i).St} {es : List Ev} {o : Out (A.R q)} :
      (L i).ret q s es o → Ret q [⟨i, q, s⟩] es o

inductive Abort : List (Frame L) → List Ev → UInt16 → Prop where
  | mk {i : Bool} {q : A.Q} {s : (L i).St} {es : List Ev} {c : UInt16} {rest : List (Frame L)} :
      (L i).abort s es c → Abort (⟨i, q, s⟩ :: rest) es c

inductive Call : List (Frame L) → List Ev → A.Q → List (Frame L) → Prop where
  | mk {i : Bool} {q q' : A.Q} {s sc : (L i).St} {es : List Ev} {rest : List (Frame L)} :
      (L i).call s es q' sc → ¬ Accepts L q' →
      Call (⟨i, q, s⟩ :: rest) es q' (⟨i, q, sc⟩ :: rest)

inductive AfterCall (q' : A.Q) : List (Frame L) → Out (A.R q') → List (Frame L) → Prop where
  | mk {i : Bool} {q : A.Q} {sc s' : (L i).St} {r : Out (A.R q')} {rest : List (Frame L)} :
      (L i).afterCall q' sc r s' → AfterCall q' (⟨i, q, sc⟩ :: rest) r (⟨i, q, s'⟩ :: rest)

end Link

def Sem.link {A : Iface} {Ev : Type} (L : Bool → Sem A A Ev) : Sem A A Ev where
  St := List (Link.Frame L)
  accepts := Link.Accepts L
  init q st := ∃ i s, (L i).accepts q ∧ (L i).init q s ∧ st = [⟨i, q, s⟩]
  step := Link.Step L
  ret := Link.Ret L
  abort := Link.Abort L
  call := Link.Call L
  afterCall := Link.AfterCall L

def Sem.LinkObligation {A : Iface} {Ev : Type} (L L' : Bool → Sem A A Ev) : Prop :=
  (∀ i, Nonempty (SimUp (L i) (L' i))) → (∀ i q, (L i).accepts q ↔ (L' i).accepts q) →
    Nonempty (SimUp (Sem.link L) (Sem.link L'))

end KayoPrelude
