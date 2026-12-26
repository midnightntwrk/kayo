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

namespace Sem

variable {E F : Iface} {Ev : Type}

theorem Steps.snoc {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Steps s1 es1 s2) (h2 : S.step s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h1 with
  | refl s => exact .single h2
  | cons hs _ he ih =>
    subst he
    exact .cons hs (ih h2) (List.append_assoc _ _ _)

theorem Steps.append_plus {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Steps s1 es1 s2) (h2 : S.Plus s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h1 with
  | refl s => exact h2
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

theorem Det.onDomain {S : Sem E F Ev} (hd : S.Det) (D : F.Q → Prop) : (S.onDomain D).Det where
  init_det q s1 s2 h1 h2 := hd.init_det q s1 s2 h1.2 h2.2
  step_det := hd.step_det
  term_det _ _ _ _ _ _ _ h1 h2 := hd.term_det _ _ _ _ _ _ _ h1.ofDomain h2.ofDomain
  step_term _ _ _ _ _ _ h1 h2 := hd.step_term _ _ _ _ _ _ h1 h2.ofDomain
  after_det := hd.after_det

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
  answers : ∀ q l q' es (o : Out (M.R q')), lo.ReachFrom q l → lo.ret q' l es o →
    ∃ es' o', lo.ret q l es' o'

theorem Sem.LayerCompat.ofPinned {E M F : Iface} {Ev : Type} {hi : Sem M F Ev} {lo : Sem E M Ev}
    (accepts : ∀ h es q hc, hi.Reach h → hi.call h es q hc → lo.accepts q)
    (pinned : ∀ q l q' es (o : Out (M.R q')), lo.ReachFrom q l → lo.ret q' l es o → q' = q) :
    Sem.LayerCompat hi lo where
  accepts := accepts
  answers q l q' es o hl hret := by
    cases pinned q l q' es o hl hret
    exact ⟨es, o, hret⟩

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
          obtain ⟨es', o', hret'⟩ := hc.answers _ _ _ _ _ hl hret
          obtain ⟨h', hafter⟩ := hH.receptive _ _ _ _ hr hcall o'
          exact .inl ⟨es', .top h', Layer.Step.leave hret' hafter⟩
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
  ⟨Sem.layer_total hH.total hL.total hc, hH.accepts_mono,
    hH.sim.elim fun a => hL.sim.elim fun b => ⟨a.layer b⟩⟩

structure CrashModel (St Ev : Type) where
  Disk : Type
  Rec : Type
  crash : St → Disk → Prop
  recoverStart : Disk → Rec → Prop
  recoverStep : Rec → List Ev → Rec → Prop
  recoverCrash : Rec → Disk → Prop
  recoverDone : Rec → List Ev → St → Prop

def CrashModel.RecEnabled {St Ev : Type} (C : CrashModel St Ev) (r : C.Rec) : Prop :=
  (∃ es r', C.recoverStep r es r') ∨ (∃ es s, C.recoverDone r es s)

def CrashModel.atomic {St Ev : Type} (Disk : Type) (crash : St → Disk → Prop)
    (recover : Disk → List Ev → St → Prop) : CrashModel St Ev where
  Disk := Disk
  Rec := Disk
  crash := crash
  recoverStart d r := r = d
  recoverStep _ _ _ := False
  recoverCrash r d := d = r
  recoverDone := recover

inductive CrashSt (St Disk Rec : Type) where
  | up : St → CrashSt St Disk Rec
  | down : Disk → CrashSt St Disk Rec
  | recovering : Rec → CrashSt St Disk Rec

namespace Crash

variable {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev)

abbrev St : Type := CrashSt S.St C.Disk C.Rec

inductive Step : St S C → List Ev → St S C → Prop where
  | run {s s' : S.St} {es : List Ev} : S.step s es s' → Step (.up s) es (.up s')
  | crash {s : S.St} {d : C.Disk} : S.Enabled s → C.crash s d → Step (.up s) [] (.down d)
  | recoverStart {d : C.Disk} {r : C.Rec} : C.recoverStart d r → Step (.down d) [] (.recovering r)
  | recoverStep {r r' : C.Rec} {es : List Ev} :
      C.recoverStep r es r' → Step (.recovering r) es (.recovering r')
  | recoverCrash {r : C.Rec} {d : C.Disk} :
      C.RecEnabled r → C.recoverCrash r d → Step (.recovering r) [] (.down d)
  | recoverDone {r : C.Rec} {es : List Ev} {s : S.St} :
      C.recoverDone r es s → Step (.recovering r) es (.up s)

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

/--
`withCrash` and `withVisibleCrash` fire a crash only from a state that `S.Enabled` admits and that `step` governs.
A state `sc` with a pending external `.call` resumes only through `afterCall`, so no crash fires between a `.call` and its answer.
This is sound for closed machines (`E = Iface.empty`), which have no `.call`.
An open machine must not rely on these models for a crash during a pending `.call`.
-/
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
  | recovering (r : C.Rec) : Inv S C (.recovering r)

end Crash

structure CrashSim {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    (Ci : CrashModel impl.St Ev) (Cs : CrashModel spec.St Ev) where
  D : Ci.Disk → Cs.Disk → Prop
  RIdx : Type
  rord : RIdx → RIdx → Prop
  rwf : WellFounded rord
  Rr : RIdx → Ci.Rec → Cs.Rec → Prop
  crash_sim : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → Ci.crash s1 d1 →
    ∃ d2, spec.Enabled s2 ∧ Cs.crash s2 d2 ∧ D d1 d2
  recover_start_sim : ∀ d1 d2 r1, D d1 d2 → Ci.recoverStart d1 r1 →
    ∃ j r2, Cs.recoverStart d2 r2 ∧ Rr j r1 r2
  recover_step_sim : ∀ j r1 r2 es r1', Rr j r1 r2 → Ci.recoverStep r1 es r1' →
    (∃ j' r2', Cs.recoverStep r2 es r2' ∧ Rr j' r1' r2') ∨
    (es = [] ∧ ∃ j', rord j' j ∧ Rr j' r1' r2)
  recover_crash_sim : ∀ j r1 r2 d1, Rr j r1 r2 → Ci.RecEnabled r1 → Ci.recoverCrash r1 d1 →
    ∃ d2, Cs.RecEnabled r2 ∧ Cs.recoverCrash r2 d2 ∧ D d1 d2
  recover_done_sim : ∀ j r1 r2 es s1, Rr j r1 r2 → Ci.recoverDone r1 es s1 →
    ∃ i s2, Cs.recoverDone r2 es s2 ∧ sim.R i s1 s2

def CrashSim.ofMeasure {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev} {sim : SimUp impl spec}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (D : Ci.Disk → Cs.Disk → Prop) (Rr : Ci.Rec → Cs.Rec → Prop)
    (measure : Ci.Rec → Nat := fun _ => 0)
    (crash_sim : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → Ci.crash s1 d1 →
      ∃ d2, spec.Enabled s2 ∧ Cs.crash s2 d2 ∧ D d1 d2)
    (recover_start_sim : ∀ d1 d2 r1, D d1 d2 → Ci.recoverStart d1 r1 →
      ∃ r2, Cs.recoverStart d2 r2 ∧ Rr r1 r2)
    (recover_step_sim : ∀ r1 r2 es r1', Rr r1 r2 → Ci.recoverStep r1 es r1' →
      (∃ r2', Cs.recoverStep r2 es r2' ∧ Rr r1' r2') ∨
      (es = [] ∧ measure r1' < measure r1 ∧ Rr r1' r2))
    (recover_crash_sim : ∀ r1 r2 d1, Rr r1 r2 → Ci.RecEnabled r1 → Ci.recoverCrash r1 d1 →
      ∃ d2, Cs.RecEnabled r2 ∧ Cs.recoverCrash r2 d2 ∧ D d1 d2)
    (recover_done_sim : ∀ r1 r2 es s1, Rr r1 r2 → Ci.recoverDone r1 es s1 →
      ∃ i s2, Cs.recoverDone r2 es s2 ∧ sim.R i s1 s2) :
    CrashSim sim Ci Cs where
  D := D
  RIdx := Nat
  rord := (· < ·)
  rwf := Nat.lt_wfRel.wf
  Rr j r1 r2 := j = measure r1 ∧ Rr r1 r2
  crash_sim := crash_sim
  recover_start_sim d1 d2 r1 hD hs := by
    obtain ⟨r2, hs2, hR⟩ := recover_start_sim d1 d2 r1 hD hs
    exact ⟨measure r1, r2, hs2, rfl, hR⟩
  recover_step_sim j r1 r2 es r1' hR hs := by
    obtain ⟨hj, hR⟩ := hR
    subst hj
    rcases recover_step_sim r1 r2 es r1' hR hs with ⟨r2', hs2, hR'⟩ | ⟨he, hlt, hR'⟩
    · exact .inl ⟨measure r1', r2', hs2, rfl, hR'⟩
    · exact .inr ⟨he, measure r1', hlt, rfl, hR'⟩
  recover_crash_sim _ r1 r2 d1 hR := recover_crash_sim r1 r2 d1 hR.2
  recover_done_sim _ r1 r2 es s1 hR := recover_done_sim r1 r2 es s1 hR.2

def CrashSim.atomic {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev} {sim : SimUp impl spec}
    {Di Ds : Type} {crashI : impl.St → Di → Prop} {crashS : spec.St → Ds → Prop}
    {recoverI : Di → List Ev → impl.St → Prop} {recoverS : Ds → List Ev → spec.St → Prop}
    (D : Di → Ds → Prop)
    (crash_sim : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → crashI s1 d1 →
      ∃ d2, spec.Enabled s2 ∧ crashS s2 d2 ∧ D d1 d2)
    (recover_sim : ∀ d1 d2 es s1, D d1 d2 → recoverI d1 es s1 →
      ∃ i s2, recoverS d2 es s2 ∧ sim.R i s1 s2) :
    CrashSim sim (.atomic Di crashI recoverI) (.atomic Ds crashS recoverS) where
  D := D
  RIdx := Unit
  rord := noOrd
  rwf := noOrd.wf
  Rr _ := D
  crash_sim := crash_sim
  recover_start_sim d1 d2 r1 hD hs := by
    cases hs
    exact ⟨(), d2, rfl, hD⟩
  recover_step_sim _ _ _ _ _ _ hs := hs.elim
  recover_crash_sim _ r1 r2 d1 hD hen hc := by
    cases hc
    rcases hen with ⟨_, _, h⟩ | ⟨es, s1, h⟩
    · exact h.elim
    · obtain ⟨_, s2, h2, _⟩ := recover_sim _ _ _ _ hD h
      exact ⟨r2, .inr ⟨es, s2, h2⟩, rfl, hD⟩
  recover_done_sim _ := recover_sim

def CrashSim.refl {E F : Iface} {Ev : Type} {S : Sem E F Ev} (C : CrashModel S.St Ev) :
    CrashSim (SimUp.refl S) C C where
  D d1 d2 := d2 = d1
  RIdx := Unit
  rord := noOrd
  rwf := noOrd.wf
  Rr _ r1 r2 := r2 = r1
  crash_sim _ s1 s2 d1 hR hen hc := by
    subst hR
    exact ⟨d1, hen, hc, rfl⟩
  recover_start_sim d1 d2 r1 hD hs := by
    subst hD
    exact ⟨(), r1, hs, rfl⟩
  recover_step_sim _ r1 r2 es r1' hR hs := by
    subst hR
    exact .inl ⟨(), r1', hs, rfl⟩
  recover_crash_sim _ r1 r2 d1 hR hen hc := by
    subst hR
    exact ⟨d1, hen, hc, rfl⟩
  recover_done_sim _ r1 r2 es s1 hR hd := by
    subst hR
    exact ⟨(), s1, hd, rfl⟩

def CrashSim.trans {E F : Iface} {Ev : Type} {M1 M2 M3 : Sem E F Ev}
    {sim12 : SimUp M1 M2} {sim23 : SimUp M2 M3}
    {C1 : CrashModel M1.St Ev} {C2 : CrashModel M2.St Ev} {C3 : CrashModel M3.St Ev}
    (cs12 : CrashSim sim12 C1 C2) (cs23 : CrashSim sim23 C2 C3) :
    CrashSim (sim12.trans sim23) C1 C3 where
  D d1 d3 := ∃ d2, cs12.D d1 d2 ∧ cs23.D d2 d3
  RIdx := cs23.RIdx × cs12.RIdx
  rord := Prod.Lex cs23.rord cs12.rord
  rwf := (Prod.lex ⟨_, cs23.rwf⟩ ⟨_, cs12.rwf⟩).wf
  Rr j r1 r3 := ∃ r2, cs12.Rr j.2 r1 r2 ∧ cs23.Rr j.1 r2 r3
  crash_sim i s1 s3 d1 hR hen hc := by
    obtain ⟨s2, hR12, hR23⟩ := hR
    obtain ⟨d2, hen2, hc2, hD12⟩ := cs12.crash_sim _ _ _ _ hR12 hen hc
    obtain ⟨d3, hen3, hc3, hD23⟩ := cs23.crash_sim _ _ _ _ hR23 hen2 hc2
    exact ⟨d3, hen3, hc3, d2, hD12, hD23⟩
  recover_start_sim d1 d3 r1 hD hs := by
    obtain ⟨d2, hD12, hD23⟩ := hD
    obtain ⟨j12, r2, hs2, hR12⟩ := cs12.recover_start_sim _ _ _ hD12 hs
    obtain ⟨j23, r3, hs3, hR23⟩ := cs23.recover_start_sim _ _ _ hD23 hs2
    exact ⟨(j23, j12), r3, hs3, r2, hR12, hR23⟩
  recover_step_sim j r1 r3 es r1' hR hs := by
    obtain ⟨r2, hR12, hR23⟩ := hR
    rcases cs12.recover_step_sim _ _ _ _ _ hR12 hs with
      ⟨j12', r2', hs2, hR12'⟩ | ⟨he, j12', hlt12, hR12'⟩
    · rcases cs23.recover_step_sim _ _ _ _ _ hR23 hs2 with
        ⟨j23', r3', hs3, hR23'⟩ | ⟨he, j23', hlt23, hR23'⟩
      · exact .inl ⟨(j23', j12'), r3', hs3, r2', hR12', hR23'⟩
      · exact .inr ⟨he, (j23', j12'), .left _ _ hlt23, r2', hR12', hR23'⟩
    · exact .inr ⟨he, (j.1, j12'), .right _ hlt12, r2, hR12', hR23⟩
  recover_crash_sim j r1 r3 d1 hR hen hc := by
    obtain ⟨r2, hR12, hR23⟩ := hR
    obtain ⟨d2, hen2, hc2, hD12⟩ := cs12.recover_crash_sim _ _ _ _ hR12 hen hc
    obtain ⟨d3, hen3, hc3, hD23⟩ := cs23.recover_crash_sim _ _ _ _ hR23 hen2 hc2
    exact ⟨d3, hen3, hc3, d2, hD12, hD23⟩
  recover_done_sim j r1 r3 es s1 hR hd := by
    obtain ⟨r2, hR12, hR23⟩ := hR
    obtain ⟨i12, s2, hd2, hS12⟩ := cs12.recover_done_sim _ _ _ _ _ hR12 hd
    obtain ⟨i23, s3, hd3, hS23⟩ := cs23.recover_done_sim _ _ _ _ _ hR23 hd2
    exact ⟨(i23, i12), s3, hd3, s2, hS12, hS23⟩

section CrashSimulation

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}

inductive CrashR (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    sim.Idx ⊕ (Unit ⊕ cs.RIdx) → Crash.St impl Ci → Crash.St spec Cs → Prop where
  | up {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} :
      sim.R i s1 s2 → CrashR sim cs (.inl i) (.up s1) (.up s2)
  | down {d1 : Ci.Disk} {d2 : Cs.Disk} :
      cs.D d1 d2 → CrashR sim cs (.inr (.inl ())) (.down d1) (.down d2)
  | recovering {j : cs.RIdx} {r1 : Ci.Rec} {r2 : Cs.Rec} :
      cs.Rr j r1 r2 → CrashR sim cs (.inr (.inr j)) (.recovering r1) (.recovering r2)

inductive CrashRc (sim : SimUp impl spec) (Ci : CrashModel impl.St Ev)
    (Cs : CrashModel spec.St Ev) : E.Q → Crash.St impl Ci → Crash.St spec Cs → Prop where
  | up {e : E.Q} {s1 : impl.St} {s2 : spec.St} :
      sim.Rc e s1 s2 → CrashRc sim Ci Cs e (.up s1) (.up s2)

def SimUp.withCrash (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    SimUp (impl.withCrash Ci) (spec.withCrash Cs) where
  Idx := sim.Idx ⊕ (Unit ⊕ cs.RIdx)
  ord := SumOrd sim.ord (SumOrd noOrd cs.rord)
  wf := SumOrd.wf sim.wf (SumOrd.wf noOrd.wf cs.rwf)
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
    | crash hen hcr =>
      cases hR with
      | up hR =>
        obtain ⟨d2, hen2, hcr2, hD⟩ := cs.crash_sim _ _ _ _ hR hen hcr
        exact .inl ⟨_, .down d2,
          .single (S := spec.withCrash Cs) (Crash.Step.crash hen2 hcr2), .down hD⟩
    | recoverStart hstart =>
      cases hR with
      | down hD =>
        obtain ⟨j, r2, hstart2, hRr⟩ := cs.recover_start_sim _ _ _ hD hstart
        exact .inl ⟨_, .recovering r2,
          .single (S := spec.withCrash Cs) (Crash.Step.recoverStart hstart2), .recovering hRr⟩
    | recoverStep hstep =>
      cases hR with
      | recovering hRr =>
        rcases cs.recover_step_sim _ _ _ _ _ hRr hstep with
          ⟨j', r2', hstep2, hRr'⟩ | ⟨he, j', hlt, hRr'⟩
        · exact .inl ⟨_, .recovering r2',
            .single (S := spec.withCrash Cs) (Crash.Step.recoverStep hstep2), .recovering hRr'⟩
        · exact .inr ⟨he, _, .inr (.inr hlt), .recovering hRr'⟩
    | recoverCrash hen hcr =>
      cases hR with
      | recovering hRr =>
        obtain ⟨d2, hen2, hcr2, hD⟩ := cs.recover_crash_sim _ _ _ _ hRr hen hcr
        exact .inl ⟨_, .down d2,
          .single (S := spec.withCrash Cs) (Crash.Step.recoverCrash hen2 hcr2), .down hD⟩
    | recoverDone hdone =>
      cases hR with
      | recovering hRr =>
        obtain ⟨i, b, hdone2, hR'⟩ := cs.recover_done_sim _ _ _ _ _ hRr hdone
        exact .inl ⟨.inl i, .up b,
          .single (S := spec.withCrash Cs) (Crash.Step.recoverDone hdone2), .up hR'⟩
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

structure CrashInvariant {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev) where
  up : S.St → Prop
  down : C.Disk → Prop
  recovering : C.Rec → Prop
  init_inv : ∀ q s, S.accepts q → S.init q s → up s
  step_inv : ∀ s es s', up s → S.step s es s' → up s'
  after_call_inv : ∀ s es q sc r s', up s → S.call s es q sc → S.afterCall q sc r s' → up s'
  crash_inv : ∀ s d, up s → S.Enabled s → C.crash s d → down d
  recover_start_inv : ∀ d r, down d → C.recoverStart d r → recovering r
  recover_step_inv : ∀ r es r', recovering r → C.recoverStep r es r' → recovering r'
  recover_crash_inv : ∀ r d, recovering r → C.RecEnabled r → C.recoverCrash r d → down d
  recover_done_inv : ∀ r es s, recovering r → C.recoverDone r es s → up s

namespace CrashInvariant

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

def Holds (I : CrashInvariant S C) : Crash.St S C → Prop
  | .up s => I.up s
  | .down d => I.down d
  | .recovering r => I.recovering r

theorem reach (I : CrashInvariant S C) {s : (S.withCrash C).St}
    (h : (S.withCrash C).Reach s) : I.Holds s := by
  induction h with
  | init hacc hinit =>
    obtain ⟨s0, hinit', rfl⟩ := hinit
    exact I.init_inv _ _ hacc hinit'
  | step _ hstep ih =>
    cases hstep with
    | run h => exact I.step_inv _ _ _ ih h
    | crash hen hc => exact I.crash_inv _ _ ih hen hc
    | recoverStart h => exact I.recover_start_inv _ _ ih h
    | recoverStep h => exact I.recover_step_inv _ _ _ ih h
    | recoverCrash hen h => exact I.recover_crash_inv _ _ ih hen h
    | recoverDone h => exact I.recover_done_inv _ _ _ ih h
  | afterCall _ hcall hafter ih =>
    cases hcall with
    | mk h1 =>
      cases hafter with
      | mk h2 => exact I.after_call_inv _ _ _ _ _ _ ih h1 h2

end CrashInvariant

namespace Sem

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem withCrash_inv (hrec : ∀ r es s, C.recoverDone r es s → S.Reach s)
    {s : (S.withCrash C).St} (h : (S.withCrash C).Reach s) : Crash.Inv S C s := by
  induction h with
  | init hacc hinit =>
    obtain ⟨s0, hinit', rfl⟩ := hinit
    exact .up (.init hacc hinit')
  | step _ hstep ih =>
    cases hstep with
    | run h => cases ih with | up hr => exact .up (.step hr h)
    | crash _ _ => exact .down _
    | recoverStart _ => exact .recovering _
    | recoverStep _ => exact .recovering _
    | recoverCrash _ _ => exact .down _
    | recoverDone h => exact .up (hrec _ _ _ h)
  | afterCall _ hcall hafter ih =>
    cases hcall with
    | mk h1 =>
      cases hafter with
      | mk h2 => cases ih with | up hr => exact .up (.afterCall hr h1 h2)

theorem withCrash_total_reach
    (hinit : ∀ q, S.accepts q → ∃ s, S.init q s)
    (hup : ∀ s, (S.withCrash C).Reach (.up s) → S.Enabled s)
    (hrecv : ∀ s es q sc, (S.withCrash C).Reach (.up s) → S.call s es q sc →
      ∀ r, ∃ s', S.afterCall q sc r s')
    (hstart : ∀ d, (S.withCrash C).Reach (.down d) → ∃ r, C.recoverStart d r)
    (hlive : ∀ r, (S.withCrash C).Reach (.recovering r) → C.RecEnabled r) :
    (S.withCrash C).Total where
  init_total q hacc := by
    obtain ⟨s, hinit⟩ := hinit q hacc
    exact ⟨.up s, s, hinit, rfl⟩
  progress s hreach := by
    cases s with
    | up s =>
      rcases hup s hreach with ⟨es, s', hstep⟩ | ⟨es, k, s', hterm⟩
      · exact .inl ⟨es, .up s', Crash.Step.run hstep⟩
      · cases hterm with
        | ret hret => exact .inr ⟨es, .ret _ _, _, .ret (Crash.Ret.mk hret)⟩
        | abort hab => exact .inr ⟨es, .abort _, _, .abort (Crash.Abort.mk hab)⟩
        | call hcall => exact .inr ⟨es, .call _, _, .call (Crash.Call.mk hcall)⟩
    | down d =>
      obtain ⟨r, hr⟩ := hstart d hreach
      exact .inl ⟨[], .recovering r, Crash.Step.recoverStart hr⟩
    | recovering r =>
      rcases hlive r hreach with ⟨es, r', hstep⟩ | ⟨es, s, hdone⟩
      · exact .inl ⟨es, .recovering r', Crash.Step.recoverStep hstep⟩
      · exact .inl ⟨es, .up s, Crash.Step.recoverDone hdone⟩
  receptive s es e sc hreach hcall r := by
    cases hcall with
    | mk h =>
      obtain ⟨s', h'⟩ := hrecv _ _ _ _ hreach h r
      exact ⟨.up s', .mk h'⟩

theorem withCrash_total_inv (I : CrashInvariant S C)
    (hinit : ∀ q, S.accepts q → ∃ s, S.init q s)
    (hup : ∀ s, I.up s → S.Enabled s)
    (hrecv : ∀ s es q sc, I.up s → S.call s es q sc → ∀ r, ∃ s', S.afterCall q sc r s')
    (hstart : ∀ d, I.down d → ∃ r, C.recoverStart d r)
    (hlive : ∀ r, I.recovering r → C.RecEnabled r) :
    (S.withCrash C).Total :=
  withCrash_total_reach hinit (fun s h => hup s (I.reach h))
    (fun s es q sc h => hrecv s es q sc (I.reach h))
    (fun d h => hstart d (I.reach h)) (fun r h => hlive r (I.reach h))

theorem withCrash_total (hS : S.Total)
    (hstart : ∀ d, ∃ r, C.recoverStart d r) (hlive : ∀ r, C.RecEnabled r)
    (hrec : ∀ r es s, C.recoverDone r es s → S.Reach s) :
    (S.withCrash C).Total :=
  withCrash_total_reach hS.init_total
    (fun s h => by cases withCrash_inv hrec h with | up hr => exact hS.progress s hr)
    (fun s es q sc h hc => by
      cases withCrash_inv hrec h with | up hr => exact hS.receptive s es q sc hr hc)
    (fun d _ => hstart d) (fun r _ => hlive r)

theorem withCrash_up_enabled {s : S.St} (hT : (S.withCrash C).Total)
    (hreach : (S.withCrash C).Reach (.up s)) : S.Enabled s := by
  rcases hT.progress _ hreach with ⟨es, s', hstep⟩ | ⟨es, k, s', hterm⟩
  · cases hstep with
    | run h => exact .inl ⟨_, _, h⟩
    | crash hen _ => exact hen
  · cases hterm with
    | ret h => cases h with | mk h => exact .inr ⟨_, _, _, .ret h⟩
    | abort h => cases h with | mk h => exact .inr ⟨_, _, _, .abort h⟩
    | call h => cases h with | mk h => exact .inr ⟨_, _, _, .call h⟩

theorem withCrash_recovering_enabled {r : C.Rec} (hT : (S.withCrash C).Total)
    (hreach : (S.withCrash C).Reach (.recovering r)) : C.RecEnabled r := by
  rcases hT.progress _ hreach with ⟨es, s', hstep⟩ | ⟨es, k, s', hterm⟩
  · cases hstep with
    | recoverStep h => exact .inl ⟨_, _, h⟩
    | recoverCrash hen _ => exact hen
    | recoverDone h => exact .inr ⟨_, _, h⟩
  · cases hterm with
    | ret h => cases h
    | abort h => cases h
    | call h => cases h

end Sem

theorem Refines.withCrash_reach {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (hinit : ∀ q, impl.accepts q → ∃ s, impl.init q s)
    (hacc : ∀ q, spec.accepts q → impl.accepts q)
    (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs)
    (hup : ∀ s, (impl.withCrash Ci).Reach (.up s) → impl.Enabled s)
    (hrecv : ∀ s es q sc, (impl.withCrash Ci).Reach (.up s) → impl.call s es q sc →
      ∀ r, ∃ s', impl.afterCall q sc r s')
    (hstart : ∀ d, (impl.withCrash Ci).Reach (.down d) → ∃ r, Ci.recoverStart d r)
    (hlive : ∀ r, (impl.withCrash Ci).Reach (.recovering r) → Ci.RecEnabled r) :
    Refines (impl.withCrash Ci) (spec.withCrash Cs) :=
  ⟨Sem.withCrash_total_reach hinit hup hrecv hstart hlive, hacc, ⟨sim.withCrash cs⟩⟩

theorem Refines.withCrash_inv {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (I : CrashInvariant impl Ci)
    (hinit : ∀ q, impl.accepts q → ∃ s, impl.init q s)
    (hacc : ∀ q, spec.accepts q → impl.accepts q)
    (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs)
    (hup : ∀ s, I.up s → impl.Enabled s)
    (hrecv : ∀ s es q sc, I.up s → impl.call s es q sc → ∀ r, ∃ s', impl.afterCall q sc r s')
    (hstart : ∀ d, I.down d → ∃ r, Ci.recoverStart d r)
    (hlive : ∀ r, I.recovering r → Ci.RecEnabled r) :
    Refines (impl.withCrash Ci) (spec.withCrash Cs) :=
  ⟨Sem.withCrash_total_inv I hinit hup hrecv hstart hlive, hacc, ⟨sim.withCrash cs⟩⟩

theorem Refines.withCrash {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (ht : impl.Total) (hacc : ∀ q, spec.accepts q → impl.accepts q)
    (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs)
    (hstart : ∀ d, ∃ r, Ci.recoverStart d r) (hlive : ∀ r, Ci.RecEnabled r)
    (hrec : ∀ r es s, Ci.recoverDone r es s → impl.Reach s) :
    Refines (impl.withCrash Ci) (spec.withCrash Cs) :=
  ⟨Sem.withCrash_total ht hstart hlive hrec, hacc, ⟨sim.withCrash cs⟩⟩

inductive CrashEv where
  | crash
  deriving DecidableEq, Repr

namespace Crash

variable {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev)

inductive VStep : St S C → List (Ev ⊕ CrashEv) → St S C → Prop where
  | run {s s' : S.St} {es : List Ev} {ves : List (Ev ⊕ CrashEv)} :
      S.step s es s' → ves = es.map .inl → VStep (.up s) ves (.up s')
  | crash {s : S.St} {d : C.Disk} :
      S.Enabled s → C.crash s d → VStep (.up s) [.inr .crash] (.down d)
  | recoverStart {d : C.Disk} {r : C.Rec} :
      C.recoverStart d r → VStep (.down d) [] (.recovering r)
  | recoverStep {r r' : C.Rec} {es : List Ev} {ves : List (Ev ⊕ CrashEv)} :
      C.recoverStep r es r' → ves = es.map .inl → VStep (.recovering r) ves (.recovering r')
  | recoverCrash {r : C.Rec} {d : C.Disk} :
      C.RecEnabled r → C.recoverCrash r d → VStep (.recovering r) [.inr .crash] (.down d)
  | recoverDone {r : C.Rec} {es : List Ev} {ves : List (Ev ⊕ CrashEv)} {s : S.St} :
      C.recoverDone r es s → ves = es.map .inl → VStep (.recovering r) ves (.up s)

inductive VRet (q : F.Q) : St S C → List (Ev ⊕ CrashEv) → Out (F.R q) → Prop where
  | mk {s : S.St} {es : List Ev} {ves : List (Ev ⊕ CrashEv)} {o : Out (F.R q)} :
      S.ret q s es o → ves = es.map .inl → VRet q (.up s) ves o

inductive VAbort : St S C → List (Ev ⊕ CrashEv) → UInt16 → Prop where
  | mk {s : S.St} {es : List Ev} {ves : List (Ev ⊕ CrashEv)} {c : UInt16} :
      S.abort s es c → ves = es.map .inl → VAbort (.up s) ves c

inductive VCall : St S C → List (Ev ⊕ CrashEv) → E.Q → St S C → Prop where
  | mk {s sc : S.St} {es : List Ev} {ves : List (Ev ⊕ CrashEv)} {e : E.Q} :
      S.call s es e sc → ves = es.map .inl → VCall (.up s) ves e (.up sc)

end Crash

def Sem.withVisibleCrash {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev) :
    Sem E F (Ev ⊕ CrashEv) where
  St := Crash.St S C
  accepts := S.accepts
  init q s := ∃ s0, S.init q s0 ∧ s = .up s0
  step := Crash.VStep S C
  ret := Crash.VRet S C
  abort := Crash.VAbort S C
  call := Crash.VCall S C
  afterCall := Crash.AfterCall S C

namespace Crash

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem erase_lift (es : List Ev) :
    (es.map (Sum.inl (β := CrashEv))).filterMap Sum.getLeft? = es := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (e :: ·) ih

theorem erase_append (v1 v2 : List (Ev ⊕ CrashEv)) :
    (v1 ++ v2).filterMap Sum.getLeft? = v1.filterMap Sum.getLeft? ++ v2.filterMap Sum.getLeft? := by
  induction v1 with
  | nil => rfl
  | cons a v1 ih =>
    cases a with
    | inl e => exact congrArg (e :: ·) ih
    | inr c => exact ih

theorem lift_append (es1 es2 : List Ev) :
    (es1 ++ es2).map (Sum.inl (β := CrashEv)) = es1.map .inl ++ es2.map .inl := by
  induction es1 with
  | nil => rfl
  | cons e es1 ih => exact congrArg (Sum.inl e :: ·) ih

theorem VStep.erase {s s' : St S C} {ves : List (Ev ⊕ CrashEv)} (h : VStep S C s ves s') :
    Step S C s (ves.filterMap Sum.getLeft?) s' := by
  cases h with
  | run h he => subst he; rw [erase_lift]; exact .run h
  | crash hen hc => exact .crash hen hc
  | recoverStart h => exact .recoverStart h
  | recoverStep h he => subst he; rw [erase_lift]; exact .recoverStep h
  | recoverCrash hen hc => exact .recoverCrash hen hc
  | recoverDone h he => subst he; rw [erase_lift]; exact .recoverDone h

theorem Step.visible {s s' : St S C} {es : List Ev} (h : Step S C s es s') :
    ∃ ves, VStep S C s ves s' ∧ ves.filterMap Sum.getLeft? = es := by
  cases h with
  | run h => exact ⟨_, .run h rfl, erase_lift _⟩
  | crash hen hc => exact ⟨_, .crash hen hc, rfl⟩
  | recoverStart h => exact ⟨_, .recoverStart h, rfl⟩
  | recoverStep h => exact ⟨_, .recoverStep h rfl, erase_lift _⟩
  | recoverCrash hen hc => exact ⟨_, .recoverCrash hen hc, rfl⟩
  | recoverDone h => exact ⟨_, .recoverDone h rfl, erase_lift _⟩

theorem vsteps_up {s s' : S.St} {es : List Ev} (hs : S.Steps s es s') :
    (S.withVisibleCrash C).Steps (.up s) (es.map .inl) (.up s') := by
  induction hs with
  | refl s => exact .refl _
  | cons h1 _ he ih =>
    exact .cons (S := S.withVisibleCrash C) (VStep.run h1 rfl) ih (by rw [he, lift_append])

theorem vplus_up {s s' : S.St} {es : List Ev} (hs : S.Plus s es s') :
    (S.withVisibleCrash C).Plus (.up s) (es.map .inl) (.up s') := by
  induction hs with
  | single h1 => exact .single (S := S.withVisibleCrash C) (VStep.run h1 rfl)
  | cons h1 _ he ih =>
    exact .cons (S := S.withVisibleCrash C) (VStep.run h1 rfl) ih (by rw [he, lift_append])

end Crash

namespace Sem

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem withVisibleCrash_steps_erase {s s' : (S.withVisibleCrash C).St} {ves : List (Ev ⊕ CrashEv)}
    (h : (S.withVisibleCrash C).Steps s ves s') :
    (S.withCrash C).Steps s (ves.filterMap Sum.getLeft?) s' := by
  induction h with
  | refl s => exact .refl _
  | cons h1 _ he ih =>
    subst he
    exact .cons (S := S.withCrash C) (Crash.VStep.erase h1) ih (Crash.erase_append _ _)

theorem withCrash_steps_visible {s s' : (S.withCrash C).St} {es : List Ev}
    (h : (S.withCrash C).Steps s es s') :
    ∃ ves, (S.withVisibleCrash C).Steps s ves s' ∧ ves.filterMap Sum.getLeft? = es := by
  induction h with
  | refl s => exact ⟨[], .refl _, rfl⟩
  | cons h1 _ he ih =>
    obtain ⟨v1, hv1, e1⟩ := Crash.Step.visible h1
    obtain ⟨v2, hv2, e2⟩ := ih
    exact ⟨v1 ++ v2, .cons (S := S.withVisibleCrash C) hv1 hv2 rfl,
      by rw [Crash.erase_append, e1, e2, he]⟩

theorem withVisibleCrash_term_erase {s s' : (S.withVisibleCrash C).St} {ves : List (Ev ⊕ CrashEv)}
    {k : End E F} (h : (S.withVisibleCrash C).Term s ves k s') :
    (S.withCrash C).Term s (ves.filterMap Sum.getLeft?) k s' := by
  cases h with
  | ret h =>
    cases h with
    | mk h he => subst he; rw [Crash.erase_lift]; exact .ret (S := S.withCrash C) (Crash.Ret.mk h)
  | abort h =>
    cases h with
    | mk h he =>
      subst he; rw [Crash.erase_lift]; exact .abort (S := S.withCrash C) (Crash.Abort.mk h)
  | call h =>
    cases h with
    | mk h he => subst he; rw [Crash.erase_lift]; exact .call (S := S.withCrash C) (Crash.Call.mk h)

theorem withCrash_term_visible {s s' : (S.withCrash C).St} {es : List Ev} {k : End E F}
    (h : (S.withCrash C).Term s es k s') :
    ∃ ves, (S.withVisibleCrash C).Term s ves k s' ∧ ves.filterMap Sum.getLeft? = es := by
  cases h with
  | ret h =>
    cases h with
    | mk h =>
      exact ⟨_, .ret (S := S.withVisibleCrash C) (Crash.VRet.mk h rfl), Crash.erase_lift _⟩
  | abort h =>
    cases h with
    | mk h =>
      exact ⟨_, .abort (S := S.withVisibleCrash C) (Crash.VAbort.mk h rfl), Crash.erase_lift _⟩
  | call h =>
    cases h with
    | mk h =>
      exact ⟨_, .call (S := S.withVisibleCrash C) (Crash.VCall.mk h rfl), Crash.erase_lift _⟩

theorem withVisibleCrash_endsWith_erase {s s' : (S.withVisibleCrash C).St} {ves : List (Ev ⊕ CrashEv)}
    {k : End E F} (h : (S.withVisibleCrash C).EndsWith s ves k s') :
    (S.withCrash C).EndsWith s (ves.filterMap Sum.getLeft?) k s' := by
  cases h with
  | intro hs ht he =>
    subst he
    exact .intro (withVisibleCrash_steps_erase hs) (withVisibleCrash_term_erase ht)
      (Crash.erase_append _ _)

theorem withCrash_endsWith_visible {s s' : (S.withCrash C).St} {es : List Ev} {k : End E F}
    (h : (S.withCrash C).EndsWith s es k s') :
    ∃ ves, (S.withVisibleCrash C).EndsWith s ves k s' ∧ ves.filterMap Sum.getLeft? = es := by
  cases h with
  | intro hs ht he =>
    obtain ⟨v1, hv1, e1⟩ := withCrash_steps_visible hs
    obtain ⟨v2, hv2, e2⟩ := withCrash_term_visible ht
    exact ⟨v1 ++ v2, .intro hv1 hv2 rfl, by rw [Crash.erase_append, e1, e2, he]⟩

theorem withVisibleCrash_reach_erase {s : (S.withVisibleCrash C).St}
    (h : (S.withVisibleCrash C).Reach s) : (S.withCrash C).Reach s := by
  induction h with
  | init hacc hinit => exact .init (S := S.withCrash C) hacc hinit
  | step _ hstep ih => exact .step (S := S.withCrash C) ih (Crash.VStep.erase hstep)
  | afterCall _ hcall hafter ih =>
    cases hcall with
    | mk h he => exact .afterCall (S := S.withCrash C) ih (Crash.Call.mk h) hafter

theorem withCrash_reach_visible {s : (S.withCrash C).St}
    (h : (S.withCrash C).Reach s) : (S.withVisibleCrash C).Reach s := by
  induction h with
  | init hacc hinit => exact .init (S := S.withVisibleCrash C) hacc hinit
  | step _ hstep ih =>
    obtain ⟨_, hv, _⟩ := Crash.Step.visible hstep
    exact .step (S := S.withVisibleCrash C) ih hv
  | afterCall _ hcall hafter ih =>
    cases hcall with
    | mk h => exact .afterCall (S := S.withVisibleCrash C) ih (Crash.VCall.mk h rfl) hafter

theorem withVisibleCrash_reach_iff {s : Crash.St S C} :
    (S.withVisibleCrash C).Reach s ↔ (S.withCrash C).Reach s :=
  ⟨withVisibleCrash_reach_erase, withCrash_reach_visible⟩

theorem withVisibleCrash_total (h : (S.withCrash C).Total) : (S.withVisibleCrash C).Total where
  init_total := h.init_total
  progress s hr := by
    rcases h.progress s (withVisibleCrash_reach_iff.mp hr) with ⟨es, s', hs⟩ | ⟨es, k, s', ht⟩
    · obtain ⟨ves, hv, _⟩ := Crash.Step.visible hs
      exact .inl ⟨ves, s', hv⟩
    · obtain ⟨ves, hv, _⟩ := withCrash_term_visible ht
      exact .inr ⟨ves, k, s', hv⟩
  receptive s ves q sc hr hc r := by
    cases hc with
    | mk hcall he =>
      exact h.receptive _ _ q _ (withVisibleCrash_reach_iff.mp hr) (Crash.Call.mk hcall) r

end Sem

section VisibleCrashSimulation

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}

def SimUp.withVisibleCrash (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    SimUp (impl.withVisibleCrash Ci) (spec.withVisibleCrash Cs) where
  Idx := sim.Idx ⊕ (Unit ⊕ cs.RIdx)
  ord := SumOrd sim.ord (SumOrd noOrd cs.rord)
  wf := SumOrd.wf sim.wf (SumOrd.wf noOrd.wf cs.rwf)
  R := CrashR sim cs
  Rc := CrashRc sim Ci Cs
  init_sim q s1 hinit := by
    obtain ⟨a, hinit1, rfl⟩ := hinit
    obtain ⟨i, b, hinit2, hR⟩ := sim.init_sim q a hinit1
    exact ⟨.inl i, .up b, ⟨b, hinit2, rfl⟩, .up hR⟩
  step_sim idx s1 ves s1' s2 hR hs := by
    cases hs with
    | run hstep hv =>
      subst hv
      cases hR with
      | up hR =>
        rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨i', b', hp, hR'⟩ | ⟨he, i', hlt, hR'⟩
        · exact .inl ⟨.inl i', .up b', Crash.vplus_up hp, .up hR'⟩
        · subst he
          exact .inr ⟨rfl, .inl i', .inl hlt, .up hR'⟩
    | crash hen hcr =>
      cases hR with
      | up hR =>
        obtain ⟨d2, hen2, hcr2, hD⟩ := cs.crash_sim _ _ _ _ hR hen hcr
        exact .inl ⟨_, .down d2,
          .single (S := spec.withVisibleCrash Cs) (Crash.VStep.crash hen2 hcr2), .down hD⟩
    | recoverStart hstart =>
      cases hR with
      | down hD =>
        obtain ⟨j, r2, hstart2, hRr⟩ := cs.recover_start_sim _ _ _ hD hstart
        exact .inl ⟨_, .recovering r2,
          .single (S := spec.withVisibleCrash Cs) (Crash.VStep.recoverStart hstart2),
          .recovering hRr⟩
    | recoverStep hstep hv =>
      subst hv
      cases hR with
      | recovering hRr =>
        rcases cs.recover_step_sim _ _ _ _ _ hRr hstep with
          ⟨j', r2', hstep2, hRr'⟩ | ⟨he, j', hlt, hRr'⟩
        · exact .inl ⟨_, .recovering r2',
            .single (S := spec.withVisibleCrash Cs) (Crash.VStep.recoverStep hstep2 rfl),
            .recovering hRr'⟩
        · subst he
          exact .inr ⟨rfl, _, .inr (.inr hlt), .recovering hRr'⟩
    | recoverCrash hen hcr =>
      cases hR with
      | recovering hRr =>
        obtain ⟨d2, hen2, hcr2, hD⟩ := cs.recover_crash_sim _ _ _ _ hRr hen hcr
        exact .inl ⟨_, .down d2,
          .single (S := spec.withVisibleCrash Cs) (Crash.VStep.recoverCrash hen2 hcr2),
          .down hD⟩
    | recoverDone hdone hv =>
      subst hv
      cases hR with
      | recovering hRr =>
        obtain ⟨i, b, hdone2, hR'⟩ := cs.recover_done_sim _ _ _ _ _ hRr hdone
        exact .inl ⟨.inl i, .up b,
          .single (S := spec.withVisibleCrash Cs) (Crash.VStep.recoverDone hdone2 rfl),
          .up hR'⟩
  ends_sim idx s1 ves k s1' s2 hR ht := by
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret hv =>
        subst hv
        cases hR with
        | up hR =>
          obtain ⟨b', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.ret hret)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | ret hret2 =>
              exact ⟨.up _,
                .intro (Crash.vsteps_up hs2) (.ret (Crash.VRet.mk hret2 rfl))
                  (by rw [he2, Crash.lift_append]),
                fun _ hk => by cases hk⟩
    | abort habort =>
      cases habort with
      | mk hab hv =>
        subst hv
        cases hR with
        | up hR =>
          obtain ⟨b', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.abort hab)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | abort hab2 =>
              exact ⟨.up _,
                .intro (Crash.vsteps_up hs2) (.abort (Crash.VAbort.mk hab2 rfl))
                  (by rw [he2, Crash.lift_append]),
                fun _ hk => by cases hk⟩
    | call hcall =>
      cases hcall with
      | mk hc hv =>
        subst hv
        cases hR with
        | up hR =>
          obtain ⟨bc, hends, hrc⟩ := sim.ends_sim _ _ _ _ _ _ hR (.call hc)
          cases hends with
          | intro hs2 ht2 he2 =>
            cases ht2 with
            | call hc2 =>
              exact ⟨.up bc,
                .intro (Crash.vsteps_up hs2) (.call (Crash.VCall.mk hc2 rfl))
                  (by rw [he2, Crash.lift_append]),
                fun e hk => by cases hk; exact .up (hrc _ rfl)⟩
  after_call_sim e s1 r s1' s2 hRc ha := by
    cases ha with
    | mk h =>
      cases hRc with
      | up hRc =>
        obtain ⟨i, b', h2, hR⟩ := sim.after_call_sim _ _ _ _ _ hRc h
        exact ⟨.inl i, .up b', .mk h2, .up hR⟩

end VisibleCrashSimulation

theorem Refines.withVisibleCrash {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (ht : (impl.withCrash Ci).Total) (hacc : ∀ q, spec.accepts q → impl.accepts q)
    (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    Refines (impl.withVisibleCrash Ci) (spec.withVisibleCrash Cs) :=
  ⟨Sem.withVisibleCrash_total ht, hacc, ⟨sim.withVisibleCrash cs⟩⟩

namespace Crash

variable {E : Iface} {Ev : Type}

def eraseObs : RunObs E (Ev ⊕ CrashEv) → Option (RunObs E Ev)
  | .ev (.inl e) => some (.ev e)
  | .ev (.inr _) => none
  | .ret => some .ret
  | .abort => some .abort
  | .call q => some (.call q)
  | .answer q r => some (.answer q r)

theorem eraseObs_evs (ves : List (Ev ⊕ CrashEv)) :
    (RunObs.evs (E := E) ves).filterMap eraseObs = RunObs.evs (ves.filterMap Sum.getLeft?) := by
  induction ves with
  | nil => rfl
  | cons a ves ih =>
    cases a with
    | inl e => exact congrArg (RunObs.ev e :: ·) ih
    | inr c => exact ih

theorem eraseObs_append (o1 o2 : List (RunObs E (Ev ⊕ CrashEv))) :
    (o1 ++ o2).filterMap eraseObs = o1.filterMap eraseObs ++ o2.filterMap eraseObs := by
  induction o1 with
  | nil => rfl
  | cons a o1 ih =>
    cases a with
    | ev e =>
      cases e with
      | inl e => exact congrArg (RunObs.ev e :: ·) ih
      | inr c => exact ih
    | ret => exact congrArg (RunObs.ret :: ·) ih
    | abort => exact congrArg (RunObs.abort :: ·) ih
    | call q => exact congrArg (RunObs.call q :: ·) ih
    | answer q r => exact congrArg (RunObs.answer q r :: ·) ih

theorem eraseObs_end {F : Iface} (k : End E F) :
    [(k.obs : RunObs E (Ev ⊕ CrashEv))].filterMap eraseObs = [k.obs] := by
  cases k <;> rfl

end Crash

namespace Sem

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem withVisibleCrash_plus_erase {s s' : (S.withVisibleCrash C).St} {ves : List (Ev ⊕ CrashEv)}
    (h : (S.withVisibleCrash C).Plus s ves s') :
    (S.withCrash C).Plus s (ves.filterMap Sum.getLeft?) s' := by
  induction h with
  | single h1 => exact .single (S := S.withCrash C) (Crash.VStep.erase h1)
  | cons h1 _ he ih =>
    subst he
    exact .cons (S := S.withCrash C) (Crash.VStep.erase h1) ih (Crash.erase_append _ _)

theorem withVisibleCrash_run_erase {s : (S.withVisibleCrash C).St}
    {o : List (RunObs E (Ev ⊕ CrashEv))} (h : (S.withVisibleCrash C).Run s o) :
    (S.withCrash C).Run s (o.filterMap Crash.eraseObs) := by
  induction h with
  | steps hs =>
    rw [Crash.eraseObs_evs]
    exact .steps (withVisibleCrash_steps_erase hs)
  | ends he =>
    rw [Crash.eraseObs_append, Crash.eraseObs_evs, Crash.eraseObs_end]
    exact .ends (withVisibleCrash_endsWith_erase he)
  | resume he ha _ ih =>
    rw [Crash.eraseObs_append, Crash.eraseObs_evs]
    exact .resume (S := S.withCrash C) (withVisibleCrash_endsWith_erase he) ha ih

theorem withCrash_run_visible {s : (S.withCrash C).St} {o : List (RunObs E Ev)}
    (h : (S.withCrash C).Run s o) :
    ∃ vo, (S.withVisibleCrash C).Run s vo ∧ vo.filterMap Crash.eraseObs = o := by
  induction h with
  | steps hs =>
    obtain ⟨ves, hv, e⟩ := withCrash_steps_visible hs
    exact ⟨_, .steps hv, by rw [Crash.eraseObs_evs, e]⟩
  | ends he =>
    obtain ⟨ves, hv, e⟩ := withCrash_endsWith_visible he
    exact ⟨_, .ends hv, by rw [Crash.eraseObs_append, Crash.eraseObs_evs, e, Crash.eraseObs_end]⟩
  | @resume _ _ _ es q r _ he ha _ ih =>
    obtain ⟨ves, hv, e⟩ := withCrash_endsWith_visible he
    obtain ⟨vo, hvo, eo⟩ := ih
    refine ⟨_, .resume (S := S.withVisibleCrash C) hv ha hvo, ?_⟩
    rw [Crash.eraseObs_append, Crash.eraseObs_evs, e]
    exact congrArg (fun t => RunObs.evs es ++ RunObs.call q :: RunObs.answer q r :: t) eo

theorem withCrash_total_of_visible (h : (S.withVisibleCrash C).Total) : (S.withCrash C).Total where
  init_total := h.init_total
  progress s hr := by
    rcases h.progress s (withVisibleCrash_reach_iff.mpr hr) with ⟨ves, s', hs⟩ | ⟨ves, k, s', ht⟩
    · exact .inl ⟨_, s', Crash.VStep.erase hs⟩
    · exact .inr ⟨_, k, s', withVisibleCrash_term_erase ht⟩
  receptive s es q sc hr hc r := by
    cases hc with
    | mk hcall =>
      exact h.receptive _ _ q _ (withVisibleCrash_reach_iff.mpr hr) (Crash.VCall.mk hcall rfl) r

end Sem

def SimUp.hideCrashEv {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (sim : SimUp (impl.withVisibleCrash Ci) (spec.withVisibleCrash Cs)) :
    SimUp (impl.withCrash Ci) (spec.withCrash Cs) where
  Idx := sim.Idx
  ord := sim.ord
  wf := sim.wf
  R := sim.R
  Rc := sim.Rc
  init_sim := sim.init_sim
  step_sim i s1 es s1' s2 hR hs := by
    obtain ⟨ves, hv, he⟩ := Crash.Step.visible hs
    subst he
    rcases sim.step_sim i s1 ves s1' s2 hR hv with ⟨i', s2', hp, hR'⟩ | ⟨he, h⟩
    · exact .inl ⟨i', s2', Sem.withVisibleCrash_plus_erase hp, hR'⟩
    · subst he
      exact .inr ⟨rfl, h⟩
  ends_sim i s1 es k s1' s2 hR ht := by
    obtain ⟨ves, hv, he⟩ := Sem.withCrash_term_visible ht
    subst he
    obtain ⟨s2', hends, hrc⟩ := sim.ends_sim i s1 ves k s1' s2 hR hv
    exact ⟨s2', Sem.withVisibleCrash_endsWith_erase hends, hrc⟩
  after_call_sim := sim.after_call_sim

theorem Refines.hideCrashEv {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (h : Refines (impl.withVisibleCrash Ci) (spec.withVisibleCrash Cs)) :
    Refines (impl.withCrash Ci) (spec.withCrash Cs) :=
  ⟨Sem.withCrash_total_of_visible h.total, h.accepts_mono, h.sim.elim fun sim => ⟨sim.hideCrashEv⟩⟩

/-- info: 'KayoPrelude.Sem.withVisibleCrash_run_erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Sem.withVisibleCrash_run_erase

/-- info: 'KayoPrelude.Sem.withCrash_run_visible' does not depend on any axioms -/
#guard_msgs in
#print axioms Sem.withCrash_run_visible

/-- info: 'KayoPrelude.Refines.hideCrashEv' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.hideCrashEv

/-- info: 'KayoPrelude.SimUp.withCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms SimUp.withCrash

/-- info: 'KayoPrelude.Sem.withCrash_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sem.withCrash_total

/-- info: 'KayoPrelude.Refines.withCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.withCrash

/-- info: 'KayoPrelude.CrashSim.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CrashSim.trans

/-- info: 'KayoPrelude.Refines.withCrash_reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.withCrash_reach

/-- info: 'KayoPrelude.Refines.withCrash_inv' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.withCrash_inv

/-- info: 'KayoPrelude.Sem.withVisibleCrash_steps_erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Sem.withVisibleCrash_steps_erase

/-- info: 'KayoPrelude.Sem.withCrash_steps_visible' does not depend on any axioms -/
#guard_msgs in
#print axioms Sem.withCrash_steps_visible

/-- info: 'KayoPrelude.SimUp.withVisibleCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms SimUp.withVisibleCrash

/-- info: 'KayoPrelude.Refines.withVisibleCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.withVisibleCrash

theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih

namespace Sem

variable {E F : Iface} {Ev : Type}

theorem Steps.single0 {S : Sem E F Ev} {s1 s2 : S.St} {es : List Ev}
    (h : S.step s1 es s2) : S.Steps s1 es s2 :=
  .cons h (.refl s2) (list_append_nil es).symm

theorem Steps.trans0 {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Steps s1 es1 s2) (h2 : S.Steps s2 es2 s3) : S.Steps s1 (es1 ++ es2) s3 := by
  induction h1 with
  | refl _ => exact h2
  | cons hs _ he ih =>
    subst he
    exact .cons hs (ih h2) (list_append_assoc _ _ _)

theorem Steps.snoc0 {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Steps s1 es1 s2) (h2 : S.step s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h1 with
  | refl _ => exact .single h2
  | cons hs _ he ih =>
    subst he
    exact .cons hs (ih h2) (list_append_assoc _ _ _)

theorem Plus.toSteps0 {S : Sem E F Ev} {s1 s2 : S.St} {es : List Ev}
    (h : S.Plus s1 es s2) : S.Steps s1 es s2 := by
  induction h with
  | single hs => exact Steps.single0 hs
  | cons hs _ he ih => exact .cons hs ih he

theorem Plus.trans0 {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Plus s1 es1 s2) (h2 : S.Plus s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h1 with
  | single hs => exact .cons hs h2 rfl
  | cons hs _ he ih =>
    subst he
    exact .cons hs (ih h2) (list_append_assoc _ _ _)

theorem EndsWith.prepend0 {S : Sem E F Ev} {s sm s' : S.St} {es0 es1 : List Ev} {k : End E F}
    (h1 : S.Steps s es0 sm) (h2 : S.EndsWith sm es1 k s') : S.EndsWith s (es0 ++ es1) k s' := by
  cases h2 with
  | intro hs ht he =>
    subst he
    exact .intro (Steps.trans0 h1 hs) ht (list_append_assoc _ _ _).symm

end Sem

namespace SimUp

variable {E F : Iface} {Ev : Type}

theorem plus0 {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {i : sim.Idx} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev}
    (hR : sim.R i s1 s2) (hp : impl.Plus s1 es s1') :
    (∃ i' s2', spec.Plus s2 es s2' ∧ sim.R i' s1' s2') ∨
    (es = [] ∧ ∃ i', TC sim.ord i' i ∧ sim.R i' s1' s2) := by
  induction hp generalizing i s2 with
  | single hs =>
    rcases sim.step_sim i _ _ _ s2 hR hs with h | ⟨he, i', hlt, hR'⟩
    · exact .inl h
    · exact .inr ⟨he, i', .single hlt, hR'⟩
  | cons hs _ he ih =>
    subst he
    rcases sim.step_sim i _ _ _ s2 hR hs with ⟨im, s2m, hp1, hRm⟩ | ⟨he1, im, hlt1, hRm⟩
    · rcases ih hRm with ⟨i', s2', hp2, hR'⟩ | ⟨he2, i', _, hR'⟩
      · exact .inl ⟨i', s2', Sem.Plus.trans0 hp1 hp2, hR'⟩
      · subst he2
        exact .inl ⟨i', s2m, by rw [list_append_nil]; exact hp1, hR'⟩
    · subst he1
      rcases ih hRm with ⟨i', s2', hp2, hR'⟩ | ⟨he2, i', hlt2, hR'⟩
      · exact .inl ⟨i', s2', hp2, hR'⟩
      · subst he2
        exact .inr ⟨rfl, i', Relation.TransGen.tail hlt2 hlt1, hR'⟩

theorem steps0 {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {i : sim.Idx} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev}
    (hR : sim.R i s1 s2) (hs : impl.Steps s1 es s1') :
    ∃ i' s2', spec.Steps s2 es s2' ∧ sim.R i' s1' s2' := by
  induction hs generalizing i s2 with
  | refl _ => exact ⟨i, s2, .refl s2, hR⟩
  | cons hstep _ he ih =>
    subst he
    rcases sim.step_sim i _ _ _ s2 hR hstep with ⟨im, s2m, hp1, hRm⟩ | ⟨he1, im, _, hRm⟩
    · obtain ⟨i', s2', hst, hR'⟩ := ih hRm
      exact ⟨i', s2', Sem.Steps.trans0 (Sem.Plus.toSteps0 hp1) hst, hR'⟩
    · subst he1
      obtain ⟨i', s2', hst, hR'⟩ := ih hRm
      exact ⟨i', s2', hst, hR'⟩

theorem endsWith0 {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {i : sim.Idx} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev} {k : End E F}
    (hR : sim.R i s1 s2) (he : impl.EndsWith s1 es k s1') :
    ∃ s2', spec.EndsWith s2 es k s2' ∧ (∀ q, k = .call q → sim.Rc q s1' s2') := by
  cases he with
  | intro hs ht heq =>
    subst heq
    obtain ⟨i', s2m, hst, hRm⟩ := sim.steps0 hR hs
    obtain ⟨s2', hends, hrc⟩ := sim.ends_sim i' _ _ _ _ s2m hRm ht
    exact ⟨s2', Sem.EndsWith.prepend0 hst hends, hrc⟩

theorem run0 {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} {o : List (RunObs E Ev)}
    (hR : sim.R i s1 s2) (h : impl.Run s1 o) : spec.Run s2 o := by
  induction h generalizing i s2 with
  | steps hs =>
    obtain ⟨_, _, hs', _⟩ := sim.steps0 hR hs
    exact .steps hs'
  | ends he =>
    obtain ⟨_, he', _⟩ := sim.endsWith0 hR he
    exact .ends he'
  | resume he ha _ ih =>
    obtain ⟨sc2, he', hrc⟩ := sim.endsWith0 hR he
    obtain ⟨i', s2', ha', hR'⟩ := sim.after_call_sim _ _ _ _ _ (hrc _ rfl) ha
    exact .resume he' ha' (ih hR')

end SimUp

theorem natLt_acc_le : ∀ n m, m ≤ n → Acc (fun a b : Nat => a < b) m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    cases hm
    exact ⟨0, fun y hy => (Nat.not_lt_zero y hy).elim⟩
  | succ n ih =>
    intro m hm
    exact ⟨m, fun y hy => ih y (Nat.le_of_succ_le_succ (Nat.le_trans hy hm))⟩

theorem natLtWf : WellFounded (fun a b : Nat => a < b) :=
  ⟨fun n => natLt_acc_le n n (Nat.le_refl n)⟩

inductive LexOrd {α β : Type} (r : α → α → Prop) (s : β → β → Prop) :
    α × β → α × β → Prop where
  | left {a1 a2 : α} (b1 b2 : β) : r a1 a2 → LexOrd r s (a1, b1) (a2, b2)
  | right (a : α) {b1 b2 : β} : s b1 b2 → LexOrd r s (a, b1) (a, b2)

theorem LexOrd.wf {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellFounded r) (hs : WellFounded s) : WellFounded (LexOrd r s) := by
  have hacc : ∀ a b, Acc (LexOrd r s) (a, b) := by
    intro a
    induction hr.apply a with
    | intro a _ iha =>
      intro b
      induction hs.apply b with
      | intro b _ ihb =>
        refine ⟨_, fun y hy => ?_⟩
        cases hy with
        | left _ _ hlt => exact iha _ hlt _
        | right _ hlt => exact ihb _ hlt
  exact ⟨fun p => hacc p.1 p.2⟩

theorem tcWf {α : Type} {r : α → α → Prop} (h : WellFounded r) : WellFounded (TC r) := by
  refine ⟨fun a => ?_⟩
  induction h.apply a with
  | intro a _ ih =>
    refine ⟨a, fun b hb => ?_⟩
    cases hb with
    | single hba => exact ih b hba
    | tail hbc hca => exact (ih _ hca).inv hbc

def SimUp.transLex {E F : Iface} {Ev : Type} {M1 M2 M3 : Sem E F Ev}
    (h12 : SimUp M1 M2) (h23 : SimUp M2 M3) : SimUp M1 M3 where
  Idx := h23.Idx × h12.Idx
  ord := LexOrd (TC h23.ord) (TC h12.ord)
  wf := LexOrd.wf (tcWf h23.wf) (tcWf h12.wf)
  R idx s1 s3 := ∃ s2, h12.R idx.2 s1 s2 ∧ h23.R idx.1 s2 s3
  Rc q s1 s3 := ∃ s2, h12.Rc q s1 s2 ∧ h23.Rc q s2 s3
  init_sim q s1 hi := by
    obtain ⟨i12, s2, hi2, hR12⟩ := h12.init_sim q s1 hi
    obtain ⟨i23, s3, hi3, hR23⟩ := h23.init_sim q s2 hi2
    exact ⟨(i23, i12), s3, hi3, s2, hR12, hR23⟩
  step_sim idx s1 es s1' s3 hR hs := by
    obtain ⟨s2, hR12, hR23⟩ := hR
    rcases h12.step_sim idx.2 s1 es s1' s2 hR12 hs with
      ⟨i12', s2', hp2, hR12'⟩ | ⟨he, i12', hlt12, hR12'⟩
    · rcases h23.plus0 hR23 hp2 with ⟨i23', s3', hp3, hR23'⟩ | ⟨he, i23', hlt23, hR23'⟩
      · exact .inl ⟨(i23', i12'), s3', hp3, s2', hR12', hR23'⟩
      · exact .inr ⟨he, (i23', i12'), .left _ _ hlt23, s2', hR12', hR23'⟩
    · exact .inr ⟨he, (idx.1, i12'), .right _ (.single hlt12), s2, hR12', hR23⟩
  ends_sim idx s1 es k s1' s3 hR ht := by
    obtain ⟨s2, hR12, hR23⟩ := hR
    obtain ⟨s2', hends2, hrc12⟩ := h12.ends_sim idx.2 s1 es k s1' s2 hR12 ht
    obtain ⟨s3', hends3, hrc23⟩ := h23.endsWith0 hR23 hends2
    exact ⟨s3', hends3, fun q hk => ⟨s2', hrc12 q hk, hrc23 q hk⟩⟩
  after_call_sim q s1 r s1' s3 hRc ha := by
    obtain ⟨s2, hRc12, hRc23⟩ := hRc
    obtain ⟨i12, s2', ha2, hR12⟩ := h12.after_call_sim q s1 r s1' s2 hRc12 ha
    obtain ⟨i23, s3', ha3, hR23⟩ := h23.after_call_sim q s2 r s2' s3 hRc23 ha2
    exact ⟨(i23, i12), s3', ha3, s2', hR12, hR23⟩

theorem Refines.transLex {E F : Iface} {Ev : Type} {M1 M2 M3 : Sem E F Ev}
    (h12 : Refines M1 M2) (h23 : Refines M2 M3) : Refines M1 M3 :=
  ⟨h12.total, fun q ha => h12.accepts_mono q (h23.accepts_mono q ha),
    h12.sim.elim fun a => h23.sim.elim fun b => ⟨a.transLex b⟩⟩

namespace Sem

variable {E F : Iface} {Ev : Type}

def Traces (S : Sem E F Ev) (q : F.Q) (o : List (RunObs E Ev)) : Prop :=
  ∃ s, S.init q s ∧ S.Run s o

theorem Steps.to_plus {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.step s1 es1 s2) (h2 : S.Steps s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h2 generalizing s1 es1 with
  | refl =>
    rw [list_append_nil]
    exact .single h1
  | cons h2a _ he2 ih =>
    subst he2
    exact .cons h1 (ih h2a) rfl

theorem Steps.eq_or_plus {S : Sem E F Ev} {s s' : S.St} {es : List Ev}
    (h : S.Steps s es s') : (es = [] ∧ s' = s) ∨ S.Plus s es s' := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | cons h1 h2 he =>
    subst he
    exact .inr (Steps.to_plus h1 h2)

theorem RunObs.evs_append {E : Iface} {Ev : Type} (es1 es2 : List Ev) :
    RunObs.evs (E := E) (es1 ++ es2) = RunObs.evs es1 ++ RunObs.evs es2 := by
  induction es1 with
  | nil => rfl
  | cons e es1 ih => exact congrArg (RunObs.ev e :: ·) ih

theorem Run.prepend0 {S : Sem E F Ev} {s1 s2 : S.St} {es : List Ev} {o : List (RunObs E Ev)}
    (hs : S.Steps s1 es s2) (hr : S.Run s2 o) : S.Run s1 (RunObs.evs es ++ o) := by
  cases hr with
  | steps hs' =>
    rw [← RunObs.evs_append]
    exact .steps (Steps.trans0 hs hs')
  | ends he' =>
    rw [← list_append_assoc, ← RunObs.evs_append]
    exact .ends (EndsWith.prepend0 hs he')
  | resume he' ha' hr' =>
    rw [← list_append_assoc, ← RunObs.evs_append]
    exact .resume (EndsWith.prepend0 hs he') ha' hr'

end Sem

structure CrashEraseLaws {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (sim : SimUp impl spec) (Ci : CrashModel impl.St Ev) where
  D : Ci.Disk → spec.St → Prop
  Rr : Ci.Rec → spec.St → Prop
  crash_commit_vis : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → Ci.crash s1 d1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_start : ∀ d1 s2 r1, D d1 s2 → Ci.recoverStart d1 r1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ Rr r1 s2'
  recover_step : ∀ r1 s2 es r1', Rr r1 s2 → Ci.recoverStep r1 es r1' →
    ∃ s2', spec.Steps s2 es s2' ∧ Rr r1' s2'
  recover_crash_idem : ∀ r1 s2 d1, Rr r1 s2 → Ci.RecEnabled r1 → Ci.recoverCrash r1 d1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_done : ∀ r1 s2 es s1, Rr r1 s2 → Ci.recoverDone r1 es s1 →
    ∃ i s2', spec.Steps s2 es s2' ∧ sim.R i s1 s2'

def CrashEraseLaws.atomic {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {sim : SimUp impl spec} {Disk : Type}
    {crash : impl.St → Disk → Prop} {recover : Disk → List Ev → impl.St → Prop}
    (D : Disk → spec.St → Prop)
    (crash_commit_vis : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → crash s1 d1 →
      ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2')
    (recover_done : ∀ d1 s2 es s1, D d1 s2 → recover d1 es s1 →
      ∃ i s2', spec.Steps s2 es s2' ∧ sim.R i s1 s2') :
    CrashEraseLaws sim (.atomic Disk crash recover) where
  D := D
  Rr := D
  crash_commit_vis := crash_commit_vis
  recover_start d1 s2 r1 hD hs := by
    cases hs
    exact ⟨s2, .refl s2, hD⟩
  recover_step _ _ _ _ _ hs := hs.elim
  recover_crash_idem r1 s2 d1 hD _ hc := by
    cases hc
    exact ⟨s2, .refl s2, hD⟩
  recover_done := recover_done

inductive CrashEraseR {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {sim : SimUp impl spec} {Ci : CrashModel impl.St Ev}
    (laws : CrashEraseLaws sim Ci) : Crash.St impl Ci → spec.St → Prop where
  | up {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} :
      sim.R i s1 s2 → CrashEraseR laws (.up s1) s2
  | down {d1 : Ci.Disk} {s2 : spec.St} :
      laws.D d1 s2 → CrashEraseR laws (.down d1) s2
  | recovering {r1 : Ci.Rec} {s2 : spec.St} :
      laws.Rr r1 s2 → CrashEraseR laws (.recovering r1) s2

namespace CrashEraseLaws

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {sim : SimUp impl spec} {Ci : CrashModel impl.St Ev}

theorem step_sim (laws : CrashEraseLaws sim Ci) {s1 s1' : (impl.withCrash Ci).St}
    {s2 : spec.St} {es : List Ev}
    (hR : CrashEraseR laws s1 s2) (hs : (impl.withCrash Ci).step s1 es s1') :
    ∃ s2', spec.Steps s2 es s2' ∧ CrashEraseR laws s1' s2' := by
  cases hs with
  | run hstep =>
    cases hR with
    | up hR =>
      rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨_, s2', hp, hR'⟩ | ⟨he, _, _, hR'⟩
      · exact ⟨s2', Sem.Plus.toSteps0 hp, .up hR'⟩
      · subst he
        exact ⟨s2, .refl s2, .up hR'⟩
  | crash hen hc =>
    cases hR with
    | up hR =>
      obtain ⟨s2', hst, hD⟩ := laws.crash_commit_vis _ _ _ _ hR hen hc
      exact ⟨s2', hst, .down hD⟩
  | recoverStart hstart =>
    cases hR with
    | down hD =>
      obtain ⟨s2', hst, hRr⟩ := laws.recover_start _ _ _ hD hstart
      exact ⟨s2', hst, .recovering hRr⟩
  | recoverStep hstep =>
    cases hR with
    | recovering hRr =>
      obtain ⟨s2', hst, hRr'⟩ := laws.recover_step _ _ _ _ hRr hstep
      exact ⟨s2', hst, .recovering hRr'⟩
  | recoverCrash hen hc =>
    cases hR with
    | recovering hRr =>
      obtain ⟨s2', hst, hD⟩ := laws.recover_crash_idem _ _ _ hRr hen hc
      exact ⟨s2', hst, .down hD⟩
  | recoverDone hdone =>
    cases hR with
    | recovering hRr =>
      obtain ⟨_, s2', hst, hR'⟩ := laws.recover_done _ _ _ _ hRr hdone
      exact ⟨s2', hst, .up hR'⟩

theorem steps_sim (laws : CrashEraseLaws sim Ci) {s1 s1' : (impl.withCrash Ci).St}
    {s2 : spec.St} {es : List Ev}
    (hR : CrashEraseR laws s1 s2) (hs : (impl.withCrash Ci).Steps s1 es s1') :
    ∃ s2', spec.Steps s2 es s2' ∧ CrashEraseR laws s1' s2' := by
  induction hs generalizing s2 with
  | refl s => exact ⟨s2, .refl s2, hR⟩
  | cons hstep _ he ih =>
    subst he
    obtain ⟨s2m, hst1, hRm⟩ := laws.step_sim hR hstep
    obtain ⟨s2', hst2, hR'⟩ := ih hRm
    exact ⟨s2', Sem.Steps.trans0 hst1 hst2, hR'⟩

theorem endsWith_sim (laws : CrashEraseLaws sim Ci) {s1 s1' : (impl.withCrash Ci).St}
    {s2 : spec.St} {es : List Ev} {k : End E F}
    (hR : CrashEraseR laws s1 s2) (he : (impl.withCrash Ci).EndsWith s1 es k s1') :
    ∃ s2', spec.EndsWith s2 es k s2' ∧
      ∀ q, k = .call q → ∃ a', s1' = .up a' ∧ sim.Rc q a' s2' := by
  cases he with
  | intro hs ht heq =>
    subst heq
    obtain ⟨s2m, hst, hRm⟩ := laws.steps_sim hR hs
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.ret hret)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun _ hk => by cases hk⟩
    | abort hab =>
      cases hab with
      | mk hab =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.abort hab)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun _ hk => by cases hk⟩
    | call hcall =>
      cases hcall with
      | mk hcall =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, hrc⟩ := sim.ends_sim _ _ _ _ _ _ hR (.call hcall)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun q hk => by cases hk; exact ⟨_, rfl, hrc _ rfl⟩⟩

theorem run_sim (laws : CrashEraseLaws sim Ci) {s1 : (impl.withCrash Ci).St}
    {s2 : spec.St} {o : List (RunObs E Ev)}
    (hR : CrashEraseR laws s1 s2) (h : (impl.withCrash Ci).Run s1 o) : spec.Run s2 o := by
  induction h generalizing s2 with
  | steps hs =>
    obtain ⟨_, hs', _⟩ := laws.steps_sim hR hs
    exact .steps hs'
  | ends he =>
    obtain ⟨_, he', _⟩ := laws.endsWith_sim hR he
    exact .ends he'
  | resume he ha _ ih =>
    obtain ⟨sc2, he', hrc⟩ := laws.endsWith_sim hR he
    obtain ⟨ac, heq, hrc'⟩ := hrc _ rfl
    cases heq
    cases ha with
    | mk ha =>
      obtain ⟨_, s2', ha', hR'⟩ := sim.after_call_sim _ _ _ _ _ hrc' ha
      exact .resume he' ha' (ih (.up hR'))

end CrashEraseLaws

theorem CrashEraseSafety {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {sim : SimUp impl spec}
    (laws : CrashEraseLaws sim Ci) :
    ∀ q o, (impl.withCrash Ci).Traces q o → spec.Traces q o := by
  intro q o ⟨s1, hinit, hrun⟩
  obtain ⟨a, ha, rfl⟩ := hinit
  obtain ⟨_, s2, hinit2, hR⟩ := sim.init_sim q a ha
  exact ⟨s2, hinit2, laws.run_sim (.up hR) hrun⟩

theorem Sem.withCrash_traces_subset {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev} {sim : SimUp impl spec}
    (laws : CrashEraseLaws sim Ci) {q : F.Q} {s1 : (impl.withCrash Ci).St} {o : List (RunObs E Ev)}
    (hi : (impl.withCrash Ci).init q s1) (hr : (impl.withCrash Ci).Run s1 o) :
    ∃ s2, spec.init q s2 ∧ spec.Run s2 o :=
  CrashEraseSafety laws q o ⟨s1, hi, hr⟩

namespace FairCrash

variable {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev)

abbrev St : Type := Crash.St S C × Nat

inductive Step : St S C → List Ev → St S C → Prop where
  | runSilent {s s' : S.St} {f : Nat} :
      S.step s [] s' → Step (.up s, f) [] (.up s', f)
  | runObs {s s' : S.St} {e : Ev} {es : List Ev} {f f' : Nat} :
      S.step s (e :: es) s' → Step (.up s, f) (e :: es) (.up s', f')
  | crash {s : S.St} {d : C.Disk} {f : Nat} :
      S.Enabled s → C.crash s d → Step (.up s, f + 1) [] (.down d, f)
  | recoverStart {d : C.Disk} {r : C.Rec} {f : Nat} :
      C.recoverStart d r → Step (.down d, f) [] (.recovering r, f)
  | recoverStepSilent {r r' : C.Rec} {f : Nat} :
      C.recoverStep r [] r' → Step (.recovering r, f) [] (.recovering r', f)
  | recoverStepObs {r r' : C.Rec} {e : Ev} {es : List Ev} {f f' : Nat} :
      C.recoverStep r (e :: es) r' → Step (.recovering r, f) (e :: es) (.recovering r', f')
  | recoverCrash {r : C.Rec} {d : C.Disk} {f : Nat} :
      C.RecEnabled r → C.recoverCrash r d → Step (.recovering r, f + 1) [] (.down d, f)
  | recoverDoneSilent {r : C.Rec} {s : S.St} {f : Nat} :
      C.recoverDone r [] s → Step (.recovering r, f) [] (.up s, f)
  | recoverDoneObs {r : C.Rec} {e : Ev} {es : List Ev} {s : S.St} {f f' : Nat} :
      C.recoverDone r (e :: es) s → Step (.recovering r, f) (e :: es) (.up s, f')

inductive Ret (q : F.Q) : St S C → List Ev → Out (F.R q) → Prop where
  | mk {s : S.St} {f : Nat} {es : List Ev} {o : Out (F.R q)} :
      S.ret q s es o → Ret q (.up s, f) es o

inductive Abort : St S C → List Ev → UInt16 → Prop where
  | mk {s : S.St} {f : Nat} {es : List Ev} {c : UInt16} :
      S.abort s es c → Abort (.up s, f) es c

inductive Call : St S C → List Ev → E.Q → St S C → Prop where
  | mk {s sc : S.St} {f : Nat} {es : List Ev} {e : E.Q} :
      S.call s es e sc → Call (.up s, f) es e (.up sc, f)

inductive AfterCall (e : E.Q) : St S C → Out (E.R e) → St S C → Prop where
  | mk {sc s' : S.St} {f f' : Nat} {r : Out (E.R e)} :
      S.afterCall e sc r s' → AfterCall e (.up sc, f) r (.up s', f')

end FairCrash

def Sem.withFairCrash {E F : Iface} {Ev : Type} (S : Sem E F Ev) (C : CrashModel S.St Ev) :
    Sem E F Ev where
  St := FairCrash.St S C
  accepts := S.accepts
  init q s := ∃ s0 f, S.init q s0 ∧ s = (.up s0, f)
  step := FairCrash.Step S C
  ret := FairCrash.Ret S C
  abort := FairCrash.Abort S C
  call := FairCrash.Call S C
  afterCall := FairCrash.AfterCall S C

namespace FairCrash

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem step_silent_fuel_le {st st' : St S C} (h : Step S C st [] st') : st'.2 ≤ st.2 := by
  cases h with
  | runSilent _ => exact Nat.le_refl _
  | crash _ _ => exact Nat.le_succ _
  | recoverStart _ => exact Nat.le_refl _
  | recoverStepSilent _ => exact Nat.le_refl _
  | recoverCrash _ _ => exact Nat.le_succ _
  | recoverDoneSilent _ => exact Nat.le_refl _

theorem steps_silent_fuel_le {st st' : (S.withFairCrash C).St} {es : List Ev}
    (h : (S.withFairCrash C).Steps st es st') (he : es = []) : st'.2 ≤ st.2 := by
  induction h with
  | refl _ => exact Nat.le_refl _
  | @cons _ _ _ _ es1 es2 hstep _ happ ih =>
    subst he
    cases es1 with
    | nil => exact Nat.le_trans (ih happ.symm) (step_silent_fuel_le hstep)
    | cons _ _ => cases happ

theorem Step.toCrash {st st' : St S C} {es : List Ev} (h : Step S C st es st') :
    Crash.Step S C st.1 es st'.1 := by
  cases h with
  | runSilent h => exact .run h
  | runObs h => exact .run h
  | crash hen hc => exact .crash hen hc
  | recoverStart h => exact .recoverStart h
  | recoverStepSilent h => exact .recoverStep h
  | recoverStepObs h => exact .recoverStep h
  | recoverCrash hen hc => exact .recoverCrash hen hc
  | recoverDoneSilent h => exact .recoverDone h
  | recoverDoneObs h => exact .recoverDone h

theorem reach_to_withCrash {st : (S.withFairCrash C).St}
    (h : (S.withFairCrash C).Reach st) : (S.withCrash C).Reach st.1 := by
  induction h with
  | init hacc hi =>
    obtain ⟨s0, f, hs0, rfl⟩ := hi
    exact .init (S := S.withCrash C) hacc ⟨s0, hs0, rfl⟩
  | step _ hstep ih => exact .step (S := S.withCrash C) ih hstep.toCrash
  | afterCall _ hcall hafter ih =>
    cases hcall with
    | mk hc =>
      cases hafter with
      | mk ha => exact .afterCall (S := S.withCrash C) ih (Crash.Call.mk hc) (Crash.AfterCall.mk ha)

end FairCrash

namespace Sem

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev} {C : CrashModel S.St Ev}

theorem withFairCrash_total_of_withCrash (hT : (S.withCrash C).Total) :
    (S.withFairCrash C).Total where
  init_total q hacc := by
    obtain ⟨s, hs⟩ := hT.init_total q hacc
    obtain ⟨s0, hs0, rfl⟩ := hs
    exact ⟨(.up s0, 0), s0, 0, hs0, rfl⟩
  progress st hreach := by
    obtain ⟨c, f⟩ := st
    have hr := FairCrash.reach_to_withCrash hreach
    cases c with
    | up s =>
      rcases withCrash_up_enabled hT hr with ⟨es, s', hstep⟩ | ⟨es, k, s', hterm⟩
      · cases es with
        | nil => exact .inl ⟨[], (.up s', f), FairCrash.Step.runSilent hstep⟩
        | cons e es' => exact .inl ⟨e :: es', (.up s', f), FairCrash.Step.runObs hstep⟩
      · cases hterm with
        | ret hret => exact .inr ⟨es, .ret _ _, _, .ret (FairCrash.Ret.mk hret)⟩
        | abort hab => exact .inr ⟨es, .abort _, _, .abort (FairCrash.Abort.mk hab)⟩
        | call hcall => exact .inr ⟨es, .call _, _, .call (FairCrash.Call.mk hcall)⟩
    | down d =>
      rcases hT.progress (.down d) hr with ⟨es, s', hstep⟩ | ⟨_, _, _, hterm⟩
      · cases hstep with
        | recoverStart hstart =>
          exact .inl ⟨[], (.recovering _, f), FairCrash.Step.recoverStart hstart⟩
      · cases hterm with
        | ret h => cases h
        | abort h => cases h
        | call h => cases h
    | recovering r =>
      rcases withCrash_recovering_enabled hT hr with ⟨es, r', hstep⟩ | ⟨es, s, hdone⟩
      · cases es with
        | nil => exact .inl ⟨[], (.recovering r', f), FairCrash.Step.recoverStepSilent hstep⟩
        | cons e es' =>
          exact .inl ⟨e :: es', (.recovering r', f), FairCrash.Step.recoverStepObs hstep⟩
      · cases es with
        | nil => exact .inl ⟨[], (.up s, f), FairCrash.Step.recoverDoneSilent hdone⟩
        | cons e es' => exact .inl ⟨e :: es', (.up s, f), FairCrash.Step.recoverDoneObs hdone⟩
  receptive st es e stc hreach hcall r := by
    cases hcall with
    | @mk _ sc f _ _ hc =>
      obtain ⟨st', ha⟩ :=
        hT.receptive _ _ e _ (FairCrash.reach_to_withCrash hreach) (Crash.Call.mk hc) r
      cases ha with
      | mk ha => exact ⟨(.up _, f), FairCrash.AfterCall.mk (f' := f) ha⟩

theorem withFairCrash_total (hS : S.Total)
    (hstart : ∀ d, ∃ r, C.recoverStart d r) (hlive : ∀ r, C.RecEnabled r)
    (hrec : ∀ r es s, C.recoverDone r es s → S.Reach s) :
    (S.withFairCrash C).Total :=
  withFairCrash_total_of_withCrash (withCrash_total hS hstart hlive hrec)

end Sem

inductive FairPhaseIdx (α β : Type) where
  | up : α → FairPhaseIdx α β
  | recover : β → FairPhaseIdx α β
  | down : FairPhaseIdx α β

inductive FairPhaseOrd {α β : Type} (r : α → α → Prop) (s : β → β → Prop) :
    FairPhaseIdx α β → FairPhaseIdx α β → Prop where
  | up {a1 a2 : α} : r a1 a2 → FairPhaseOrd r s (.up a1) (.up a2)
  | up_recover (a : α) (b : β) : FairPhaseOrd r s (.up a) (.recover b)
  | recover {b1 b2 : β} : s b1 b2 → FairPhaseOrd r s (.recover b1) (.recover b2)
  | recover_down (b : β) : FairPhaseOrd r s (.recover b) .down

theorem FairPhaseOrd.wf {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (hr : WellFounded r) (hs : WellFounded s) : WellFounded (FairPhaseOrd r s) := by
  have hup : ∀ a, Acc (FairPhaseOrd r s) (.up a) := by
    intro a
    induction hr.apply a with
    | intro a _ ih =>
      refine ⟨_, fun y hy => ?_⟩
      cases hy with
      | up hlt => exact ih _ hlt
  have hrec : ∀ b, Acc (FairPhaseOrd r s) (.recover b) := by
    intro b
    induction hs.apply b with
    | intro b _ ih =>
      refine ⟨_, fun y hy => ?_⟩
      cases hy with
      | up_recover a _ => exact hup a
      | recover hlt => exact ih _ hlt
  have hdown : Acc (FairPhaseOrd r s) .down :=
    ⟨_, fun y hy => by cases hy with | recover_down b => exact hrec b⟩
  exact ⟨fun x => match x with | .up a => hup a | .recover b => hrec b | .down => hdown⟩

structure FairCrashEraseLaws {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (sim : SimUp impl spec) (Ci : CrashModel impl.St Ev) where
  D : Ci.Disk → spec.St → Prop
  RIdx : Type
  rord : RIdx → RIdx → Prop
  rwf : WellFounded rord
  Rr : RIdx → Ci.Rec → spec.St → Prop
  crash_commit_vis : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → Ci.crash s1 d1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_start : ∀ d1 s2 r1, D d1 s2 → Ci.recoverStart d1 r1 →
    ∃ j s2', spec.Steps s2 [] s2' ∧ Rr j r1 s2'
  recover_step : ∀ j r1 s2 es r1', Rr j r1 s2 → Ci.recoverStep r1 es r1' →
    (∃ j' s2', spec.Plus s2 es s2' ∧ Rr j' r1' s2') ∨
    (es = [] ∧ ∃ j', rord j' j ∧ Rr j' r1' s2)
  recover_crash_idem : ∀ j r1 s2 d1, Rr j r1 s2 → Ci.RecEnabled r1 → Ci.recoverCrash r1 d1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_done : ∀ j r1 s2 es s1, Rr j r1 s2 → Ci.recoverDone r1 es s1 →
    ∃ i s2', spec.Steps s2 es s2' ∧ sim.R i s1 s2'

def FairCrashEraseLaws.toCrashEraseLaws {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {sim : SimUp impl spec} {Ci : CrashModel impl.St Ev}
    (laws : FairCrashEraseLaws sim Ci) : CrashEraseLaws sim Ci where
  D := laws.D
  Rr r s2 := ∃ j, laws.Rr j r s2
  crash_commit_vis := laws.crash_commit_vis
  recover_start d1 s2 r1 hD hs := by
    obtain ⟨j, s2', hst, hRr⟩ := laws.recover_start d1 s2 r1 hD hs
    exact ⟨s2', hst, j, hRr⟩
  recover_step r1 s2 es r1' hRr hs := by
    obtain ⟨j, hRr⟩ := hRr
    rcases laws.recover_step j r1 s2 es r1' hRr hs with ⟨j', s2', hp, hRr'⟩ | ⟨he, j', _, hRr'⟩
    · exact ⟨s2', Sem.Plus.toSteps0 hp, j', hRr'⟩
    · subst he
      exact ⟨s2, .refl s2, j', hRr'⟩
  recover_crash_idem r1 s2 d1 hRr hen hc := by
    obtain ⟨j, hRr⟩ := hRr
    exact laws.recover_crash_idem j r1 s2 d1 hRr hen hc
  recover_done r1 s2 es s1 hRr hd := by
    obtain ⟨j, hRr⟩ := hRr
    exact laws.recover_done j r1 s2 es s1 hRr hd

def FairCrashEraseLaws.atomic {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {sim : SimUp impl spec} {Disk : Type}
    {crash : impl.St → Disk → Prop} {recover : Disk → List Ev → impl.St → Prop}
    (D : Disk → spec.St → Prop)
    (crash_commit_vis : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → crash s1 d1 →
      ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2')
    (recover_done : ∀ d1 s2 es s1, D d1 s2 → recover d1 es s1 →
      ∃ i s2', spec.Steps s2 es s2' ∧ sim.R i s1 s2') :
    FairCrashEraseLaws sim (.atomic Disk crash recover) where
  D := D
  RIdx := Unit
  rord := noOrd
  rwf := noOrd.wf
  Rr _ := D
  crash_commit_vis := crash_commit_vis
  recover_start d1 s2 r1 hD hs := by
    cases hs
    exact ⟨(), s2, .refl s2, hD⟩
  recover_step _ _ _ _ _ _ hs := hs.elim
  recover_crash_idem _ r1 s2 d1 hD _ hc := by
    cases hc
    exact ⟨s2, .refl s2, hD⟩
  recover_done _ := recover_done

section FairCrashSimulation

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {Ci : CrashModel impl.St Ev}

inductive FairCrashR (sim : SimUp impl spec) (laws : FairCrashEraseLaws sim Ci) :
    Nat × FairPhaseIdx sim.Idx laws.RIdx → FairCrash.St impl Ci → spec.St → Prop where
  | up {f : Nat} {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} :
      sim.R i s1 s2 → FairCrashR sim laws (f, .up i) (.up s1, f) s2
  | down {f : Nat} {d1 : Ci.Disk} {s2 : spec.St} :
      laws.D d1 s2 → FairCrashR sim laws (f, .down) (.down d1, f) s2
  | recovering {f : Nat} {j : laws.RIdx} {r1 : Ci.Rec} {s2 : spec.St} :
      laws.Rr j r1 s2 → FairCrashR sim laws (f, .recover j) (.recovering r1, f) s2

inductive FairCrashRc (sim : SimUp impl spec) (Ci : CrashModel impl.St Ev) :
    E.Q → FairCrash.St impl Ci → spec.St → Prop where
  | up {e : E.Q} {f : Nat} {s1 : impl.St} {s2 : spec.St} :
      sim.Rc e s1 s2 → FairCrashRc sim Ci e (.up s1, f) s2

def SimUp.withFairCrash (sim : SimUp impl spec) (laws : FairCrashEraseLaws sim Ci) :
    SimUp (impl.withFairCrash Ci) spec where
  Idx := Nat × FairPhaseIdx sim.Idx laws.RIdx
  ord := LexOrd (fun a b : Nat => a < b) (FairPhaseOrd sim.ord laws.rord)
  wf := LexOrd.wf natLtWf (FairPhaseOrd.wf sim.wf laws.rwf)
  R := FairCrashR sim laws
  Rc := FairCrashRc sim Ci
  init_sim q st hinit := by
    obtain ⟨s0, f, hs0, rfl⟩ := hinit
    obtain ⟨i, s2, hinit2, hR⟩ := sim.init_sim q s0 hs0
    exact ⟨(f, .up i), s2, hinit2, .up hR⟩
  step_sim idx st es st' s2 hR hs := by
    cases hs with
    | runSilent hstep =>
      cases hR with
      | up hR =>
        rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨i', s2', hp, hR'⟩ | ⟨_, i', hlt, hR'⟩
        · exact .inl ⟨(_, .up i'), s2', hp, .up hR'⟩
        · exact .inr ⟨rfl, (_, .up i'), .right _ (.up hlt), .up hR'⟩
    | runObs hstep =>
      cases hR with
      | up hR =>
        rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨i', s2', hp, hR'⟩ | ⟨he, _⟩
        · exact .inl ⟨(_, .up i'), s2', hp, .up hR'⟩
        · cases he
    | crash hen hc =>
      cases hR with
      | up hR =>
        obtain ⟨s2', hst, hD⟩ := laws.crash_commit_vis _ _ _ _ hR hen hc
        rcases hst.eq_or_plus with ⟨_, rfl⟩ | hp
        · exact .inr ⟨rfl, (_, .down), .left _ _ (Nat.lt_succ_self _), .down hD⟩
        · exact .inl ⟨(_, .down), s2', hp, .down hD⟩
    | recoverStart hstart =>
      cases hR with
      | down hD =>
        obtain ⟨j, s2', hst, hRr⟩ := laws.recover_start _ _ _ hD hstart
        rcases hst.eq_or_plus with ⟨_, rfl⟩ | hp
        · exact .inr ⟨rfl, (_, .recover j), .right _ (.recover_down j), .recovering hRr⟩
        · exact .inl ⟨(_, .recover j), s2', hp, .recovering hRr⟩
    | recoverStepSilent hstep =>
      cases hR with
      | recovering hRr =>
        rcases laws.recover_step _ _ _ _ _ hRr hstep with
          ⟨j', s2', hp, hRr'⟩ | ⟨_, j', hlt, hRr'⟩
        · exact .inl ⟨(_, .recover j'), s2', hp, .recovering hRr'⟩
        · exact .inr ⟨rfl, (_, .recover j'), .right _ (.recover hlt), .recovering hRr'⟩
    | recoverStepObs hstep =>
      cases hR with
      | recovering hRr =>
        rcases laws.recover_step _ _ _ _ _ hRr hstep with ⟨j', s2', hp, hRr'⟩ | ⟨he, _⟩
        · exact .inl ⟨(_, .recover j'), s2', hp, .recovering hRr'⟩
        · cases he
    | recoverCrash hen hc =>
      cases hR with
      | recovering hRr =>
        obtain ⟨s2', hst, hD⟩ := laws.recover_crash_idem _ _ _ _ hRr hen hc
        rcases hst.eq_or_plus with ⟨_, rfl⟩ | hp
        · exact .inr ⟨rfl, (_, .down), .left _ _ (Nat.lt_succ_self _), .down hD⟩
        · exact .inl ⟨(_, .down), s2', hp, .down hD⟩
    | recoverDoneSilent hdone =>
      cases hR with
      | recovering hRr =>
        obtain ⟨i', s2', hst, hR'⟩ := laws.recover_done _ _ _ _ _ hRr hdone
        rcases hst.eq_or_plus with ⟨_, rfl⟩ | hp
        · exact .inr ⟨rfl, (_, .up i'), .right _ (.up_recover i' _), .up hR'⟩
        · exact .inl ⟨(_, .up i'), s2', hp, .up hR'⟩
    | recoverDoneObs hdone =>
      cases hR with
      | recovering hRr =>
        obtain ⟨i', s2', hst, hR'⟩ := laws.recover_done _ _ _ _ _ hRr hdone
        rcases hst.eq_or_plus with ⟨he, _⟩ | hp
        · cases he
        · exact .inl ⟨(_, .up i'), s2', hp, .up hR'⟩
  ends_sim idx st es k st' s2 hR ht := by
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret =>
        cases hR with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.ret hret)
          exact ⟨s2', hends, fun _ hk => by cases hk⟩
    | abort hab =>
      cases hab with
      | mk hab =>
        cases hR with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.abort hab)
          exact ⟨s2', hends, fun _ hk => by cases hk⟩
    | call hcall =>
      cases hcall with
      | mk hcall =>
        cases hR with
        | up hR =>
          obtain ⟨s2', hends, hrc⟩ := sim.ends_sim _ _ _ _ _ _ hR (.call hcall)
          exact ⟨s2', hends, fun q hk => by cases hk; exact .up (hrc _ rfl)⟩
  after_call_sim q st r st' s2 hRc ha := by
    cases ha with
    | mk ha =>
      cases hRc with
      | up hRc =>
        obtain ⟨i, s2', ha2, hR⟩ := sim.after_call_sim _ _ _ _ _ hRc ha
        exact ⟨(_, .up i), s2', ha2, .up hR⟩

end FairCrashSimulation

theorem Refines.withFairCrash {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {Ci : CrashModel impl.St Ev}
    (ht : (impl.withCrash Ci).Total) (hacc : ∀ q, spec.accepts q → impl.accepts q)
    (sim : SimUp impl spec) (laws : FairCrashEraseLaws sim Ci) :
    Refines (impl.withFairCrash Ci) spec :=
  ⟨Sem.withFairCrash_total_of_withCrash ht, hacc, ⟨sim.withFairCrash laws⟩⟩

structure OpenCrashModel {E : Iface} (St Ev : Type) extends CrashModel St Ev where
  crashAfterCommit : (q : E.Q) → St → Out (E.R q) → Disk → Prop
  crashBeforeCommit : (q : E.Q) → St → Out (E.R q) → Disk → Prop

inductive OpenCrashSt (E : Iface) (St Disk Rec : Type) where
  | up : St → OpenCrashSt E St Disk Rec
  | pending : E.Q → St → OpenCrashSt E St Disk Rec
  | down : Disk → OpenCrashSt E St Disk Rec
  | recovering : Rec → OpenCrashSt E St Disk Rec

namespace OpenCrash

variable {E F : Iface} {Ev : Type} (S : Sem E F Ev) (OC : OpenCrashModel (E := E) S.St Ev)

abbrev St : Type := OpenCrashSt E S.St OC.Disk OC.Rec

inductive Step : St S OC → List Ev → St S OC → Prop where
  | run {s s' : S.St} {es : List Ev} : S.step s es s' → Step (.up s) es (.up s')
  | crash {s : S.St} {d : OC.Disk} : S.Enabled s → OC.crash s d → Step (.up s) [] (.down d)
  | recoverStart {d : OC.Disk} {r : OC.Rec} : OC.recoverStart d r → Step (.down d) [] (.recovering r)
  | recoverStep {r r' : OC.Rec} {es : List Ev} :
      OC.recoverStep r es r' → Step (.recovering r) es (.recovering r')
  | recoverCrash {r : OC.Rec} {d : OC.Disk} :
      OC.toCrashModel.RecEnabled r → OC.recoverCrash r d → Step (.recovering r) [] (.down d)
  | recoverDone {r : OC.Rec} {es : List Ev} {s : S.St} :
      OC.recoverDone r es s → Step (.recovering r) es (.up s)

inductive Ret (q : F.Q) : St S OC → List Ev → Out (F.R q) → Prop where
  | mk {s : S.St} {es : List Ev} {o : Out (F.R q)} : S.ret q s es o → Ret q (.up s) es o

inductive Abort : St S OC → List Ev → UInt16 → Prop where
  | mk {s : S.St} {es : List Ev} {c : UInt16} : S.abort s es c → Abort (.up s) es c

inductive Call : St S OC → List Ev → E.Q → St S OC → Prop where
  | mk {s sc : S.St} {es : List Ev} {e : E.Q} :
      S.call s es e sc → Call (.up s) es e (.pending e sc)

inductive AfterCall (e : E.Q) : St S OC → Out (E.R e) → St S OC → Prop where
  | normal {sc s' : S.St} {r : Out (E.R e)} :
      S.afterCall e sc r s' → AfterCall e (.pending e sc) r (.up s')
  | crashCommitted {sc : S.St} {r : Out (E.R e)} {d : OC.Disk} :
      OC.crashAfterCommit e sc r d → AfterCall e (.pending e sc) r (.down d)
  | crashUncommitted {sc : S.St} {r : Out (E.R e)} {d : OC.Disk} :
      OC.crashBeforeCommit e sc r d → AfterCall e (.pending e sc) r (.down d)

end OpenCrash

def Sem.withOpenCrash {E F : Iface} {Ev : Type} (S : Sem E F Ev)
    (OC : OpenCrashModel (E := E) S.St Ev) : Sem E F Ev where
  St := OpenCrash.St S OC
  accepts := S.accepts
  init q s := ∃ s0, S.init q s0 ∧ s = .up s0
  step := OpenCrash.Step S OC
  ret := OpenCrash.Ret S OC
  abort := OpenCrash.Abort S OC
  call := OpenCrash.Call S OC
  afterCall := OpenCrash.AfterCall S OC

inductive IdempotentObsEquiv {E : Iface} {Ev : Type} (IsIdem : E.Q → Prop) :
    List (RunObs E Ev) → List (RunObs E Ev) → Prop where
  | nil : IdempotentObsEquiv IsIdem [] []
  | cons (x : RunObs E Ev) {o1 o2 : List (RunObs E Ev)} :
      IdempotentObsEquiv IsIdem o1 o2 →
      IdempotentObsEquiv IsIdem (x :: o1) (x :: o2)
  | retry {q : E.Q} {r : Out (E.R q)} {o1 o2 : List (RunObs E Ev)} :
      IsIdem q →
      IdempotentObsEquiv IsIdem (.call q :: o1) o2 →
      IdempotentObsEquiv IsIdem (.call q :: .answer q r :: .call q :: o1) o2

namespace IdempotentObsEquiv

variable {E : Iface} {Ev : Type} {IsIdem : E.Q → Prop}

theorem refl (o : List (RunObs E Ev)) : IdempotentObsEquiv IsIdem o o := by
  induction o with
  | nil => exact .nil
  | cons x xs ih => exact .cons x ih

theorem prepend (p : List (RunObs E Ev)) {o1 o2 : List (RunObs E Ev)}
    (h : IdempotentObsEquiv IsIdem o1 o2) :
    IdempotentObsEquiv IsIdem (p ++ o1) (p ++ o2) := by
  induction p with
  | nil => exact h
  | cons x xs ih => exact .cons x ih

end IdempotentObsEquiv

structure OpenCrashCommittedLaws {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (sim : SimUp impl spec) (OC : OpenCrashModel (E := E) impl.St Ev) where
  D : OC.Disk → spec.St → Prop
  Rr : OC.Rec → spec.St → Prop
  crash_commit_vis : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → OC.crash s1 d1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_start : ∀ d1 s2 r1, D d1 s2 → OC.recoverStart d1 r1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ Rr r1 s2'
  recover_step : ∀ r1 s2 es r1', Rr r1 s2 → OC.recoverStep r1 es r1' →
    ∃ s2', spec.Steps s2 es s2' ∧ Rr r1' s2'
  recover_crash_idem : ∀ r1 s2 d1, Rr r1 s2 → OC.toCrashModel.RecEnabled r1 →
    OC.recoverCrash r1 d1 → ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_done : ∀ r1 s2 es s1, Rr r1 s2 → OC.recoverDone r1 es s1 →
    ∃ i s2', spec.Steps s2 es s2' ∧ sim.R i s1 s2'
  crash_after_commit : ∀ q sc1 sc2 r d1, sim.Rc q sc1 sc2 → OC.crashAfterCommit q sc1 r d1 →
    ∃ s2', spec.afterCall q sc2 r s2' ∧ D d1 s2'
  no_uncommitted_crash : ∀ q sc1 sc2 r d1, sim.Rc q sc1 sc2 → OC.crashBeforeCommit q sc1 r d1 → False

inductive OpenCrashCommittedR {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {sim : SimUp impl spec} {OC : OpenCrashModel (E := E) impl.St Ev}
    (laws : OpenCrashCommittedLaws sim OC) : OpenCrash.St impl OC → spec.St → Prop where
  | up {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} :
      sim.R i s1 s2 → OpenCrashCommittedR laws (.up s1) s2
  | down {d1 : OC.Disk} {s2 : spec.St} :
      laws.D d1 s2 → OpenCrashCommittedR laws (.down d1) s2
  | recovering {r1 : OC.Rec} {s2 : spec.St} :
      laws.Rr r1 s2 → OpenCrashCommittedR laws (.recovering r1) s2

namespace OpenCrashCommittedLaws

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {sim : SimUp impl spec} {OC : OpenCrashModel (E := E) impl.St Ev}

theorem step_sim (laws : OpenCrashCommittedLaws sim OC)
    {s1 s1' : (impl.withOpenCrash OC).St} {s2 : spec.St} {es : List Ev}
    (hR : OpenCrashCommittedR laws s1 s2) (hs : (impl.withOpenCrash OC).step s1 es s1') :
    ∃ s2', spec.Steps s2 es s2' ∧ OpenCrashCommittedR laws s1' s2' := by
  cases hs with
  | run hstep =>
    cases hR with
    | up hR =>
      rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨_, s2', hp, hR'⟩ | ⟨he, _, _, hR'⟩
      · exact ⟨s2', Sem.Plus.toSteps0 hp, .up hR'⟩
      · subst he
        exact ⟨s2, .refl s2, .up hR'⟩
  | crash hen hc =>
    cases hR with
    | up hR =>
      obtain ⟨s2', hst, hD⟩ := laws.crash_commit_vis _ _ _ _ hR hen hc
      exact ⟨s2', hst, .down hD⟩
  | recoverStart hstart =>
    cases hR with
    | down hD =>
      obtain ⟨s2', hst, hRr⟩ := laws.recover_start _ _ _ hD hstart
      exact ⟨s2', hst, .recovering hRr⟩
  | recoverStep hstep =>
    cases hR with
    | recovering hRr =>
      obtain ⟨s2', hst, hRr'⟩ := laws.recover_step _ _ _ _ hRr hstep
      exact ⟨s2', hst, .recovering hRr'⟩
  | recoverCrash hen hc =>
    cases hR with
    | recovering hRr =>
      obtain ⟨s2', hst, hD⟩ := laws.recover_crash_idem _ _ _ hRr hen hc
      exact ⟨s2', hst, .down hD⟩
  | recoverDone hdone =>
    cases hR with
    | recovering hRr =>
      obtain ⟨_, s2', hst, hR'⟩ := laws.recover_done _ _ _ _ hRr hdone
      exact ⟨s2', hst, .up hR'⟩

theorem steps_sim (laws : OpenCrashCommittedLaws sim OC)
    {s1 s1' : (impl.withOpenCrash OC).St} {s2 : spec.St} {es : List Ev}
    (hR : OpenCrashCommittedR laws s1 s2) (hs : (impl.withOpenCrash OC).Steps s1 es s1') :
    ∃ s2', spec.Steps s2 es s2' ∧ OpenCrashCommittedR laws s1' s2' := by
  induction hs generalizing s2 with
  | refl s => exact ⟨s2, .refl s2, hR⟩
  | cons hstep _ he ih =>
    subst he
    obtain ⟨s2m, hst1, hRm⟩ := laws.step_sim hR hstep
    obtain ⟨s2', hst2, hR'⟩ := ih hRm
    exact ⟨s2', Sem.Steps.trans0 hst1 hst2, hR'⟩

theorem endsWith_sim (laws : OpenCrashCommittedLaws sim OC)
    {s1 s1' : (impl.withOpenCrash OC).St} {s2 : spec.St} {es : List Ev} {k : End E F}
    (hR : OpenCrashCommittedR laws s1 s2) (he : (impl.withOpenCrash OC).EndsWith s1 es k s1') :
    ∃ s2', spec.EndsWith s2 es k s2' ∧
      ∀ q, k = .call q → ∃ sc1, s1' = .pending q sc1 ∧ sim.Rc q sc1 s2' := by
  cases he with
  | intro hs ht heq =>
    subst heq
    obtain ⟨s2m, hst, hRm⟩ := laws.steps_sim hR hs
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.ret hret)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun _ hk => by cases hk⟩
    | abort hab =>
      cases hab with
      | mk hab =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.abort hab)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun _ hk => by cases hk⟩
    | call hcall =>
      cases hcall with
      | mk hcall =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, hrc⟩ := sim.ends_sim _ _ _ _ _ _ hR (.call hcall)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun q hk => by cases hk; exact ⟨_, rfl, hrc _ rfl⟩⟩

theorem run_sim (laws : OpenCrashCommittedLaws sim OC)
    {s1 : (impl.withOpenCrash OC).St} {s2 : spec.St} {o : List (RunObs E Ev)}
    (hR : OpenCrashCommittedR laws s1 s2) (h : (impl.withOpenCrash OC).Run s1 o) :
    spec.Run s2 o := by
  induction h generalizing s2 with
  | steps hs =>
    obtain ⟨_, hs', _⟩ := laws.steps_sim hR hs
    exact .steps hs'
  | ends he =>
    obtain ⟨_, he', _⟩ := laws.endsWith_sim hR he
    exact .ends he'
  | resume he ha _ ih =>
    obtain ⟨sc2, he', hrc⟩ := laws.endsWith_sim hR he
    obtain ⟨sc1, heq, hrc'⟩ := hrc _ rfl
    cases heq
    cases ha with
    | normal ha =>
      obtain ⟨_, s2', ha', hR'⟩ := sim.after_call_sim _ _ _ _ _ hrc' ha
      exact .resume he' ha' (ih (.up hR'))
    | crashCommitted hc =>
      obtain ⟨s2', ha', hD⟩ := laws.crash_after_commit _ _ _ _ _ hrc' hc
      exact .resume he' ha' (ih (.down hD))
    | crashUncommitted hc =>
      exact (laws.no_uncommitted_crash _ _ _ _ _ hrc' hc).elim

end OpenCrashCommittedLaws

theorem OpenCrashCommittedSafety {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {OC : OpenCrashModel (E := E) impl.St Ev} {sim : SimUp impl spec}
    (laws : OpenCrashCommittedLaws sim OC) :
    ∀ q o, (impl.withOpenCrash OC).Traces q o → spec.Traces q o := by
  intro q o ⟨s1, hinit, hrun⟩
  obtain ⟨a, ha, rfl⟩ := hinit
  obtain ⟨_, s2, hinit2, hR⟩ := sim.init_sim q a ha
  exact ⟨s2, hinit2, laws.run_sim (.up hR) hrun⟩

structure OpenCrashIdemLaws {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (sim : SimUp impl spec) (OC : OpenCrashModel (E := E) impl.St Ev) where
  IsIdem : E.Q → Prop
  D : OC.Disk → spec.St → Prop
  Rr : OC.Rec → spec.St → Prop
  crash_commit_vis : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → OC.crash s1 d1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_start : ∀ d1 s2 r1, D d1 s2 → OC.recoverStart d1 r1 →
    ∃ s2', spec.Steps s2 [] s2' ∧ Rr r1 s2'
  recover_step : ∀ r1 s2 es r1', Rr r1 s2 → OC.recoverStep r1 es r1' →
    ∃ s2', spec.Steps s2 es s2' ∧ Rr r1' s2'
  recover_crash_idem : ∀ r1 s2 d1, Rr r1 s2 → OC.toCrashModel.RecEnabled r1 →
    OC.recoverCrash r1 d1 → ∃ s2', spec.Steps s2 [] s2' ∧ D d1 s2'
  recover_done : ∀ r1 s2 es s1, Rr r1 s2 → OC.recoverDone r1 es s1 →
    ∃ i s2', spec.Steps s2 es s2' ∧ sim.R i s1 s2'
  crash_after_commit : ∀ q sc1 sc2 r d1, sim.Rc q sc1 sc2 → OC.crashAfterCommit q sc1 r d1 →
    ∃ s2', spec.afterCall q sc2 r s2' ∧ D d1 s2'
  DPending : E.Q → OC.Disk → spec.St → Prop
  RrPending : E.Q → OC.Rec → spec.St → Prop
  UpPending : E.Q → impl.St → spec.St → Prop
  crash_before_commit : ∀ q sc1 sc2 r d1, sim.Rc q sc1 sc2 → OC.crashBeforeCommit q sc1 r d1 →
    IsIdem q ∧ (∃ s2', spec.afterCall q sc2 r s2') ∧ DPending q d1 sc2
  pending_recover_start : ∀ q d1 r1 sc2, DPending q d1 sc2 → OC.recoverStart d1 r1 →
    RrPending q r1 sc2
  pending_recover_step : ∀ q r1 es r1' sc2, RrPending q r1 sc2 → OC.recoverStep r1 es r1' →
    es = [] ∧ RrPending q r1' sc2
  pending_recover_crash : ∀ q r1 d1 sc2, RrPending q r1 sc2 → OC.toCrashModel.RecEnabled r1 →
    OC.recoverCrash r1 d1 → DPending q d1 sc2
  pending_recover_done : ∀ q r1 es s1 sc2, RrPending q r1 sc2 → OC.recoverDone r1 es s1 →
    es = [] ∧ UpPending q s1 sc2
  pending_up_step : ∀ q s1 es s1' sc2, UpPending q s1 sc2 → impl.step s1 es s1' →
    es = [] ∧ UpPending q s1' sc2
  pending_up_crash : ∀ q s1 d1 sc2, UpPending q s1 sc2 → impl.Enabled s1 → OC.crash s1 d1 →
    DPending q d1 sc2
  pending_up_no_ret : ∀ q s1 qf es (o : Out (F.R qf)) sc2,
    UpPending q s1 sc2 → impl.ret qf s1 es o → False
  pending_up_no_abort : ∀ q s1 es c sc2, UpPending q s1 sc2 → impl.abort s1 es c → False
  pending_up_call : ∀ q s1 es q' sc1' sc2, UpPending q s1 sc2 → impl.call s1 es q' sc1' →
    es = [] ∧ q' = q ∧ sim.Rc q sc1' sc2

inductive OpenCrashIdemR {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {sim : SimUp impl spec} {OC : OpenCrashModel (E := E) impl.St Ev}
    (laws : OpenCrashIdemLaws sim OC) : OpenCrash.St impl OC → spec.St → Prop where
  | up {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} :
      sim.R i s1 s2 → OpenCrashIdemR laws (.up s1) s2
  | down {d1 : OC.Disk} {s2 : spec.St} :
      laws.D d1 s2 → OpenCrashIdemR laws (.down d1) s2
  | recovering {r1 : OC.Rec} {s2 : spec.St} :
      laws.Rr r1 s2 → OpenCrashIdemR laws (.recovering r1) s2

inductive OpenCrashPendingR {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {sim : SimUp impl spec} {OC : OpenCrashModel (E := E) impl.St Ev}
    (laws : OpenCrashIdemLaws sim OC) (q : E.Q) : OpenCrash.St impl OC → spec.St → Prop where
  | up {s1 : impl.St} {sc2 : spec.St} :
      laws.UpPending q s1 sc2 → OpenCrashPendingR laws q (.up s1) sc2
  | down {d1 : OC.Disk} {sc2 : spec.St} :
      laws.DPending q d1 sc2 → OpenCrashPendingR laws q (.down d1) sc2
  | recovering {r1 : OC.Rec} {sc2 : spec.St} :
      laws.RrPending q r1 sc2 → OpenCrashPendingR laws q (.recovering r1) sc2

namespace OpenCrashIdemLaws

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {sim : SimUp impl spec} {OC : OpenCrashModel (E := E) impl.St Ev}

theorem step_sim (laws : OpenCrashIdemLaws sim OC)
    {s1 s1' : (impl.withOpenCrash OC).St} {s2 : spec.St} {es : List Ev}
    (hR : OpenCrashIdemR laws s1 s2) (hs : (impl.withOpenCrash OC).step s1 es s1') :
    ∃ s2', spec.Steps s2 es s2' ∧ OpenCrashIdemR laws s1' s2' := by
  cases hs with
  | run hstep =>
    cases hR with
    | up hR =>
      rcases sim.step_sim _ _ _ _ _ hR hstep with ⟨_, s2', hp, hR'⟩ | ⟨he, _, _, hR'⟩
      · exact ⟨s2', Sem.Plus.toSteps0 hp, .up hR'⟩
      · subst he
        exact ⟨s2, .refl s2, .up hR'⟩
  | crash hen hc =>
    cases hR with
    | up hR =>
      obtain ⟨s2', hst, hD⟩ := laws.crash_commit_vis _ _ _ _ hR hen hc
      exact ⟨s2', hst, .down hD⟩
  | recoverStart hstart =>
    cases hR with
    | down hD =>
      obtain ⟨s2', hst, hRr⟩ := laws.recover_start _ _ _ hD hstart
      exact ⟨s2', hst, .recovering hRr⟩
  | recoverStep hstep =>
    cases hR with
    | recovering hRr =>
      obtain ⟨s2', hst, hRr'⟩ := laws.recover_step _ _ _ _ hRr hstep
      exact ⟨s2', hst, .recovering hRr'⟩
  | recoverCrash hen hc =>
    cases hR with
    | recovering hRr =>
      obtain ⟨s2', hst, hD⟩ := laws.recover_crash_idem _ _ _ hRr hen hc
      exact ⟨s2', hst, .down hD⟩
  | recoverDone hdone =>
    cases hR with
    | recovering hRr =>
      obtain ⟨_, s2', hst, hR'⟩ := laws.recover_done _ _ _ _ hRr hdone
      exact ⟨s2', hst, .up hR'⟩

theorem steps_sim (laws : OpenCrashIdemLaws sim OC)
    {s1 s1' : (impl.withOpenCrash OC).St} {s2 : spec.St} {es : List Ev}
    (hR : OpenCrashIdemR laws s1 s2) (hs : (impl.withOpenCrash OC).Steps s1 es s1') :
    ∃ s2', spec.Steps s2 es s2' ∧ OpenCrashIdemR laws s1' s2' := by
  induction hs generalizing s2 with
  | refl s => exact ⟨s2, .refl s2, hR⟩
  | cons hstep _ he ih =>
    subst he
    obtain ⟨s2m, hst1, hRm⟩ := laws.step_sim hR hstep
    obtain ⟨s2', hst2, hR'⟩ := ih hRm
    exact ⟨s2', Sem.Steps.trans0 hst1 hst2, hR'⟩

theorem endsWith_sim (laws : OpenCrashIdemLaws sim OC)
    {s1 s1' : (impl.withOpenCrash OC).St} {s2 : spec.St} {es : List Ev} {k : End E F}
    (hR : OpenCrashIdemR laws s1 s2) (he : (impl.withOpenCrash OC).EndsWith s1 es k s1') :
    ∃ s2', spec.EndsWith s2 es k s2' ∧
      ∀ q, k = .call q → ∃ sc1, s1' = .pending q sc1 ∧ sim.Rc q sc1 s2' := by
  cases he with
  | intro hs ht heq =>
    subst heq
    obtain ⟨s2m, hst, hRm⟩ := laws.steps_sim hR hs
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.ret hret)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun _ hk => by cases hk⟩
    | abort hab =>
      cases hab with
      | mk hab =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR (.abort hab)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun _ hk => by cases hk⟩
    | call hcall =>
      cases hcall with
      | mk hcall =>
        cases hRm with
        | up hR =>
          obtain ⟨s2', hends, hrc⟩ := sim.ends_sim _ _ _ _ _ _ hR (.call hcall)
          exact ⟨s2', Sem.EndsWith.prepend0 hst hends, fun q hk => by cases hk; exact ⟨_, rfl, hrc _ rfl⟩⟩

theorem pending_step (laws : OpenCrashIdemLaws sim OC) {q : E.Q}
    {s1 s1' : (impl.withOpenCrash OC).St} {sc2 : spec.St} {es : List Ev}
    (hP : OpenCrashPendingR laws q s1 sc2) (hs : (impl.withOpenCrash OC).step s1 es s1') :
    es = [] ∧ OpenCrashPendingR laws q s1' sc2 := by
  cases hs with
  | run hstep =>
    cases hP with
    | up hP =>
      obtain ⟨he, hP'⟩ := laws.pending_up_step _ _ _ _ _ hP hstep
      exact ⟨he, .up hP'⟩
  | crash hen hc =>
    cases hP with
    | up hP => exact ⟨rfl, .down (laws.pending_up_crash _ _ _ _ hP hen hc)⟩
  | recoverStart hstart =>
    cases hP with
    | down hP => exact ⟨rfl, .recovering (laws.pending_recover_start _ _ _ _ hP hstart)⟩
  | recoverStep hstep =>
    cases hP with
    | recovering hP =>
      obtain ⟨he, hP'⟩ := laws.pending_recover_step _ _ _ _ _ hP hstep
      exact ⟨he, .recovering hP'⟩
  | recoverCrash hen hc =>
    cases hP with
    | recovering hP => exact ⟨rfl, .down (laws.pending_recover_crash _ _ _ _ hP hen hc)⟩
  | recoverDone hdone =>
    cases hP with
    | recovering hP =>
      obtain ⟨he, hP'⟩ := laws.pending_recover_done _ _ _ _ _ hP hdone
      exact ⟨he, .up hP'⟩

theorem pending_steps (laws : OpenCrashIdemLaws sim OC) {q : E.Q}
    {s1 s1' : (impl.withOpenCrash OC).St} {sc2 : spec.St} {es : List Ev}
    (hP : OpenCrashPendingR laws q s1 sc2) (hs : (impl.withOpenCrash OC).Steps s1 es s1') :
    es = [] ∧ OpenCrashPendingR laws q s1' sc2 := by
  induction hs with
  | refl _ => exact ⟨rfl, hP⟩
  | cons hstep _ he ih =>
    obtain ⟨he1, hPm⟩ := laws.pending_step hP hstep
    obtain ⟨he2, hP'⟩ := ih hPm
    subst he he1 he2
    exact ⟨rfl, hP'⟩

theorem pending_endsWith (laws : OpenCrashIdemLaws sim OC) {q : E.Q}
    {s1 s1' : (impl.withOpenCrash OC).St} {sc2 : spec.St} {es : List Ev} {k : End E F}
    (hP : OpenCrashPendingR laws q s1 sc2) (he : (impl.withOpenCrash OC).EndsWith s1 es k s1') :
    es = [] ∧ k = .call q ∧ ∃ sc1', s1' = .pending q sc1' ∧ sim.Rc q sc1' sc2 := by
  cases he with
  | intro hs ht heq =>
    obtain ⟨he1, hPm⟩ := laws.pending_steps hP hs
    cases ht with
    | ret hret =>
      cases hret with
      | mk hret =>
        cases hPm with
        | up hP => exact (laws.pending_up_no_ret _ _ _ _ _ _ hP hret).elim
    | abort hab =>
      cases hab with
      | mk hab =>
        cases hPm with
        | up hP => exact (laws.pending_up_no_abort _ _ _ _ _ hP hab).elim
    | call hcall =>
      cases hcall with
      | mk hcall =>
        cases hPm with
        | up hP =>
          obtain ⟨he2, hq, hrc⟩ := laws.pending_up_call _ _ _ _ _ _ hP hcall
          subst heq he1 he2 hq
          exact ⟨rfl, rfl, _, rfl, hrc⟩

theorem run_sim_both (laws : OpenCrashIdemLaws sim OC)
    {s1 : (impl.withOpenCrash OC).St} {o : List (RunObs E Ev)}
    (h : (impl.withOpenCrash OC).Run s1 o) :
    (∀ {s2 : spec.St}, OpenCrashIdemR laws s1 s2 →
      ∃ o2, spec.Run s2 o2 ∧ IdempotentObsEquiv laws.IsIdem o o2) ∧
    (∀ {s2 sc2 : spec.St} {es : List Ev} {q : E.Q} {r : Out (E.R q)},
      spec.EndsWith s2 es (.call q) sc2 →
      laws.IsIdem q →
      (∃ s2', spec.afterCall q sc2 r s2') →
      OpenCrashPendingR laws q s1 sc2 →
      ∃ o2, spec.Run s2 (RunObs.evs es ++ o2) ∧
        IdempotentObsEquiv laws.IsIdem (.call q :: .answer q r :: o) o2) := by
  induction h with
  | steps hs =>
    refine ⟨?_, ?_⟩
    · intro s2 hR
      obtain ⟨_, hs', _⟩ := laws.steps_sim hR hs
      exact ⟨RunObs.evs _, .steps hs', IdempotentObsEquiv.refl _⟩
    · intro s2 sc2 es q r he_spec _ hrecv hP
      obtain ⟨he0, _⟩ := laws.pending_steps hP hs
      subst he0
      obtain ⟨s2', ha'⟩ := hrecv
      exact ⟨[.call q, .answer q r],
        .resume he_spec ha' (.steps (.refl s2')),
        IdempotentObsEquiv.refl _⟩
  | @ends _ _ _ k he =>
    refine ⟨?_, ?_⟩
    · intro s2 hR
      obtain ⟨_, he', _⟩ := laws.endsWith_sim hR he
      exact ⟨RunObs.evs _ ++ [k.obs], .ends he', IdempotentObsEquiv.refl _⟩
    · intro s2 sc2 es q r he_spec hIdem _ hP
      obtain ⟨he0, hk, _, _, _⟩ := laws.pending_endsWith hP he
      subst he0 hk
      exact ⟨[.call q], .ends he_spec, .retry hIdem (.cons (.call q) .nil)⟩
  | @resume st stc st' es_i q_i r_i o_i he ha hr ih =>
    refine ⟨?_, ?_⟩
    · intro s2 hR
      obtain ⟨sc2, he_spec, hrc⟩ := laws.endsWith_sim hR he
      obtain ⟨sc1, heq, hrc'⟩ := hrc _ rfl
      cases heq
      cases ha with
      | normal ha =>
        obtain ⟨_, s2', ha_spec, hR'⟩ := sim.after_call_sim _ _ _ _ _ hrc' ha
        obtain ⟨o2', hr2', heq'⟩ := ih.1 (.up hR')
        exact ⟨RunObs.evs es_i ++ .call q_i :: .answer q_i r_i :: o2',
          .resume he_spec ha_spec hr2',
          IdempotentObsEquiv.prepend (RunObs.evs es_i) (.cons _ (.cons _ heq'))⟩
      | crashCommitted hc =>
        obtain ⟨s2', ha_spec, hD⟩ := laws.crash_after_commit _ _ _ _ _ hrc' hc
        obtain ⟨o2', hr2', heq'⟩ := ih.1 (.down hD)
        exact ⟨RunObs.evs es_i ++ .call q_i :: .answer q_i r_i :: o2',
          .resume he_spec ha_spec hr2',
          IdempotentObsEquiv.prepend (RunObs.evs es_i) (.cons _ (.cons _ heq'))⟩
      | crashUncommitted hc =>
        obtain ⟨hIdem, hrecv, hDP⟩ := laws.crash_before_commit _ _ _ _ _ hrc' hc
        obtain ⟨o2, hr2, heq⟩ := ih.2 he_spec hIdem hrecv (.down hDP)
        exact ⟨RunObs.evs es_i ++ o2, hr2, IdempotentObsEquiv.prepend (RunObs.evs es_i) heq⟩
    · intro s2 sc2 es_o q_o r_o he_spec hIdem _ hP
      obtain ⟨he0, hkq, sc1, hstc, hrc'⟩ := laws.pending_endsWith hP he
      cases hkq
      subst he0 hstc
      cases ha with
      | normal ha =>
        obtain ⟨_, s2', ha_spec, hR'⟩ := sim.after_call_sim _ _ _ _ _ hrc' ha
        obtain ⟨o2', hr2', heq'⟩ := ih.1 (.up hR')
        exact ⟨.call _ :: .answer _ r_i :: o2',
          .resume he_spec ha_spec hr2',
          .retry hIdem (.cons _ (.cons _ heq'))⟩
      | crashCommitted hc =>
        obtain ⟨s2', ha_spec, hD⟩ := laws.crash_after_commit _ _ _ _ _ hrc' hc
        obtain ⟨o2', hr2', heq'⟩ := ih.1 (.down hD)
        exact ⟨.call _ :: .answer _ r_i :: o2',
          .resume he_spec ha_spec hr2',
          .retry hIdem (.cons _ (.cons _ heq'))⟩
      | crashUncommitted hc =>
        obtain ⟨hIdem2, hrecv2, hDP2⟩ := laws.crash_before_commit _ _ _ _ _ hrc' hc
        obtain ⟨o2, hr2, heq⟩ := ih.2 he_spec hIdem2 hrecv2 (.down hDP2)
        exact ⟨o2, hr2, .retry hIdem heq⟩

theorem run_sim (laws : OpenCrashIdemLaws sim OC)
    {s1 : (impl.withOpenCrash OC).St} {s2 : spec.St} {o : List (RunObs E Ev)}
    (hR : OpenCrashIdemR laws s1 s2) (h : (impl.withOpenCrash OC).Run s1 o) :
    ∃ o2, spec.Run s2 o2 ∧ IdempotentObsEquiv laws.IsIdem o o2 :=
  (laws.run_sim_both h).1 hR

end OpenCrashIdemLaws

theorem OpenCrashIdempotentSafety {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    {OC : OpenCrashModel (E := E) impl.St Ev} {sim : SimUp impl spec}
    (laws : OpenCrashIdemLaws sim OC) :
    ∀ q o1, (impl.withOpenCrash OC).Traces q o1 →
      ∃ o2, spec.Traces q o2 ∧ IdempotentObsEquiv laws.IsIdem o1 o2 := by
  intro q o1 ⟨s1, hinit, hrun⟩
  obtain ⟨a, ha, rfl⟩ := hinit
  obtain ⟨_, s2, hinit2, hR⟩ := sim.init_sim q a ha
  obtain ⟨o2, hr2, heq⟩ := laws.run_sim (.up hR) hrun
  exact ⟨o2, ⟨s2, hinit2, hr2⟩, heq⟩

inductive ListOrd {α : Type} (r : α → α → Prop) : List α → List α → Prop where
  | head {a' a : α} {xs : List α} : r a' a → ListOrd r (a' :: xs) (a :: xs)
  | tail {a : α} {xs' xs : List α} : ListOrd r xs' xs → ListOrd r (a :: xs') (a :: xs)
  | dropHead (a : α) (xs : List α) : ListOrd r xs (a :: xs)

theorem ListOrd.wf {α : Type} {r : α → α → Prop} (hr : WellFounded r) :
    WellFounded (ListOrd r) := by
  have hnil : Acc (ListOrd r) [] := ⟨[], fun _ h => by cases h⟩
  have hcons : ∀ xs, Acc (ListOrd r) xs → ∀ a, Acc (ListOrd r) (a :: xs) := by
    intro xs hxs
    induction hxs with
    | intro xs hxs_acc ih_xs =>
      intro a
      induction hr.apply a with
      | intro a _ ih_a =>
        refine ⟨_, fun y hy => ?_⟩
        cases hy with
        | head hlt => exact ih_a _ hlt
        | tail hlt => exact ih_xs _ hlt a
        | dropHead => exact ⟨xs, hxs_acc⟩
  have hall : ∀ l, Acc (ListOrd r) l := by
    intro l
    induction l with
    | nil => exact hnil
    | cons a xs ih => exact hcons xs ih a
  exact ⟨hall⟩

def PoolIface (Id : Type) (F : Iface) : Iface :=
  ⟨List (Id × F.Q), fun _ => Unit⟩

inductive PoolSlot (St : Type) where
  | active (s : St)
  | done

structure PoolEntry (Id : Type) (F : Iface) (St : Type) where
  id : Id
  q : F.Q
  slot : PoolSlot St

abbrev PoolCrashSt (Id : Type) (F : Iface) (St Disk Rec : Type) : Type :=
  List (PoolEntry Id F (CrashSt St Disk Rec))

namespace Pool

variable {Id : Type} {F : Iface} {Ev : Type}

theorem map_pair_append (id : Id) (es1 es2 : List Ev) :
    (es1 ++ es2).map (fun e => (id, e)) = es1.map (fun e => (id, e)) ++ es2.map (fun e => (id, e)) := by
  induction es1 with
  | nil => rfl
  | cons e es1 ih => exact congrArg ((id, e) :: ·) ih

inductive Accepts (Id : Type) (S : Sem Iface.empty F Ev) : List (Id × F.Q) → Prop where
  | nil : Accepts Id S []
  | cons {id : Id} {q : F.Q} {qs : List (Id × F.Q)} :
      S.accepts q → Accepts Id S qs → Accepts Id S ((id, q) :: qs)

inductive Init (Id : Type) (S : Sem Iface.empty F Ev) :
    List (Id × F.Q) → List (PoolEntry Id F S.St) → Prop where
  | nil : Init Id S [] []
  | cons {id : Id} {q : F.Q} {s : S.St} {qs : List (Id × F.Q)}
      {rest : List (PoolEntry Id F S.St)} :
      S.init q s → Init Id S qs rest →
      Init Id S ((id, q) :: qs) (⟨id, q, .active s⟩ :: rest)

inductive AllDone {Id : Type} {F : Iface} {St : Type} :
    List (PoolEntry Id F St) → Prop where
  | nil : AllDone []
  | cons {id : Id} {q : F.Q} {rest : List (PoolEntry Id F St)} :
      AllDone rest → AllDone (⟨id, q, .done⟩ :: rest)

inductive Step (Id : Type) (S : Sem Iface.empty F Ev) :
    List (PoolEntry Id F S.St) → List (Id × Ev) → List (PoolEntry Id F S.St) → Prop where
  | headStep {id : Id} {q : F.Q} {s s' : S.St} {es : List Ev}
      {rest : List (PoolEntry Id F S.St)} :
      S.step s es s' →
      Step Id S (⟨id, q, .active s⟩ :: rest) (es.map (fun e => (id, e))) (⟨id, q, .active s'⟩ :: rest)
  | headRet {id : Id} {q : F.Q} {s : S.St} {es : List Ev} {o : Out (F.R q)}
      {rest : List (PoolEntry Id F S.St)} :
      S.ret q s es o →
      Step Id S (⟨id, q, .active s⟩ :: rest) (es.map (fun e => (id, e))) (⟨id, q, .done⟩ :: rest)
  | tail {e : PoolEntry Id F S.St} {p p' : List (PoolEntry Id F S.St)} {evs : List (Id × Ev)} :
      Step Id S p evs p' → Step Id S (e :: p) evs (e :: p')

inductive Ret (Id : Type) (S : Sem Iface.empty F Ev) (qs : List (Id × F.Q)) :
    List (PoolEntry Id F S.St) → List (Id × Ev) → Out Unit → Prop where
  | mk {p : List (PoolEntry Id F S.St)} : AllDone p → Ret Id S qs p [] (.ok ())

inductive Abort (Id : Type) (S : Sem Iface.empty F Ev) :
    List (PoolEntry Id F S.St) → List (Id × Ev) → UInt16 → Prop where
  | head {id : Id} {q : F.Q} {s : S.St} {es : List Ev} {c : UInt16}
      {rest : List (PoolEntry Id F S.St)} :
      S.abort s es c → Abort Id S (⟨id, q, .active s⟩ :: rest) (es.map (fun e => (id, e))) c
  | tail {e : PoolEntry Id F S.St} {p : List (PoolEntry Id F S.St)}
      {evs : List (Id × Ev)} {c : UInt16} :
      Abort Id S p evs c → Abort Id S (e :: p) evs c

end Pool

def PoolSem (Id : Type) {F : Iface} {Ev : Type} (S : Sem Iface.empty F Ev) :
    Sem Iface.empty (PoolIface Id F) (Id × Ev) where
  St := List (PoolEntry Id F S.St)
  accepts := Pool.Accepts Id S
  init := Pool.Init Id S
  step := Pool.Step Id S
  ret := Pool.Ret Id S
  abort := Pool.Abort Id S
  call _ _ _ _ := False
  afterCall q := q.elim

namespace Pool

variable {Id : Type} {F : Iface} {Ev : Type}

theorem steps_head {S : Sem Iface.empty F Ev} {id : Id} {q : F.Q} {s s' : S.St}
    {es : List Ev} {rest : List (PoolEntry Id F S.St)} (hs : S.Steps s es s') :
    (PoolSem Id S).Steps (⟨id, q, .active s⟩ :: rest) (es.map (fun e => (id, e)))
      (⟨id, q, .active s'⟩ :: rest) := by
  induction hs with
  | refl _ => exact .refl _
  | cons h1 _ he ih =>
    subst he
    exact .cons (S := PoolSem Id S) (Step.headStep h1) ih (map_pair_append id _ _)

theorem plus_head {S : Sem Iface.empty F Ev} {id : Id} {q : F.Q} {s s' : S.St}
    {es : List Ev} {rest : List (PoolEntry Id F S.St)} (hp : S.Plus s es s') :
    (PoolSem Id S).Plus (⟨id, q, .active s⟩ :: rest) (es.map (fun e => (id, e)))
      (⟨id, q, .active s'⟩ :: rest) := by
  induction hp with
  | single h1 => exact .single (S := PoolSem Id S) (Step.headStep h1)
  | cons h1 _ he ih =>
    subst he
    exact .cons (S := PoolSem Id S) (Step.headStep h1) ih (map_pair_append id _ _)

theorem steps_tail {S : Sem Iface.empty F Ev} {e : PoolEntry Id F S.St}
    {p p' : (PoolSem Id S).St} {evs : List (Id × Ev)}
    (hs : (PoolSem Id S).Steps p evs p') :
    (PoolSem Id S).Steps (e :: p) evs (e :: p') := by
  induction hs with
  | refl _ => exact .refl _
  | cons h1 _ he ih => exact .cons (S := PoolSem Id S) (Step.tail h1) ih he

theorem plus_tail {S : Sem Iface.empty F Ev} {e : PoolEntry Id F S.St}
    {p p' : (PoolSem Id S).St} {evs : List (Id × Ev)}
    (hp : (PoolSem Id S).Plus p evs p') :
    (PoolSem Id S).Plus (e :: p) evs (e :: p') := by
  induction hp with
  | single h1 => exact .single (S := PoolSem Id S) (Step.tail h1)
  | cons h1 _ he ih => exact .cons (S := PoolSem Id S) (Step.tail h1) ih he

inductive AllReach (S : Sem Iface.empty F Ev) : List (PoolEntry Id F S.St) → Prop where
  | nil : AllReach S []
  | active {id : Id} {q : F.Q} {s : S.St} {rest : List (PoolEntry Id F S.St)} :
      S.ReachFrom q s → AllReach S rest → AllReach S (⟨id, q, .active s⟩ :: rest)
  | done {id : Id} {q : F.Q} {rest : List (PoolEntry Id F S.St)} :
      AllReach S rest → AllReach S (⟨id, q, .done⟩ :: rest)

theorem init_allReach {S : Sem Iface.empty F Ev} {qs : List (Id × F.Q)}
    {p : List (PoolEntry Id F S.St)} (ha : Accepts Id S qs) (hi : Init Id S qs p) :
    AllReach S p := by
  induction hi with
  | nil => exact .nil
  | cons hinit _ ih =>
    cases ha with
    | cons hacc harest => exact .active (.init hacc hinit) (ih harest)

theorem step_allReach {S : Sem Iface.empty F Ev} {p p' : List (PoolEntry Id F S.St)}
    {evs : List (Id × Ev)} (hr : AllReach S p) (hs : Step Id S p evs p') : AllReach S p' := by
  induction hs with
  | headStep hstep =>
    cases hr with
    | active hrf hrest => exact .active (.step hrf hstep) hrest
  | headRet _ =>
    cases hr with
    | active _ hrest => exact .done hrest
  | tail _ ih =>
    cases hr with
    | active hrf hrest => exact .active hrf (ih hrest)
    | done hrest => exact .done (ih hrest)

theorem reach_allReach {S : Sem Iface.empty F Ev} {p : (PoolSem Id S).St}
    (h : (PoolSem Id S).Reach p) : AllReach S p := by
  induction h with
  | init ha hi => exact init_allReach ha hi
  | step _ hs ih => exact step_allReach ih hs
  | afterCall _ hc _ _ => exact hc.elim

theorem init_total {S : Sem Iface.empty F Ev} (hS : S.Total)
    {qs : List (Id × F.Q)} (ha : Accepts Id S qs) :
    ∃ p, Init Id S qs p := by
  induction ha with
  | nil => exact ⟨[], .nil⟩
  | cons hacc _ ih =>
    obtain ⟨s, hs⟩ := hS.init_total _ hacc
    obtain ⟨p, hp⟩ := ih
    exact ⟨_, .cons hs hp⟩

theorem progress_of_allReach {S : Sem Iface.empty F Ev} (hS : S.Total)
    (hpin : ∀ q s q' es (o : Out (F.R q')), S.ReachFrom q s → S.ret q' s es o →
      ∃ es' o', S.ret q s es' o')
    {p : List (PoolEntry Id F S.St)} (hr : AllReach S p) :
    (PoolSem Id S).Enabled p := by
  induction hr with
  | nil => exact .inr ⟨[], .ret [] (.ok ()), [], .ret (Ret.mk AllDone.nil)⟩
  | @active id q s rest hrf _ _ =>
    rcases hS.progress s hrf.reach with ⟨es, s', hstep⟩ | ⟨es, k, s', hterm⟩
    · exact .inl ⟨es.map (fun e => (id, e)), ⟨id, q, .active s'⟩ :: rest, Step.headStep hstep⟩
    · cases hterm with
      | ret hret =>
        obtain ⟨es', o', hret'⟩ := hpin _ _ _ _ _ hrf hret
        exact .inl ⟨es'.map (fun e => (id, e)), ⟨id, q, .done⟩ :: rest, Step.headRet hret'⟩
      | abort hab =>
        exact .inr ⟨es.map (fun e => (id, e)), .abort _, _, .abort (Abort.head hab)⟩
      | call _ => rename_i qe _; exact qe.elim
  | @done id q rest _ ih =>
    rcases ih with ⟨evs, rest', hstep⟩ | ⟨evs, k, rest', hterm⟩
    · exact .inl ⟨evs, ⟨id, q, .done⟩ :: rest', Step.tail hstep⟩
    · cases hterm with
      | ret hret =>
        cases hret with
        | mk hdone =>
          exact .inr ⟨[], .ret [] (.ok ()), _, .ret (Ret.mk (AllDone.cons hdone))⟩
      | abort hab =>
        exact .inr ⟨evs, .abort _, _, .abort (Abort.tail hab)⟩
      | call _ => rename_i qe _; exact qe.elim

theorem total {S : Sem Iface.empty F Ev} (hS : S.Total)
    (hpin : ∀ q s q' es (o : Out (F.R q')), S.ReachFrom q s → S.ret q' s es o →
      ∃ es' o', S.ret q s es' o') :
    (PoolSem Id S).Total where
  init_total _ ha := init_total hS ha
  progress _ hr := progress_of_allReach hS hpin (reach_allReach hr)
  receptive _ _ q := q.elim

inductive PoolR {impl spec : Sem Iface.empty F Ev} (sim : SimUp impl spec) :
    List (Option sim.Idx) → List (PoolEntry Id F impl.St) → List (PoolEntry Id F spec.St) → Prop where
  | nil : PoolR sim [] [] []
  | active {id : Id} {q : F.Q} {i : sim.Idx} {s1 : impl.St} {s2 : spec.St}
      {is : List (Option sim.Idx)} {p1 : List (PoolEntry Id F impl.St)}
      {p2 : List (PoolEntry Id F spec.St)} :
      sim.R i s1 s2 → PoolR sim is p1 p2 →
      PoolR sim (some i :: is) (⟨id, q, .active s1⟩ :: p1) (⟨id, q, .active s2⟩ :: p2)
  | done {id : Id} {q : F.Q} {is : List (Option sim.Idx)}
      {p1 : List (PoolEntry Id F impl.St)} {p2 : List (PoolEntry Id F spec.St)} :
      PoolR sim is p1 p2 →
      PoolR sim (none :: is) (⟨id, q, .done⟩ :: p1) (⟨id, q, .done⟩ :: p2)

inductive OptOrd {α : Type} (r : α → α → Prop) : Option α → Option α → Prop where
  | some {a1 a2 : α} : r a1 a2 → OptOrd r (some a1) (some a2)

theorem OptOrd.wf {α : Type} {r : α → α → Prop} (hr : WellFounded r) :
    WellFounded (OptOrd r) := by
  refine ⟨fun o => ?_⟩
  cases o with
  | none => exact ⟨Option.none, fun _ h => by cases h⟩
  | some a =>
    induction hr.apply a with
    | intro a _ ih =>
      refine ⟨Option.some a, fun y hy => ?_⟩
      cases hy with
      | some hlt => exact ih _ hlt

theorem init_sim {impl spec : Sem Iface.empty F Ev} (sim : SimUp impl spec)
    {qs : List (Id × F.Q)} {p1 : List (PoolEntry Id F impl.St)}
    (hi : Init Id impl qs p1) :
    ∃ is p2, Init Id spec qs p2 ∧ PoolR sim is p1 p2 := by
  induction hi with
  | nil => exact ⟨[], [], .nil, .nil⟩
  | cons hinit _ ih =>
    obtain ⟨i, s2, hinit2, hR⟩ := sim.init_sim _ _ hinit
    obtain ⟨is, p2, hi2, hRp⟩ := ih
    exact ⟨some i :: is, _, .cons hinit2 hi2, .active hR hRp⟩

theorem step_sim {impl spec : Sem Iface.empty F Ev} (sim : SimUp impl spec)
    {is : List (Option sim.Idx)} {p1 p1' : List (PoolEntry Id F impl.St)}
    {p2 : List (PoolEntry Id F spec.St)} {evs : List (Id × Ev)}
    (hR : PoolR sim is p1 p2) (hs : Step Id impl p1 evs p1') :
    (∃ is' p2', (PoolSem Id spec).Plus p2 evs p2' ∧ PoolR sim is' p1' p2') ∨
    (evs = [] ∧ ∃ is', ListOrd (OptOrd sim.ord) is' is ∧ PoolR sim is' p1' p2) := by
  induction hs generalizing is p2 with
  | @headStep id q s1 s1' es rest1 hstep =>
    cases hR with
    | active hR1 hRt =>
      rcases sim.step_sim _ _ _ _ _ hR1 hstep with ⟨i', s2', hp, hR1'⟩ | ⟨he, i', hlt, hR1'⟩
      · exact .inl ⟨some i' :: _, _, plus_head hp, .active hR1' hRt⟩
      · subst he
        exact .inr ⟨rfl, some i' :: _, .head (.some hlt), .active hR1' hRt⟩
  | @headRet id q s1 es o rest1 hret =>
    cases hR with
    | active hR1 hRt =>
      obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR1 (.ret hret)
      cases hends with
      | intro hst2 ht2 he2 =>
        cases ht2 with
        | ret hret2 =>
          subst he2
          refine .inl ⟨none :: _, _, ?_, .done hRt⟩
          rw [map_pair_append]
          exact Sem.Steps.snoc0 (steps_head hst2) (Step.headRet hret2)
  | tail hstep ih =>
    cases hR with
    | active hR1 hRt =>
      rcases ih hRt with ⟨is', p2', hp, hRt'⟩ | ⟨he, is', hlt, hRt'⟩
      · exact .inl ⟨some _ :: is', _, plus_tail hp, .active hR1 hRt'⟩
      · exact .inr ⟨he, some _ :: is', .tail hlt, .active hR1 hRt'⟩
    | done hRt =>
      rcases ih hRt with ⟨is', p2', hp, hRt'⟩ | ⟨he, is', hlt, hRt'⟩
      · exact .inl ⟨none :: is', _, plus_tail hp, .done hRt'⟩
      · exact .inr ⟨he, none :: is', .tail hlt, .done hRt'⟩

theorem allDone_sim {impl spec : Sem Iface.empty F Ev} {sim : SimUp impl spec}
    {is : List (Option sim.Idx)} {p1 : List (PoolEntry Id F impl.St)}
    {p2 : List (PoolEntry Id F spec.St)} (hR : PoolR sim is p1 p2) (hd : AllDone p1) :
    AllDone p2 := by
  induction hR with
  | nil => exact .nil
  | active _ _ => cases hd
  | done _ ih =>
    cases hd with
    | cons hrest => exact .cons (ih hrest)

theorem abort_sim {impl spec : Sem Iface.empty F Ev} (sim : SimUp impl spec)
    {is : List (Option sim.Idx)} {p1 : List (PoolEntry Id F impl.St)}
    {p2 : List (PoolEntry Id F spec.St)} {evs : List (Id × Ev)} {c : UInt16}
    (hR : PoolR sim is p1 p2) (hab : Abort Id impl p1 evs c) :
    ∃ p2', (PoolSem Id spec).EndsWith p2 evs (.abort c) p2' := by
  induction hab generalizing is p2 with
  | @head id q s1 es c rest1 hab =>
    cases hR with
    | active hR1 hRt =>
      obtain ⟨s2', hends, _⟩ := sim.ends_sim _ _ _ _ _ _ hR1 (.abort hab)
      cases hends with
      | intro hst2 ht2 he2 =>
        cases ht2 with
        | abort hab2 =>
          subst he2
          exact ⟨_, .intro (steps_head hst2) (.abort (Abort.head hab2)) (map_pair_append id _ _)⟩
  | tail hab ih =>
    cases hR with
    | active _ hRt =>
      obtain ⟨p2', hends⟩ := ih hRt
      cases hends with
      | intro hst2 ht2 he2 =>
        cases ht2 with
        | abort hab2 => exact ⟨_, .intro (steps_tail hst2) (.abort (Abort.tail hab2)) he2⟩
    | done hRt =>
      obtain ⟨p2', hends⟩ := ih hRt
      cases hends with
      | intro hst2 ht2 he2 =>
        cases ht2 with
        | abort hab2 => exact ⟨_, .intro (steps_tail hst2) (.abort (Abort.tail hab2)) he2⟩

theorem accepts_mono {impl spec : Sem Iface.empty F Ev}
    (hacc : ∀ q, spec.accepts q → impl.accepts q) {qs : List (Id × F.Q)}
    (h : Accepts Id spec qs) : Accepts Id impl qs := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (hacc _ ha) ih

end Pool

def SimUp.pool (Id : Type) {F : Iface} {Ev : Type} {impl spec : Sem Iface.empty F Ev}
    (sim : SimUp impl spec) : SimUp (PoolSem Id impl) (PoolSem Id spec) where
  Idx := List (Option sim.Idx)
  ord := ListOrd (Pool.OptOrd sim.ord)
  wf := ListOrd.wf (Pool.OptOrd.wf sim.wf)
  R := Pool.PoolR sim
  Rc q _ _ := q.elim
  init_sim _ _ hi := Pool.init_sim sim hi
  step_sim _ _ _ _ _ hR hs := Pool.step_sim sim hR hs
  ends_sim _ _ _ _ _ _ hR ht := by
    cases ht with
    | ret hret =>
      cases hret with
      | mk hd =>
        exact ⟨_, .ofTerm (.ret (Pool.Ret.mk (Pool.allDone_sim hR hd))), fun q => q.elim⟩
    | abort hab =>
      obtain ⟨p2', he⟩ := Pool.abort_sim sim hR hab
      exact ⟨p2', he, fun q => q.elim⟩
    | call hc => exact hc.elim
  after_call_sim q := q.elim

theorem Refines.pool (Id : Type) {F : Iface} {Ev : Type} {impl spec : Sem Iface.empty F Ev}
    (h : Refines impl spec)
    (hpin : ∀ q s q' es (o : Out (F.R q')), impl.ReachFrom q s → impl.ret q' s es o →
      ∃ es' o', impl.ret q s es' o') :
    Refines (PoolSem Id impl) (PoolSem Id spec) :=
  ⟨Pool.total h.total hpin, fun _ ha => Pool.accepts_mono h.accepts_mono ha,
    h.sim.elim fun sim => ⟨sim.pool Id⟩⟩

namespace PoolCrash

variable {Id : Type} {F : Iface} {Ev : Type}

inductive CrashAll (Id : Type) (S : Sem Iface.empty F Ev) (C : CrashModel S.St Ev) :
    PoolCrashSt Id F S.St C.Disk C.Rec → PoolCrashSt Id F S.St C.Disk C.Rec → Prop where
  | nil : CrashAll Id S C [] []
  | up {id : Id} {q : F.Q} {s : S.St} {d : C.Disk}
      {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} :
      S.Enabled s → C.crash s d → CrashAll Id S C p p' →
      CrashAll Id S C (⟨id, q, .active (.up s)⟩ :: p) (⟨id, q, .active (.down d)⟩ :: p')
  | down {id : Id} {q : F.Q} {d : C.Disk}
      {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} :
      CrashAll Id S C p p' →
      CrashAll Id S C (⟨id, q, .active (.down d)⟩ :: p) (⟨id, q, .active (.down d)⟩ :: p')
  | recovering {id : Id} {q : F.Q} {r : C.Rec} {d : C.Disk}
      {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} :
      C.RecEnabled r → C.recoverCrash r d → CrashAll Id S C p p' →
      CrashAll Id S C (⟨id, q, .active (.recovering r)⟩ :: p) (⟨id, q, .active (.down d)⟩ :: p')
  | done {id : Id} {q : F.Q} {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} :
      CrashAll Id S C p p' →
      CrashAll Id S C (⟨id, q, .done⟩ :: p) (⟨id, q, .done⟩ :: p')

inductive Step (Id : Type) (S : Sem Iface.empty F Ev) (C : CrashModel S.St Ev) :
    PoolCrashSt Id F S.St C.Disk C.Rec → List (Id × Ev) → PoolCrashSt Id F S.St C.Disk C.Rec → Prop where
  | member {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} {evs : List (Id × Ev)} :
      Pool.Step Id (S.withCrash C) p evs p' → Step Id S C p evs p'
  | crashAll {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} :
      CrashAll Id S C p p' → Step Id S C p [] p'

inductive Prune {Id : Type} {F : Iface} {St : Type} :
    List (PoolEntry Id F St) → List (PoolEntry Id F St) → Prop where
  | head (id : Id) (q : F.Q) (rest : List (PoolEntry Id F St)) :
      Prune (⟨id, q, .done⟩ :: rest) rest
  | tail (e : PoolEntry Id F St) {p p' : List (PoolEntry Id F St)} :
      Prune p p' → Prune (e :: p) (e :: p')

inductive PruneStep (Id : Type) (S : Sem Iface.empty F Ev) (C : CrashModel S.St Ev) :
    PoolCrashSt Id F S.St C.Disk C.Rec → List (Id × Ev) → PoolCrashSt Id F S.St C.Disk C.Rec → Prop where
  | base {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} {evs : List (Id × Ev)} :
      Step Id S C p evs p' → PruneStep Id S C p evs p'
  | prune {p p' : PoolCrashSt Id F S.St C.Disk C.Rec} :
      Prune p p' → PruneStep Id S C p [] p'

end PoolCrash

def PoolCrashSem (Id : Type) {F : Iface} {Ev : Type} (S : Sem Iface.empty F Ev)
    (C : CrashModel S.St Ev) : Sem Iface.empty (PoolIface Id F) (Id × Ev) where
  St := PoolCrashSt Id F S.St C.Disk C.Rec
  accepts := Pool.Accepts Id (S.withCrash C)
  init := Pool.Init Id (S.withCrash C)
  step := PoolCrash.Step Id S C
  ret := Pool.Ret Id (S.withCrash C)
  abort := Pool.Abort Id (S.withCrash C)
  call _ _ _ _ := False
  afterCall q := q.elim

def PoolCrashSem.withPruning (Id : Type) {F : Iface} {Ev : Type} (S : Sem Iface.empty F Ev)
    (C : CrashModel S.St Ev) : Sem Iface.empty (PoolIface Id F) (Id × Ev) where
  St := PoolCrashSt Id F S.St C.Disk C.Rec
  accepts := Pool.Accepts Id (S.withCrash C)
  init := Pool.Init Id (S.withCrash C)
  step := PoolCrash.PruneStep Id S C
  ret := Pool.Ret Id (S.withCrash C)
  abort := Pool.Abort Id (S.withCrash C)
  call _ _ _ _ := False
  afterCall q := q.elim

namespace PoolCrash

variable {Id : Type} {F : Iface} {Ev : Type}

theorem steps_of_pool {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p p' : (PoolSem Id (S.withCrash C)).St} {evs : List (Id × Ev)}
    (hs : (PoolSem Id (S.withCrash C)).Steps p evs p') :
    (PoolCrashSem Id S C).Steps p evs p' := by
  induction hs with
  | refl _ => exact .refl _
  | cons h1 _ he ih => exact .cons (S := PoolCrashSem Id S C) (Step.member h1) ih he

theorem plus_of_pool {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p p' : (PoolSem Id (S.withCrash C)).St} {evs : List (Id × Ev)}
    (hp : (PoolSem Id (S.withCrash C)).Plus p evs p') :
    (PoolCrashSem Id S C).Plus p evs p' := by
  induction hp with
  | single h1 => exact .single (S := PoolCrashSem Id S C) (Step.member h1)
  | cons h1 _ he ih => exact .cons (S := PoolCrashSem Id S C) (Step.member h1) ih he

theorem endsWith_of_pool {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p p' : (PoolSem Id (S.withCrash C)).St} {evs : List (Id × Ev)}
    {k : End Iface.empty (PoolIface Id F)}
    (he : (PoolSem Id (S.withCrash C)).EndsWith p evs k p') :
    (PoolCrashSem Id S C).EndsWith p evs k p' := by
  cases he with
  | intro hs ht heq =>
    cases ht with
    | ret h => exact .intro (steps_of_pool hs) (.ret h) heq
    | abort h => exact .intro (steps_of_pool hs) (.abort h) heq
    | call _ => rename_i qe _; exact qe.elim

theorem crashAll_allReach {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p p' : PoolCrashSt Id F S.St C.Disk C.Rec}
    (hr : Pool.AllReach (S.withCrash C) p) (hc : CrashAll Id S C p p') :
    Pool.AllReach (S.withCrash C) p' := by
  induction hc with
  | nil => exact .nil
  | up hen hcr _ ih =>
    match hr with
    | .active hrf hrest =>
      exact .active (.step hrf (Crash.Step.crash hen hcr)) (ih hrest)
  | down _ ih =>
    match hr with
    | .active hrf hrest => exact .active hrf (ih hrest)
  | recovering hen hcr _ ih =>
    match hr with
    | .active hrf hrest =>
      exact .active (.step hrf (Crash.Step.recoverCrash hen hcr)) (ih hrest)
  | done _ ih =>
    match hr with
    | .done hrest => exact .done (ih hrest)

theorem prune_allReach {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p p' : PoolCrashSt Id F S.St C.Disk C.Rec}
    (hr : Pool.AllReach (S.withCrash C) p) (hp : Prune p p') :
    Pool.AllReach (S.withCrash C) p' := by
  induction hp with
  | head _ _ _ =>
    match hr with
    | .done hrest => exact hrest
  | tail _ _ ih =>
    match hr with
    | .active hrf hrest => exact .active hrf (ih hrest)
    | .done hrest => exact .done (ih hrest)

theorem reach_allReach {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p : (PoolCrashSem Id S C).St} (h : (PoolCrashSem Id S C).Reach p) :
    Pool.AllReach (S.withCrash C) p := by
  induction h with
  | init ha hi => exact Pool.init_allReach ha hi
  | step _ hs ih =>
    cases hs with
    | member hm => exact Pool.step_allReach ih hm
    | crashAll hc => exact crashAll_allReach ih hc
  | afterCall _ hc _ _ => exact hc.elim

theorem reach_allReach_pruning {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p : (PoolCrashSem.withPruning Id S C).St}
    (h : (PoolCrashSem.withPruning Id S C).Reach p) :
    Pool.AllReach (S.withCrash C) p := by
  induction h with
  | init ha hi => exact Pool.init_allReach ha hi
  | step _ hs ih =>
    cases hs with
    | base hb =>
      cases hb with
      | member hm => exact Pool.step_allReach ih hm
      | crashAll hc => exact crashAll_allReach ih hc
    | prune hp => exact prune_allReach ih hp
  | afterCall _ hc _ _ => exact hc.elim

theorem total {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    (hT : (S.withCrash C).Total)
    (hpin : ∀ q s q' es (o : Out (F.R q')), (S.withCrash C).ReachFrom q (.up s) → S.ret q' s es o →
      ∃ es' o', S.ret q s es' o') :
    (PoolCrashSem Id S C).Total where
  init_total _ ha := Pool.init_total hT ha
  progress _ hr := by
    have hpin' : ∀ q s q' es (o : Out (F.R q')), (S.withCrash C).ReachFrom q s →
        (S.withCrash C).ret q' s es o → ∃ es' o', (S.withCrash C).ret q s es' o' := by
      intro q s q' es o hrf hret
      cases hret with
      | mk hret =>
        obtain ⟨es', o', hret'⟩ := hpin q _ q' es o hrf hret
        exact ⟨es', o', Crash.Ret.mk hret'⟩
    rcases Pool.progress_of_allReach hT hpin' (reach_allReach hr) with
      ⟨evs, p', hstep⟩ | ⟨evs, k, p', hterm⟩
    · exact .inl ⟨evs, p', Step.member hstep⟩
    · cases hterm with
      | ret h => exact .inr ⟨evs, .ret _ _, _, .ret h⟩
      | abort h => exact .inr ⟨evs, .abort _, _, .abort h⟩
      | call _ => rename_i qe _; exact qe.elim
  receptive _ _ q := q.elim

theorem total_pruning {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    (hT : (S.withCrash C).Total)
    (hpin : ∀ q s q' es (o : Out (F.R q')), (S.withCrash C).ReachFrom q (.up s) → S.ret q' s es o →
      ∃ es' o', S.ret q s es' o') :
    (PoolCrashSem.withPruning Id S C).Total where
  init_total _ ha := Pool.init_total hT ha
  progress _ hr := by
    have hpin' : ∀ q s q' es (o : Out (F.R q')), (S.withCrash C).ReachFrom q s →
        (S.withCrash C).ret q' s es o → ∃ es' o', (S.withCrash C).ret q s es' o' := by
      intro q s q' es o hrf hret
      cases hret with
      | mk hret =>
        obtain ⟨es', o', hret'⟩ := hpin q _ q' es o hrf hret
        exact ⟨es', o', Crash.Ret.mk hret'⟩
    rcases Pool.progress_of_allReach hT hpin' (reach_allReach_pruning hr) with
      ⟨evs, p', hstep⟩ | ⟨evs, k, p', hterm⟩
    · exact .inl ⟨evs, p', PruneStep.base (Step.member hstep)⟩
    · cases hterm with
      | ret h => exact .inr ⟨evs, .ret _ _, _, .ret h⟩
      | abort h => exact .inr ⟨evs, .abort _, _, .abort h⟩
      | call _ => rename_i qe _; exact qe.elim
  receptive _ _ q := q.elim

theorem crashAll_sim {impl spec : Sem Iface.empty F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    {sim : SimUp impl spec} (cs : CrashSim sim Ci Cs)
    {is : List (Option (sim.withCrash cs).Idx)}
    {p1 p1' : PoolCrashSt Id F impl.St Ci.Disk Ci.Rec}
    {p2 : PoolCrashSt Id F spec.St Cs.Disk Cs.Rec}
    (hR : Pool.PoolR (sim.withCrash cs) is p1 p2) (hc : CrashAll Id impl Ci p1 p1') :
    ∃ is' p2', CrashAll Id spec Cs p2 p2' ∧ Pool.PoolR (sim.withCrash cs) is' p1' p2' := by
  induction hc generalizing is p2 with
  | nil =>
    cases hR with
    | nil => exact ⟨[], [], .nil, .nil⟩
  | up hen hcr _ ih =>
    cases hR with
    | active hR1 hRt =>
      cases hR1 with
      | up hR1 =>
        obtain ⟨d2, hen2, hcr2, hD⟩ := cs.crash_sim _ _ _ _ hR1 hen hcr
        obtain ⟨is', p2', hc2, hRt'⟩ := ih hRt
        exact ⟨some (.inr (.inl ())) :: is', _, .up hen2 hcr2 hc2, .active (.down hD) hRt'⟩
  | down _ ih =>
    cases hR with
    | active hR1 hRt =>
      cases hR1 with
      | down hD =>
        obtain ⟨is', p2', hc2, hRt'⟩ := ih hRt
        exact ⟨some (.inr (.inl ())) :: is', _, .down hc2, .active (.down hD) hRt'⟩
  | recovering hen hcr _ ih =>
    cases hR with
    | active hR1 hRt =>
      cases hR1 with
      | recovering hRr =>
        obtain ⟨d2, hen2, hcr2, hD⟩ := cs.recover_crash_sim _ _ _ _ hRr hen hcr
        obtain ⟨is', p2', hc2, hRt'⟩ := ih hRt
        exact ⟨some (.inr (.inl ())) :: is', _, .recovering hen2 hcr2 hc2, .active (.down hD) hRt'⟩
  | done _ ih =>
    cases hR with
    | done hRt =>
      obtain ⟨is', p2', hc2, hRt'⟩ := ih hRt
      exact ⟨none :: is', _, .done hc2, .done hRt'⟩

inductive PruneR {Id : Type} {F : Iface} {St : Type} :
    List (PoolEntry Id F St) → List (PoolEntry Id F St) → Prop where
  | nil : PruneR [] []
  | cons (e : PoolEntry Id F St) {p1 p2 : List (PoolEntry Id F St)} :
      PruneR p1 p2 → PruneR (e :: p1) (e :: p2)
  | dropDone (id : Id) (q : F.Q) {p1 p2 : List (PoolEntry Id F St)} :
      PruneR p1 p2 → PruneR p1 (⟨id, q, .done⟩ :: p2)

theorem PruneR.refl {St : Type} (p : List (PoolEntry Id F St)) : PruneR p p := by
  induction p with
  | nil => exact .nil
  | cons e rest ih => exact .cons e ih

theorem Prune.len_lt {St : Type} {p p' : List (PoolEntry Id F St)} (h : Prune p p') :
    p'.length < p.length := by
  induction h with
  | head _ _ _ => exact Nat.lt_succ_self _
  | tail _ _ ih => exact Nat.succ_lt_succ ih

theorem PruneR.prune {St : Type} {p1 p1' p2 : List (PoolEntry Id F St)}
    (hR : PruneR p1 p2) (hp : Prune p1 p1') : PruneR p1' p2 := by
  induction hR generalizing p1' with
  | nil => cases hp
  | cons e hR ih =>
    cases hp with
    | head _ _ _ => exact .dropDone _ _ hR
    | tail _ hp' => exact .cons e (ih hp')
  | dropDone id q _ ih => exact .dropDone id q (ih hp)

theorem PruneR.poolStep {S : Sem Iface.empty F Ev} {p1 p1' p2 : List (PoolEntry Id F S.St)}
    {evs : List (Id × Ev)} (hR : PruneR p1 p2) (hs : Pool.Step Id S p1 evs p1') :
    ∃ p2', Pool.Step Id S p2 evs p2' ∧ PruneR p1' p2' := by
  induction hR generalizing p1' evs with
  | nil => cases hs
  | cons e hR ih =>
    cases hs with
    | headStep hstep => exact ⟨_, .headStep hstep, .cons _ hR⟩
    | headRet hret => exact ⟨_, .headRet hret, .cons _ hR⟩
    | tail hs' =>
      obtain ⟨p2', hs2, hR'⟩ := ih hs'
      exact ⟨_, .tail hs2, .cons e hR'⟩
  | dropDone id q _ ih =>
    obtain ⟨p2', hs2, hR'⟩ := ih hs
    exact ⟨_, .tail hs2, .dropDone id q hR'⟩

theorem PruneR.crashAll {S : Sem Iface.empty F Ev} {C : CrashModel S.St Ev}
    {p1 p1' p2 : PoolCrashSt Id F S.St C.Disk C.Rec}
    (hR : PruneR p1 p2) (hc : CrashAll Id S C p1 p1') :
    ∃ p2', CrashAll Id S C p2 p2' ∧ PruneR p1' p2' := by
  induction hR generalizing p1' with
  | nil =>
    cases hc with
    | nil => exact ⟨[], .nil, .nil⟩
  | cons e hR ih =>
    cases hc with
    | up hen hcr hc' =>
      obtain ⟨p2', hc2, hR'⟩ := ih hc'
      exact ⟨_, .up hen hcr hc2, .cons _ hR'⟩
    | down hc' =>
      obtain ⟨p2', hc2, hR'⟩ := ih hc'
      exact ⟨_, .down hc2, .cons _ hR'⟩
    | recovering hen hcr hc' =>
      obtain ⟨p2', hc2, hR'⟩ := ih hc'
      exact ⟨_, .recovering hen hcr hc2, .cons _ hR'⟩
    | done hc' =>
      obtain ⟨p2', hc2, hR'⟩ := ih hc'
      exact ⟨_, .done hc2, .cons _ hR'⟩
  | dropDone id q _ ih =>
    obtain ⟨p2', hc2, hR'⟩ := ih hc
    exact ⟨_, .done hc2, .dropDone id q hR'⟩

theorem PruneR.allDone {St : Type} {p1 p2 : List (PoolEntry Id F St)}
    (hR : PruneR p1 p2) (hd : Pool.AllDone p1) : Pool.AllDone p2 := by
  induction hR with
  | nil => exact .nil
  | cons e _ ih =>
    cases hd with
    | cons hrest => exact .cons (ih hrest)
  | dropDone _ _ _ ih => exact .cons (ih hd)

theorem PruneR.abort {S : Sem Iface.empty F Ev} {p1 p2 : List (PoolEntry Id F S.St)}
    {evs : List (Id × Ev)} {c : UInt16}
    (hR : PruneR p1 p2) (hab : Pool.Abort Id S p1 evs c) :
    Pool.Abort Id S p2 evs c := by
  induction hR generalizing evs with
  | nil => cases hab
  | cons e _ ih =>
    cases hab with
    | head h => exact .head h
    | tail h => exact .tail (ih h)
  | dropDone _ _ _ ih => exact .tail (ih hab)

end PoolCrash

def SimUp.poolCrash (Id : Type) {F : Iface} {Ev : Type} {impl spec : Sem Iface.empty F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs) :
    SimUp (PoolCrashSem Id impl Ci) (PoolCrashSem Id spec Cs) where
  Idx := List (Option (sim.withCrash cs).Idx)
  ord := ListOrd (Pool.OptOrd (sim.withCrash cs).ord)
  wf := ListOrd.wf (Pool.OptOrd.wf (sim.withCrash cs).wf)
  R := Pool.PoolR (sim.withCrash cs)
  Rc q _ _ := q.elim
  init_sim _ _ hi := Pool.init_sim (sim.withCrash cs) hi
  step_sim _ _ _ _ _ hR hs := by
    cases hs with
    | member hm =>
      rcases Pool.step_sim (sim.withCrash cs) hR hm with ⟨is', p2', hp, hR'⟩ | hst
      · exact .inl ⟨is', p2', PoolCrash.plus_of_pool hp, hR'⟩
      · exact .inr hst
    | crashAll hc =>
      obtain ⟨is', p2', hc2, hR'⟩ := PoolCrash.crashAll_sim cs hR hc
      exact .inl ⟨is', p2', .single (S := PoolCrashSem Id spec Cs) (.crashAll hc2), hR'⟩
  ends_sim _ _ _ _ _ _ hR ht := by
    cases ht with
    | ret hret =>
      cases hret with
      | mk hd =>
        exact ⟨_, .ofTerm (.ret (Pool.Ret.mk (Pool.allDone_sim hR hd))), fun q => q.elim⟩
    | abort hab =>
      obtain ⟨p2', he⟩ := Pool.abort_sim (sim.withCrash cs) hR hab
      exact ⟨p2', PoolCrash.endsWith_of_pool he, fun q => q.elim⟩
    | call hc => exact hc.elim
  after_call_sim q := q.elim

def SimUp.poolCrash_prune (Id : Type) {F : Iface} {Ev : Type} (S : Sem Iface.empty F Ev)
    (C : CrashModel S.St Ev) :
    SimUp (PoolCrashSem.withPruning Id S C) (PoolCrashSem Id S C) where
  Idx := Nat
  ord := fun a b => a < b
  wf := natLtWf
  R n p1 p2 := n = p1.length ∧ PoolCrash.PruneR p1 p2
  Rc q _ _ := q.elim
  init_sim _ p1 hi := ⟨p1.length, p1, hi, rfl, PoolCrash.PruneR.refl p1⟩
  step_sim n p1 evs p1' p2 hR hs := by
    obtain ⟨hn, hR⟩ := hR
    subst hn
    cases hs with
    | base hb =>
      cases hb with
      | member hm =>
        obtain ⟨p2', hm2, hR'⟩ := hR.poolStep hm
        exact .inl ⟨p1'.length, p2', .single (S := PoolCrashSem Id S C) (.member hm2), rfl, hR'⟩
      | crashAll hc =>
        obtain ⟨p2', hc2, hR'⟩ := hR.crashAll hc
        exact .inl ⟨p1'.length, p2', .single (S := PoolCrashSem Id S C) (.crashAll hc2), rfl, hR'⟩
    | prune hp =>
      exact .inr ⟨rfl, p1'.length, hp.len_lt, rfl, hR.prune hp⟩
  ends_sim _ p1 evs k p1' p2 hR ht := by
    obtain ⟨_, hR⟩ := hR
    cases ht with
    | ret hret =>
      cases hret with
      | mk hd => exact ⟨p2, .ofTerm (.ret (Pool.Ret.mk (hR.allDone hd))), fun q => q.elim⟩
    | abort hab =>
      exact ⟨p2, .ofTerm (.abort (hR.abort hab)), fun q => q.elim⟩
    | call hc => exact hc.elim
  after_call_sim q := q.elim

theorem Refines.poolCrash (Id : Type) {F : Iface} {Ev : Type} {impl spec : Sem Iface.empty F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (ht : (impl.withCrash Ci).Total) (hacc : ∀ q, spec.accepts q → impl.accepts q)
    (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs)
    (hpin : ∀ q s q' es (o : Out (F.R q')), (impl.withCrash Ci).ReachFrom q (.up s) →
      impl.ret q' s es o → ∃ es' o', impl.ret q s es' o') :
    Refines (PoolCrashSem Id impl Ci) (PoolCrashSem Id spec Cs) :=
  ⟨PoolCrash.total ht hpin,
    fun _ ha => Pool.accepts_mono (impl := impl.withCrash Ci) (spec := spec.withCrash Cs) hacc ha,
    ⟨sim.poolCrash Id cs⟩⟩

theorem Refines.poolCrash_prune (Id : Type) {F : Iface} {Ev : Type} (S : Sem Iface.empty F Ev)
    (C : CrashModel S.St Ev)
    (ht : (S.withCrash C).Total)
    (hpin : ∀ q s q' es (o : Out (F.R q')), (S.withCrash C).ReachFrom q (.up s) →
      S.ret q' s es o → ∃ es' o', S.ret q s es' o') :
    Refines (PoolCrashSem.withPruning Id S C) (PoolCrashSem Id S C) :=
  ⟨PoolCrash.total_pruning ht hpin, fun _ ha => ha, ⟨SimUp.poolCrash_prune Id S C⟩⟩

theorem Refines.poolCrash_pruned (Id : Type) {F : Iface} {Ev : Type} {impl spec : Sem Iface.empty F Ev}
    {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}
    (ht : (impl.withCrash Ci).Total) (hacc : ∀ q, spec.accepts q → impl.accepts q)
    (sim : SimUp impl spec) (cs : CrashSim sim Ci Cs)
    (hpin : ∀ q s q' es (o : Out (F.R q')), (impl.withCrash Ci).ReachFrom q (.up s) →
      impl.ret q' s es o → ∃ es' o', impl.ret q s es' o') :
    Refines (PoolCrashSem.withPruning Id impl Ci) (PoolCrashSem Id spec Cs) :=
  (Refines.poolCrash_prune Id impl Ci ht hpin).transLex
    (Refines.poolCrash Id ht hacc sim cs hpin)

theorem PoolCrashSem.prune_traces_subset (Id : Type) {F : Iface} {Ev : Type}
    (S : Sem Iface.empty F Ev) (C : CrashModel S.St Ev) :
    ∀ q o, (PoolCrashSem.withPruning Id S C).Traces q o → (PoolCrashSem Id S C).Traces q o := by
  intro q o ⟨p1, hi, hr⟩
  obtain ⟨_, p2, hi2, hR⟩ := (SimUp.poolCrash_prune Id S C).init_sim q p1 hi
  exact ⟨p2, hi2, (SimUp.poolCrash_prune Id S C).run0 hR hr⟩

/-- info: 'KayoPrelude.LexOrd.wf' does not depend on any axioms -/
#guard_msgs in
#print axioms LexOrd.wf

/-- info: 'KayoPrelude.natLtWf' does not depend on any axioms -/
#guard_msgs in
#print axioms natLtWf

/-- info: 'KayoPrelude.FairPhaseOrd.wf' does not depend on any axioms -/
#guard_msgs in
#print axioms FairPhaseOrd.wf

/-- info: 'KayoPrelude.ListOrd.wf' does not depend on any axioms -/
#guard_msgs in
#print axioms ListOrd.wf

/-- info: 'KayoPrelude.CrashEraseSafety' does not depend on any axioms -/
#guard_msgs in
#print axioms CrashEraseSafety

/-- info: 'KayoPrelude.Sem.withCrash_traces_subset' does not depend on any axioms -/
#guard_msgs in
#print axioms Sem.withCrash_traces_subset

/-- info: 'KayoPrelude.SimUp.withFairCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms SimUp.withFairCrash

/-- info: 'KayoPrelude.Refines.withFairCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.withFairCrash

/-- info: 'KayoPrelude.FairCrash.steps_silent_fuel_le' does not depend on any axioms -/
#guard_msgs in
#print axioms FairCrash.steps_silent_fuel_le

/-- info: 'KayoPrelude.OpenCrashCommittedSafety' does not depend on any axioms -/
#guard_msgs in
#print axioms OpenCrashCommittedSafety

/-- info: 'KayoPrelude.OpenCrashIdempotentSafety' does not depend on any axioms -/
#guard_msgs in
#print axioms OpenCrashIdempotentSafety

/-- info: 'KayoPrelude.SimUp.pool' does not depend on any axioms -/
#guard_msgs in
#print axioms SimUp.pool

/-- info: 'KayoPrelude.Refines.pool' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.pool

/-- info: 'KayoPrelude.SimUp.poolCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms SimUp.poolCrash

/-- info: 'KayoPrelude.Refines.poolCrash' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.poolCrash

/-- info: 'KayoPrelude.Refines.poolCrash_prune' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.poolCrash_prune

/-- info: 'KayoPrelude.Refines.poolCrash_pruned' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.poolCrash_pruned

/-- info: 'KayoPrelude.PoolCrashSem.prune_traces_subset' does not depend on any axioms -/
#guard_msgs in
#print axioms PoolCrashSem.prune_traces_subset

end KayoPrelude
