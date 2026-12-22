module

public import KayoPrelude.RefineLayer
public import KayoPrelude.Leak

@[expose] public section
namespace KayoPrelude

inductive AtomK (St : Type) (E F : Iface) where
  | st (s : St)
  | ret (q : F.Q) (o : Out (F.R q))
  | abort (c : UInt16)
  | call (q : E.Q) (sc : St)

namespace Atom

variable {E F : Iface} {Ev : Type} (S : Sem E F Ev)

abbrev St : Type := List Ev × AtomK S.St E F

inductive Step : St S → List Ev → St S → Prop where
  | emit {e : Ev} {p : List Ev} {k : AtomK S.St E F} : Step (e :: p, k) [e] (p, k)
  | load {s s' : S.St} {es : List Ev} : S.step s es s' → Step ([], .st s) [] (es, .st s')
  | ret {s : S.St} {es : List Ev} {q : F.Q} {o : Out (F.R q)} :
      S.ret q s es o → Step ([], .st s) [] (es, .ret q o)
  | abort {s : S.St} {es : List Ev} {c : UInt16} :
      S.abort s es c → Step ([], .st s) [] (es, .abort c)
  | call {s sc : S.St} {es : List Ev} {q : E.Q} :
      S.call s es q sc → Step ([], .st s) [] (es, .call q sc)

inductive Ret (q : F.Q) : St S → List Ev → Out (F.R q) → Prop where
  | mk {o : Out (F.R q)} : Ret q ([], .ret q o) [] o

inductive Abort : St S → List Ev → UInt16 → Prop where
  | mk {c : UInt16} : Abort ([], .abort c) [] c

inductive Call : St S → List Ev → E.Q → St S → Prop where
  | mk {q : E.Q} {sc : S.St} : Call ([], .call q sc) [] q ([], .call q sc)

inductive AfterCall (q : E.Q) : St S → Out (E.R q) → St S → Prop where
  | mk {sc s' : S.St} {r : Out (E.R q)} :
      S.afterCall q sc r s' → AfterCall q ([], .call q sc) r ([], .st s')

end Atom

namespace Sem

variable {E F : Iface} {Ev : Type}

def atomize (S : Sem E F Ev) : Sem E F Ev where
  St := Atom.St S
  accepts := S.accepts
  init q st := ∃ s, S.init q s ∧ st = ([], .st s)
  step := Atom.Step S
  ret := Atom.Ret S
  abort := Atom.Abort S
  call := Atom.Call S
  afterCall := Atom.AfterCall S

structure Atomic (S : Sem E F Ev) : Prop where
  step_le : ∀ s es s', S.step s es s' → es.length ≤ 1
  term_nil : ∀ s es k s', S.Term s es k s' → es = []

theorem atomize_atomic (S : Sem E F Ev) : S.atomize.Atomic where
  step_le s es s' h := by cases h <;> simp
  term_nil s es k s' h := by
    cases h with
    | ret h => cases h; rfl
    | abort h => cases h; rfl
    | call h => cases h; rfl

theorem Plus.ofStepSteps {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.step s1 es1 s2) (h2 : S.Steps s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h2 generalizing s1 es1 with
  | refl s => rw [List.append_nil]; exact .single h1
  | cons hs _ he ih => subst he; exact .cons h1 (ih hs) rfl

theorem Atomic.steps_split {T : Sem E F Ev} (hT : T.Atomic) {t t' : T.St} {es : List Ev}
    (h : T.Steps t es t') : ∀ e p, es = e :: p → ∃ x, T.Plus t [e] x ∧ T.Steps x p t' := by
  induction h with
  | refl s => intro e p h; cases h
  | @cons s1 s2 s3 es es1 es2 hs hrest he ih =>
    intro e p hep
    subst he
    have hle := hT.step_le _ _ _ hs
    cases es1 with
    | nil =>
      obtain ⟨x, hp, hst⟩ := ih e p hep
      exact ⟨x, .cons hs hp rfl, hst⟩
    | cons a as =>
      cases as with
      | nil =>
        cases hep
        exact ⟨s2, .single hs, hrest⟩
      | cons b bs => simp at hle

theorem Atomic.endsWith_split {T : Sem E F Ev} (hT : T.Atomic) {t t' : T.St} {e : Ev}
    {p : List Ev} {k : End E F} (h : T.EndsWith t (e :: p) k t') :
    ∃ x, T.Plus t [e] x ∧ T.EndsWith x p k t' := by
  cases h with
  | intro hs ht he =>
    have hnil := hT.term_nil _ _ _ _ ht
    subst hnil
    rw [List.append_nil] at he
    obtain ⟨x, hp, hst⟩ := hT.steps_split hs e p he.symm
    exact ⟨x, hp, .intro hst ht (List.append_nil _).symm⟩

end Sem

namespace Atom

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev}

theorem drain (S : Sem E F Ev) (p : List Ev) (k : AtomK S.St E F) :
    S.atomize.Steps (p, k) p ([], k) := by
  induction p with
  | nil => exact .refl _
  | cons e p ih => exact .cons (S := S.atomize) Step.emit ih rfl

def Inv (S : Sem E F Ev) : St S → Prop
  | (_, .st s) => S.Reach s
  | (_, .call q sc) => ∃ s es, S.Reach s ∧ S.call s es q sc
  | _ => True

theorem inv {st : S.atomize.St} (h : S.atomize.Reach st) : Inv S st := by
  induction h with
  | init ha hi =>
    obtain ⟨s, hs, rfl⟩ := hi
    exact Sem.Reach.init ha hs
  | step _ hs ih =>
    cases hs with
    | @emit e p k => cases k <;> exact ih
    | load h => exact Sem.Reach.step ih h
    | ret _ => exact True.intro
    | abort _ => exact True.intro
    | call h => exact ⟨_, _, ih, h⟩
  | afterCall _ hc ha ih =>
    cases hc with
    | mk =>
      cases ha with
      | mk h =>
        obtain ⟨s, es, hr, hcall⟩ := ih
        exact Sem.Reach.afterCall hr hcall h

def Realises (S : Sem E F Ev) (k : End E F) (st' : St S) : St S → List Ev → Prop
  | (p, .st s), es => ∃ es' s', es = p ++ es' ∧ S.EndsWith s es' k s' ∧
      ∀ q, k = .call q → st' = ([], .call q s')
  | (p, .ret q o), es => es = p ∧ k = .ret q o
  | (p, .abort c), es => es = p ∧ k = .abort c
  | (p, .call q sc), es => es = p ∧ k = .call q ∧ st' = ([], .call q sc)

theorem realises {st stm st' : S.atomize.St} {es0 et : List Ev} {k : End E F}
    (hs : S.atomize.Steps st es0 stm) (ht : S.atomize.Term stm et k st') :
    Realises S k st' st (es0 ++ et) := by
  induction hs with
  | refl st =>
    cases ht with
    | ret h => cases h with | mk => exact ⟨rfl, rfl⟩
    | abort h => cases h with | mk => exact ⟨rfl, rfl⟩
    | call h => cases h with | mk => exact ⟨rfl, rfl, rfl⟩
  | @cons a b c es es1 es2 hstep _ he ih =>
    subst he
    have ih := ih ht
    cases hstep with
    | @emit e p k' =>
      cases k' with
      | st s =>
        obtain ⟨es', s', h1, h2, h3⟩ := ih
        exact ⟨es', s', by rw [List.append_assoc, h1]; rfl, h2, h3⟩
      | ret q o =>
        obtain ⟨h1, h2⟩ := ih
        exact ⟨by rw [List.append_assoc, h1]; rfl, h2⟩
      | abort c =>
        obtain ⟨h1, h2⟩ := ih
        exact ⟨by rw [List.append_assoc, h1]; rfl, h2⟩
      | call q sc =>
        obtain ⟨h1, h2, h3⟩ := ih
        exact ⟨by rw [List.append_assoc, h1]; rfl, h2, h3⟩
    | @load s s' esL h =>
      obtain ⟨es', s'', h1, h2, h3⟩ := ih
      exact ⟨esL ++ es', s'', h1, .prepend (.single h) h2, h3⟩
    | @ret s esL q o h =>
      obtain ⟨h1, h2⟩ := ih
      subst h2
      exact ⟨esL, s, h1, .ofTerm (.ret h), fun _ hk => by cases hk⟩
    | @abort s esL c h =>
      obtain ⟨h1, h2⟩ := ih
      subst h2
      exact ⟨esL, s, h1, .ofTerm (.abort h), fun _ hk => by cases hk⟩
    | @call s sc esL q h =>
      obtain ⟨h1, h2, h3⟩ := ih
      subst h2
      exact ⟨esL, sc, h1, .ofTerm (.call h), fun q' hk => by cases hk; exact h3⟩

end Atom

namespace AtomLeft

variable {E F : Iface} {Ev : Type} {impl T : Sem E F Ev} (sim : SimUp impl T)

def ord : Option sim.Idx → Option sim.Idx → Prop
  | none, some _ => True
  | some i', some i => sim.ord i' i
  | _, none => False

theorem ord_wf : WellFounded (ord sim) := by
  have hnone : Acc (ord sim) none := ⟨_, fun y hy => by cases y <;> exact hy.elim⟩
  refine ⟨fun x => ?_⟩
  cases x with
  | none => exact hnone
  | some i =>
    induction sim.wf.apply i with
    | intro i _ ih =>
      refine ⟨_, fun y hy => ?_⟩
      cases y with
      | none => exact hnone
      | some j => exact ih j hy

def R : Option sim.Idx → impl.atomize.St → T.St → Prop
  | idx, (p, .st s1), t => ∃ i t', T.Steps t p t' ∧ sim.R i s1 t' ∧ (p = [] → idx = some i)
  | _, (p, .ret q o), t => ∃ t', T.EndsWith t p (.ret q o) t'
  | _, (p, .abort c), t => ∃ t', T.EndsWith t p (.abort c) t'
  | _, (p, .call q sc), t => ∃ t', T.EndsWith t p (.call q) t' ∧ sim.Rc q sc t'

def Rc (q : E.Q) (st : impl.atomize.St) (t : T.St) : Prop :=
  ∃ sc, st = ([], .call q sc) ∧ sim.Rc q sc t

end AtomLeft

def SimUp.atomizeLeft {E F : Iface} {Ev : Type} {impl T : Sem E F Ev} (sim : SimUp impl T)
    (hT : T.Atomic) : SimUp impl.atomize T where
  Idx := Option sim.Idx
  ord := AtomLeft.ord sim
  wf := AtomLeft.ord_wf sim
  R := AtomLeft.R sim
  Rc := AtomLeft.Rc sim
  init_sim q st h := by
    obtain ⟨s, hs, rfl⟩ := h
    obtain ⟨i, t, ht, hR⟩ := sim.init_sim q s hs
    exact ⟨some i, t, ht, i, t, .refl t, hR, fun _ => rfl⟩
  step_sim idx st es st' t hR hs := by
    cases hs with
    | @emit e p k =>
      cases k with
      | st s1 =>
        obtain ⟨i, t', hst, hR', _⟩ := hR
        obtain ⟨x, hp, hst'⟩ := hT.steps_split hst e p rfl
        exact .inl ⟨some i, x, hp, i, t', hst', hR', fun _ => rfl⟩
      | ret q o =>
        obtain ⟨t', he⟩ := hR
        obtain ⟨x, hp, he'⟩ := hT.endsWith_split he
        exact .inl ⟨none, x, hp, t', he'⟩
      | abort c =>
        obtain ⟨t', he⟩ := hR
        obtain ⟨x, hp, he'⟩ := hT.endsWith_split he
        exact .inl ⟨none, x, hp, t', he'⟩
      | call q sc =>
        obtain ⟨t', he, hrc⟩ := hR
        obtain ⟨x, hp, he'⟩ := hT.endsWith_split he
        exact .inl ⟨none, x, hp, t', he', hrc⟩
    | @load s s' esL hstep =>
      obtain ⟨i, t', hst, hR', hidx⟩ := hR
      cases hidx rfl
      rcases sim.step_sim i s esL s' t' hR' hstep with ⟨i', t'', hp, hR''⟩ | ⟨he, i', hlt, hR''⟩
      · cases esL with
        | nil =>
          exact .inl ⟨some i', t'', hst.append_plus hp, i', t'', .refl t'', hR'', fun _ => rfl⟩
        | cons e es' =>
          exact .inr ⟨rfl, none, True.intro, i', t'', hst.trans hp.toSteps, hR'',
            fun h => by cases h⟩
      · subst he
        exact .inr ⟨rfl, some i', hlt, i', t', hst, hR'', fun _ => rfl⟩
    | @ret s esL q o hret =>
      obtain ⟨i, t', hst, hR', hidx⟩ := hR
      cases hidx rfl
      obtain ⟨t'', he, _⟩ := sim.ends_sim i s esL _ s t' hR' (.ret hret)
      exact .inr ⟨rfl, none, True.intro, t'', .prepend hst he⟩
    | @abort s esL c hab =>
      obtain ⟨i, t', hst, hR', hidx⟩ := hR
      cases hidx rfl
      obtain ⟨t'', he, _⟩ := sim.ends_sim i s esL _ s t' hR' (.abort hab)
      exact .inr ⟨rfl, none, True.intro, t'', .prepend hst he⟩
    | @call s sc esL q hcall =>
      obtain ⟨i, t', hst, hR', hidx⟩ := hR
      cases hidx rfl
      obtain ⟨t'', he, hrc⟩ := sim.ends_sim i s esL _ sc t' hR' (.call hcall)
      exact .inr ⟨rfl, none, True.intro, t'', .prepend hst he, hrc q rfl⟩
  ends_sim idx st es k st' t hR ht := by
    cases ht with
    | ret h =>
      cases h with
      | mk =>
        obtain ⟨t', he⟩ := hR
        exact ⟨t', he, fun _ hk => by cases hk⟩
    | abort h =>
      cases h with
      | mk =>
        obtain ⟨t', he⟩ := hR
        exact ⟨t', he, fun _ hk => by cases hk⟩
    | call h =>
      cases h with
      | mk =>
        obtain ⟨t', he, hrc⟩ := hR
        exact ⟨t', he, fun q' hk => by cases hk; exact ⟨_, rfl, hrc⟩⟩
  after_call_sim q st r st' t hRc ha := by
    obtain ⟨sc, rfl, hrc⟩ := hRc
    cases ha with
    | mk h =>
      obtain ⟨i, t2, ha2, hR⟩ := sim.after_call_sim q sc r _ t hrc h
      exact ⟨some i, t2, ha2, i, t2, .refl t2, hR, fun _ => rfl⟩

namespace Sem

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev}

def atomize_intro (S : Sem E F Ev) : SimUp S S.atomize where
  Idx := Unit
  ord := noOrd
  wf := noOrd.wf
  R _ s st := st = ([], .st s)
  Rc q sc st := st = ([], .call q sc)
  init_sim q s h := ⟨(), ([], .st s), ⟨s, h, rfl⟩, rfl⟩
  step_sim _ s es s' st hR hs := by
    subst hR
    exact .inl ⟨(), ([], .st s'),
      Plus.ofStepSteps (S := S.atomize) (Atom.Step.load hs) (Atom.drain S es _), rfl⟩
  ends_sim _ s es k s' st hR ht := by
    subst hR
    cases ht with
    | ret h =>
      exact ⟨([], .ret _ _), .intro (S := S.atomize) (es0 := es) (es1 := [])
        (Plus.ofStepSteps (S := S.atomize) (Atom.Step.ret h) (Atom.drain S es _)).toSteps
        (.ret Atom.Ret.mk) (List.append_nil _).symm, fun _ hk => by cases hk⟩
    | abort h =>
      exact ⟨([], .abort _), .intro (S := S.atomize) (es0 := es) (es1 := [])
        (Plus.ofStepSteps (S := S.atomize) (Atom.Step.abort h) (Atom.drain S es _)).toSteps
        (.abort Atom.Abort.mk) (List.append_nil _).symm, fun _ hk => by cases hk⟩
    | call h =>
      exact ⟨([], .call _ s'), .intro (S := S.atomize) (es0 := es) (es1 := [])
        (Plus.ofStepSteps (S := S.atomize) (Atom.Step.call h) (Atom.drain S es _)).toSteps
        (.call Atom.Call.mk) (List.append_nil _).symm, fun _ hk => by cases hk; rfl⟩
  after_call_sim q sc r s' st hRc ha := by
    subst hRc
    exact ⟨(), ([], .st s'), .mk ha, rfl⟩

def atomize_elim (hS : S.Atomic) : SimUp S.atomize S := (SimUp.refl S).atomizeLeft hS

theorem atomize_total (hS : S.Total) : S.atomize.Total where
  init_total q ha := by
    obtain ⟨s, hs⟩ := hS.init_total q ha
    exact ⟨([], .st s), s, hs, rfl⟩
  progress st hr := by
    obtain ⟨p, k⟩ := st
    cases p with
    | cons e p => exact .inl ⟨[e], (p, k), Atom.Step.emit⟩
    | nil =>
      cases k with
      | st s =>
        rcases hS.progress s (Atom.inv hr) with ⟨es, s', h⟩ | ⟨es, k, s', h⟩
        · exact .inl ⟨[], (es, .st s'), Atom.Step.load h⟩
        · cases h with
          | ret h => exact .inl ⟨[], (es, .ret _ _), Atom.Step.ret h⟩
          | abort h => exact .inl ⟨[], (es, .abort _), Atom.Step.abort h⟩
          | call h => exact .inl ⟨[], (es, .call _ _), Atom.Step.call h⟩
      | ret q o => exact .inr ⟨[], .ret q o, _, .ret (S := S.atomize) Atom.Ret.mk⟩
      | abort c => exact .inr ⟨[], .abort c, _, .abort (S := S.atomize) Atom.Abort.mk⟩
      | call q sc => exact .inr ⟨[], .call q, _, .call (S := S.atomize) Atom.Call.mk⟩
  receptive st es q sc hr hc r := by
    cases hc with
    | mk =>
      obtain ⟨s, es', hrs, hcall⟩ := Atom.inv hr
      obtain ⟨s', h⟩ := hS.receptive s es' q _ hrs hcall r
      exact ⟨([], .st s'), .mk h⟩

theorem atomize_endsWith {s : S.St} {es : List Ev} {k : End E F} {st' : S.atomize.St}
    (h : S.atomize.EndsWith ([], .st s) es k st') :
    ∃ s', S.EndsWith s es k s' ∧ ∀ q, k = .call q → st' = ([], .call q s') := by
  cases h with
  | intro hs ht he =>
    subst he
    obtain ⟨es', s', h1, h2, h3⟩ := Atom.realises hs ht
    exact ⟨s', by rw [h1]; exact h2, h3⟩

theorem atomize_behav {q : F.Q} {st st' : S.atomize.St} {es : List Ev} {k : End E F}
    (hi : S.atomize.init q st) (he : S.atomize.EndsWith st es k st') :
    ∃ s s', S.init q s ∧ S.EndsWith s es k s' := by
  obtain ⟨s, hs, rfl⟩ := hi
  obtain ⟨s', he', _⟩ := atomize_endsWith he
  exact ⟨s, s', hs, he'⟩

end Sem

def SimUp.atomize {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev} (sim : SimUp impl spec) :
    SimUp impl.atomize spec.atomize :=
  (sim.trans (Sem.atomize_intro spec)).atomizeLeft (Sem.atomize_atomic spec)

namespace Refines

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}

theorem atomize (h : Refines impl spec) : Refines impl.atomize spec.atomize :=
  ⟨Sem.atomize_total h.total, h.accepts_mono, h.sim.elim fun a => ⟨a.atomize⟩⟩

theorem atomizeLeft (h : Refines impl spec.atomize) : Refines impl.atomize spec.atomize :=
  ⟨Sem.atomize_total h.total, h.accepts_mono,
    h.sim.elim fun a => ⟨a.atomizeLeft (Sem.atomize_atomic spec)⟩⟩

theorem atomize_intro {S : Sem E F Ev} (h : S.Total) : Refines S S.atomize :=
  ⟨h, fun _ ha => ha, ⟨Sem.atomize_intro S⟩⟩

theorem atomize_elim {S : Sem E F Ev} (h : S.Total) (hS : S.Atomic) : Refines S.atomize S :=
  ⟨Sem.atomize_total h, fun _ ha => ha, ⟨Sem.atomize_elim hS⟩⟩

theorem atomize_behav (h : Refines impl spec.atomize) {q : F.Q} {s1 s1' : impl.St}
    {es : List Ev} {k : End E F} (hi : impl.init q s1) (he : impl.EndsWith s1 es k s1') :
    ∃ s2 s2', spec.init q s2 ∧ spec.EndsWith s2 es k s2' := by
  obtain ⟨sim⟩ := h.sim
  obtain ⟨st, st', hi2, he2⟩ := sim.behav hi he
  exact Sem.atomize_behav hi2 he2

end Refines

theorem Sem.Run.prepend {E F : Iface} {Ev : Type} {S : Sem E F Ev} {s sm : S.St} {es : List Ev}
    {o : List (RunObs E Ev)} (hs : S.Steps s es sm) (h : S.Run sm o) :
    S.Run s (RunObs.evs es ++ o) := by
  have e : ∀ es2, RunObs.evs (E := E) (es ++ es2) = RunObs.evs es ++ RunObs.evs es2 :=
    fun _ => List.map_append
  cases h with
  | steps h2 =>
    rw [← e]
    exact .steps (hs.trans h2)
  | ends he =>
    rw [← List.append_assoc, ← e]
    exact .ends (.prepend hs he)
  | resume he ha hr =>
    rw [← List.append_assoc, ← e]
    exact .resume (.prepend hs he) ha hr

namespace Atom

variable {E F : Iface} {Ev : Type} {S : Sem E F Ev}

theorem steps_emit {st st' : S.atomize.St} {es : List Ev} (h : S.atomize.Steps st es st') :
    (∀ s, st.2 ≠ .st s) → es <+: st.1 := by
  induction h with
  | refl _ => exact fun _ => List.nil_prefix
  | cons hs _ he ih =>
    intro hk
    subst he
    cases hs with
    | emit => exact List.cons_prefix_cons.mpr ⟨rfl, ih hk⟩
    | load _ => exact (hk _ rfl).elim
    | ret _ => exact (hk _ rfl).elim
    | abort _ => exact (hk _ rfl).elim
    | call _ => exact (hk _ rfl).elim

theorem steps_run {st st' : S.atomize.St} {es : List Ev} (h : S.atomize.Steps st es st') :
    ∀ s, st.2 = .st s → ∃ o, S.Run s o ∧ RunObs.evs (E := E) es <+: RunObs.evs st.1 ++ o := by
  induction h with
  | refl _ => exact fun s _ => ⟨_, .steps (.refl s), List.nil_prefix⟩
  | cons hs hrest he ih =>
    intro s hst
    subst he
    cases hs with
    | emit =>
      obtain ⟨o, hr, hp⟩ := ih s hst
      exact ⟨o, hr, List.cons_prefix_cons.mpr ⟨rfl, hp⟩⟩
    | load h =>
      cases hst
      obtain ⟨o, hr, hp⟩ := ih _ rfl
      exact ⟨_, hr.prepend (.single h), hp⟩
    | ret h =>
      cases hst
      exact ⟨_, .ends (.ofTerm (.ret h)),
        ((steps_emit hrest (fun _ hk => by cases hk)).map _).trans (List.prefix_append _ _)⟩
    | abort h =>
      cases hst
      exact ⟨_, .ends (.ofTerm (.abort h)),
        ((steps_emit hrest (fun _ hk => by cases hk)).map _).trans (List.prefix_append _ _)⟩
    | call h =>
      cases hst
      exact ⟨_, .ends (.ofTerm (.call h)),
        ((steps_emit hrest (fun _ hk => by cases hk)).map _).trans (List.prefix_append _ _)⟩

theorem run_prefix {st : S.atomize.St} {o : List (RunObs E Ev)} (h : S.atomize.Run st o) :
    ∀ s, st = ([], .st s) → ∃ o', S.Run s o' ∧ o <+: o' := by
  induction h with
  | steps hs =>
    intro s hst
    subst hst
    exact steps_run hs s rfl
  | ends he =>
    intro s hst
    subst hst
    obtain ⟨s', he', _⟩ := Sem.atomize_endsWith he
    exact ⟨_, .ends he', List.prefix_refl _⟩
  | resume he ha _ ih =>
    intro s hst
    subst hst
    obtain ⟨s', he', hc⟩ := Sem.atomize_endsWith he
    obtain rfl := hc _ rfl
    cases ha with
    | mk ha' =>
      obtain ⟨o', hr, hp⟩ := ih _ rfl
      exact ⟨_, .resume he' ha' hr, (List.prefix_append_right_inj _).mpr
        (List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, hp⟩⟩)⟩

end Atom

theorem NonInterferent.atomize {E F : Iface} {Ev Pub L : Type} {S : Sem E F Ev} {d : S.St → Pub}
    {leak : Ev → Option L} (h : NonInterferent S d leak) (d' : S.atomize.St → Pub)
    (hd' : ∀ s, d' ([], .st s) = d s) : NonInterferent S.atomize d' leak where
  runs q1 q2 st1 st2 o1 o2 hi1 hi2 hd hr1 hr2 := by
    obtain ⟨s1, hs1, rfl⟩ := hi1
    obtain ⟨s2, hs2, rfl⟩ := hi2
    obtain ⟨o1', hr1', hp1⟩ := Atom.run_prefix hr1 s1 rfl
    obtain ⟨o2', hr2', hp2⟩ := Atom.run_prefix hr2 s2 rfl
    rw [hd', hd'] at hd
    exact (h.runs q1 q2 s1 s2 o1' o2' hs1 hs2 hd hr1' hr2').of_prefix (hp1.filterMap _)
      (hp2.filterMap _)

end KayoPrelude
