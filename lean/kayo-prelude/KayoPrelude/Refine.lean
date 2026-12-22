module

public import KayoPrelude.KayoM

@[expose] public section
namespace KayoPrelude

structure Iface where
  Q : Type
  R : Q → Type

def Iface.empty : Iface := ⟨Empty, fun _ => Empty⟩

abbrev TC {α : Type} (r : α → α → Prop) : α → α → Prop := Relation.TransGen r

theorem TC.wf {α : Type} {r : α → α → Prop} (h : WellFounded r) : WellFounded (TC r) :=
  h.transGen

structure Sem (E F : Iface) (Ev : Type) where
  St : Type
  accepts : F.Q → Prop := fun _ => True
  init : F.Q → St → Prop
  step : St → List Ev → St → Prop
  ret : (q : F.Q) → St → List Ev → Out (F.R q) → Prop
  abort : St → List Ev → UInt16 → Prop
  call : St → List Ev → E.Q → St → Prop
  afterCall : (q : E.Q) → St → Out (E.R q) → St → Prop

inductive End (E F : Iface) where
  | ret (q : F.Q) (o : Out (F.R q))
  | abort (code : UInt16)
  | call (q : E.Q)

inductive RunObs (E : Iface) (Ev : Type) where
  | ev (e : Ev)
  | ret
  | abort
  | call (q : E.Q)
  | answer (q : E.Q) (r : Out (E.R q))

def End.obs {E F : Iface} {Ev : Type} : End E F → RunObs E Ev
  | .ret _ _ => .ret
  | .abort _ => .abort
  | .call q => .call q

def RunObs.evs {E : Iface} {Ev : Type} (es : List Ev) : List (RunObs E Ev) := es.map .ev

def RunObs.IsEnd {E : Iface} {Ev : Type} : RunObs E Ev → Prop
  | .ret => True
  | .abort => True
  | .call _ => True
  | _ => False

theorem End.obs_isEnd {E F : Iface} {Ev : Type} (k : End E F) : (k.obs : RunObs E Ev).IsEnd := by
  cases k <;> exact True.intro

def noOrd : Unit → Unit → Prop := fun _ _ => False

theorem noOrd.wf : WellFounded noOrd := ⟨fun a => ⟨a, fun _ h => h.elim⟩⟩

namespace Sem

variable {E F : Iface} {Ev : Type}

inductive Steps (S : Sem E F Ev) : S.St → List Ev → S.St → Prop where
  | refl (s : S.St) : Steps S s [] s
  | cons {s1 s2 s3 : S.St} {es es1 es2 : List Ev} :
      S.step s1 es1 s2 → Steps S s2 es2 s3 → es = es1 ++ es2 → Steps S s1 es s3

inductive Plus (S : Sem E F Ev) : S.St → List Ev → S.St → Prop where
  | single {s1 s2 : S.St} {es : List Ev} : S.step s1 es s2 → Plus S s1 es s2
  | cons {s1 s2 s3 : S.St} {es es1 es2 : List Ev} :
      S.step s1 es1 s2 → Plus S s2 es2 s3 → es = es1 ++ es2 → Plus S s1 es s3

inductive Term (S : Sem E F Ev) : S.St → List Ev → End E F → S.St → Prop where
  | ret {s : S.St} {es : List Ev} {q : F.Q} {o : Out (F.R q)} :
      S.ret q s es o → Term S s es (.ret q o) s
  | abort {s : S.St} {es : List Ev} {c : UInt16} :
      S.abort s es c → Term S s es (.abort c) s
  | call {s s' : S.St} {es : List Ev} {q : E.Q} :
      S.call s es q s' → Term S s es (.call q) s'

inductive EndsWith (S : Sem E F Ev) : S.St → List Ev → End E F → S.St → Prop where
  | intro {s sm s' : S.St} {es es0 es1 : List Ev} {k : End E F} :
      S.Steps s es0 sm → S.Term sm es1 k s' → es = es0 ++ es1 → EndsWith S s es k s'

theorem Steps.single {S : Sem E F Ev} {s1 s2 : S.St} {es : List Ev}
    (h : S.step s1 es s2) : S.Steps s1 es s2 :=
  .cons h (.refl s2) (List.append_nil es).symm

theorem Steps.trans {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Steps s1 es1 s2) (h2 : S.Steps s2 es2 s3) : S.Steps s1 (es1 ++ es2) s3 := by
  induction h1 with
  | refl s => exact h2
  | cons hs _ he ih =>
    subst he
    exact .cons hs (ih h2) (List.append_assoc _ _ _)

theorem Plus.toSteps {S : Sem E F Ev} {s1 s2 : S.St} {es : List Ev}
    (h : S.Plus s1 es s2) : S.Steps s1 es s2 := by
  induction h with
  | single hs => exact .single hs
  | cons hs _ he ih => exact .cons hs ih he

theorem Plus.trans {S : Sem E F Ev} {s1 s2 s3 : S.St} {es1 es2 : List Ev}
    (h1 : S.Plus s1 es1 s2) (h2 : S.Plus s2 es2 s3) : S.Plus s1 (es1 ++ es2) s3 := by
  induction h1 with
  | single hs => exact .cons hs h2 rfl
  | cons hs _ he ih =>
    subst he
    exact .cons hs (ih h2) (List.append_assoc _ _ _)

theorem EndsWith.ofTerm {S : Sem E F Ev} {s s' : S.St} {es : List Ev} {k : End E F}
    (h : S.Term s es k s') : S.EndsWith s es k s' :=
  .intro (.refl s) h rfl

theorem EndsWith.prepend {S : Sem E F Ev} {s sm s' : S.St} {es0 es1 : List Ev} {k : End E F}
    (h1 : S.Steps s es0 sm) (h2 : S.EndsWith sm es1 k s') : S.EndsWith s (es0 ++ es1) k s' := by
  cases h2 with
  | intro hs ht he =>
    subst he
    exact .intro (h1.trans hs) ht (List.append_assoc _ _ _).symm

inductive Run (S : Sem E F Ev) : S.St → List (RunObs E Ev) → Prop where
  | steps {s s' : S.St} {es : List Ev} : S.Steps s es s' → Run S s (RunObs.evs es)
  | ends {s s' : S.St} {es : List Ev} {k : End E F} :
      S.EndsWith s es k s' → Run S s (RunObs.evs es ++ [k.obs])
  | resume {s sc s' : S.St} {es : List Ev} {q : E.Q} {r : Out (E.R q)}
      {o : List (RunObs E Ev)} :
      S.EndsWith s es (.call q) sc → S.afterCall q sc r s' → Run S s' o →
      Run S s (RunObs.evs es ++ .call q :: .answer q r :: o)

inductive Reach (S : Sem E F Ev) : S.St → Prop where
  | init {q : F.Q} {s : S.St} : S.accepts q → S.init q s → Reach S s
  | step {s s' : S.St} {es : List Ev} : Reach S s → S.step s es s' → Reach S s'
  | afterCall {s sc s' : S.St} {es : List Ev} {q : E.Q} {r : Out (E.R q)} :
      Reach S s → S.call s es q sc → S.afterCall q sc r s' → Reach S s'

def Enabled (S : Sem E F Ev) (s : S.St) : Prop :=
  (∃ es s', S.step s es s') ∨ (∃ es k s', S.Term s es k s')

structure Total (S : Sem E F Ev) : Prop where
  init_total : ∀ q, S.accepts q → ∃ s, S.init q s
  progress : ∀ s, S.Reach s → S.Enabled s
  receptive : ∀ s es q sc, S.Reach s → S.call s es q sc → ∀ r, ∃ s', S.afterCall q sc r s'

def absorbStep (P : UInt16 → Prop) (S : Sem E F Ev) : Option S.St → List Ev → Option S.St → Prop
  | some a, es, some b => S.step a es b
  | some a, es, none => ∃ q l, P l ∧ S.ret q a es (.undef l)
  | none, _, none => True
  | none, _, some _ => False

def absorbRet (S : Sem E F Ev) (q : F.Q) : Option S.St → List Ev → Out (F.R q) → Prop
  | some a, es, o => S.ret q a es o
  | none, _, _ => True

def absorbAbort (S : Sem E F Ev) : Option S.St → List Ev → UInt16 → Prop
  | some a, es, c => S.abort a es c
  | none, _, _ => True

def absorbCall (S : Sem E F Ev) : Option S.St → List Ev → E.Q → Option S.St → Prop
  | some a, es, q, some b => S.call a es q b
  | none, _, _, none => True
  | _, _, _, _ => False

def absorbAfterCall (S : Sem E F Ev) (q : E.Q) : Option S.St → Out (E.R q) → Option S.St → Prop
  | some a, r, some b => S.afterCall q a r b
  | none, _, none => True
  | _, _, _ => False

def absorbUB (P : UInt16 → Prop) (S : Sem E F Ev) : Sem E F Ev where
  St := Option S.St
  accepts := S.accepts
  init q s := ∃ s0, S.init q s0 ∧ s = some s0
  step := absorbStep P S
  ret := absorbRet S
  abort := absorbAbort S
  call := absorbCall S
  afterCall := absorbAfterCall S

def onDomain (D : F.Q → Prop) (S : Sem E F Ev) : Sem E F Ev where
  St := S.St
  accepts q := S.accepts q ∧ D q
  init q s := D q ∧ S.init q s
  step := S.step
  ret := S.ret
  abort := S.abort
  call := S.call
  afterCall := S.afterCall

section Domain

variable {S : Sem E F Ev} {D : F.Q → Prop}

theorem Steps.toDomain {s s' : S.St} {es : List Ev} (h : S.Steps s es s') :
    (S.onDomain D).Steps s es s' := by
  induction h with
  | refl s => exact .refl (S := S.onDomain D) s
  | cons hs _ he ih => exact .cons (S := S.onDomain D) hs ih he

theorem Steps.ofDomain {s s' : (S.onDomain D).St} {es : List Ev}
    (h : (S.onDomain D).Steps s es s') : S.Steps s es s' := by
  induction h with
  | refl s => exact .refl (S := S) s
  | cons hs _ he ih => exact .cons (S := S) hs ih he

theorem Plus.toDomain {s s' : S.St} {es : List Ev} (h : S.Plus s es s') :
    (S.onDomain D).Plus s es s' := by
  induction h with
  | single hs => exact .single (S := S.onDomain D) hs
  | cons hs _ he ih => exact .cons (S := S.onDomain D) hs ih he

theorem Term.toDomain {s s' : S.St} {es : List Ev} {k : End E F} (h : S.Term s es k s') :
    (S.onDomain D).Term s es k s' := by
  cases h with
  | ret h => exact .ret (S := S.onDomain D) h
  | abort h => exact .abort (S := S.onDomain D) h
  | call h => exact .call (S := S.onDomain D) h

theorem Term.ofDomain {s s' : (S.onDomain D).St} {es : List Ev} {k : End E F}
    (h : (S.onDomain D).Term s es k s') : S.Term s es k s' := by
  cases h with
  | ret h => exact .ret (S := S) h
  | abort h => exact .abort (S := S) h
  | call h => exact .call (S := S) h

theorem EndsWith.toDomain {s s' : S.St} {es : List Ev} {k : End E F}
    (h : S.EndsWith s es k s') : (S.onDomain D).EndsWith s es k s' := by
  cases h with
  | intro hs ht he => exact .intro (S := S.onDomain D) hs.toDomain ht.toDomain he

theorem EndsWith.ofDomain {s s' : (S.onDomain D).St} {es : List Ev} {k : End E F}
    (h : (S.onDomain D).EndsWith s es k s') : S.EndsWith s es k s' := by
  cases h with
  | intro hs ht he => exact .intro (S := S) hs.ofDomain ht.ofDomain he

theorem Run.ofDomain {s : (S.onDomain D).St} {o : List (RunObs E Ev)}
    (h : (S.onDomain D).Run s o) : S.Run s o := by
  induction h with
  | steps hs => exact .steps hs.ofDomain
  | ends he => exact .ends he.ofDomain
  | resume he ha _ ih => exact .resume (S := S) he.ofDomain ha ih

theorem Reach.ofDomain {s : (S.onDomain D).St} (h : (S.onDomain D).Reach s) : S.Reach s := by
  induction h with
  | init ha hi => exact .init ha.1 hi.2
  | step _ hs ih => exact .step (S := S) ih hs
  | afterCall _ hc ha ih => exact .afterCall (S := S) ih hc ha

theorem Total.onDomain (h : S.Total) (D : F.Q → Prop) : (S.onDomain D).Total where
  init_total q ha := by
    obtain ⟨s, hs⟩ := h.init_total q ha.1
    exact ⟨s, ha.2, hs⟩
  progress s hr := by
    rcases h.progress s hr.ofDomain with ⟨es, s', hs⟩ | ⟨es, k, s', ht⟩
    · exact .inl ⟨es, s', hs⟩
    · exact .inr ⟨es, k, s', ht.toDomain⟩
  receptive s es q sc hr hc r := h.receptive s es q sc hr.ofDomain hc r

end Domain

end Sem

structure SimUp {E F : Iface} {Ev : Type} (impl spec : Sem E F Ev) where
  Idx : Type
  ord : Idx → Idx → Prop
  wf : WellFounded ord
  R : Idx → impl.St → spec.St → Prop
  Rc : E.Q → impl.St → spec.St → Prop
  init_sim : ∀ q s1, impl.init q s1 → ∃ i s2, spec.init q s2 ∧ R i s1 s2
  step_sim : ∀ i s1 es s1' s2, R i s1 s2 → impl.step s1 es s1' →
    (∃ i' s2', spec.Plus s2 es s2' ∧ R i' s1' s2') ∨
    (es = [] ∧ ∃ i', ord i' i ∧ R i' s1' s2)
  ends_sim : ∀ i s1 es k s1' s2, R i s1 s2 → impl.Term s1 es k s1' →
    ∃ s2', spec.EndsWith s2 es k s2' ∧ (∀ q, k = .call q → Rc q s1' s2')
  after_call_sim : ∀ q s1 r s1' s2, Rc q s1 s2 → impl.afterCall q s1 r s1' →
    ∃ i s2', spec.afterCall q s2 r s2' ∧ R i s1' s2'

namespace SimUp

variable {E F : Iface} {Ev : Type}

theorem plus {impl spec : Sem E F Ev} (sim : SimUp impl spec)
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
      · exact .inl ⟨i', s2', hp1.trans hp2, hR'⟩
      · subst he2
        exact .inl ⟨i', s2m, by rw [List.append_nil]; exact hp1, hR'⟩
    · subst he1
      rcases ih hRm with ⟨i', s2', hp2, hR'⟩ | ⟨he2, i', hlt2, hR'⟩
      · exact .inl ⟨i', s2', hp2, hR'⟩
      · subst he2
        exact .inr ⟨rfl, i', Relation.TransGen.tail hlt2 hlt1, hR'⟩

theorem steps {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {i : sim.Idx} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev}
    (hR : sim.R i s1 s2) (hs : impl.Steps s1 es s1') :
    ∃ i' s2', spec.Steps s2 es s2' ∧ sim.R i' s1' s2' := by
  induction hs generalizing i s2 with
  | refl s => exact ⟨i, s2, .refl s2, hR⟩
  | cons hstep _ he ih =>
    subst he
    rcases sim.step_sim i _ _ _ s2 hR hstep with ⟨im, s2m, hp1, hRm⟩ | ⟨he1, im, _, hRm⟩
    · obtain ⟨i', s2', hst, hR'⟩ := ih hRm
      exact ⟨i', s2', hp1.toSteps.trans hst, hR'⟩
    · subst he1
      obtain ⟨i', s2', hst, hR'⟩ := ih hRm
      exact ⟨i', s2', hst, hR'⟩

theorem endsWith {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {i : sim.Idx} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev} {k : End E F}
    (hR : sim.R i s1 s2) (he : impl.EndsWith s1 es k s1') :
    ∃ s2', spec.EndsWith s2 es k s2' ∧ (∀ q, k = .call q → sim.Rc q s1' s2') := by
  cases he with
  | intro hs ht heq =>
    subst heq
    obtain ⟨i', s2m, hst, hRm⟩ := sim.steps hR hs
    obtain ⟨s2', hends, hrc⟩ := sim.ends_sim i' _ _ _ _ s2m hRm ht
    exact ⟨s2', .prepend hst hends, hrc⟩

theorem behav {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {q : F.Q} {s1 s1' : impl.St} {es : List Ev} {k : End E F}
    (hi : impl.init q s1) (he : impl.EndsWith s1 es k s1') :
    ∃ s2 s2', spec.init q s2 ∧ spec.EndsWith s2 es k s2' := by
  obtain ⟨i, s2, hi2, hR⟩ := sim.init_sim q s1 hi
  obtain ⟨s2', hends, _⟩ := sim.endsWith hR he
  exact ⟨s2, s2', hi2, hends⟩

theorem run {impl spec : Sem E F Ev} (sim : SimUp impl spec)
    {i : sim.Idx} {s1 : impl.St} {s2 : spec.St} {o : List (RunObs E Ev)}
    (hR : sim.R i s1 s2) (h : impl.Run s1 o) : spec.Run s2 o := by
  induction h generalizing i s2 with
  | steps hs =>
    obtain ⟨_, _, hs', _⟩ := sim.steps hR hs
    exact .steps hs'
  | ends he =>
    obtain ⟨_, he', _⟩ := sim.endsWith hR he
    exact .ends he'
  | resume he ha _ ih =>
    obtain ⟨sc2, he', hrc⟩ := sim.endsWith hR he
    obtain ⟨i', s2', ha', hR'⟩ := sim.after_call_sim _ _ _ _ _ (hrc _ rfl) ha
    exact .resume he' ha' (ih hR')

def ofClosed {F : Iface} {Ev : Type} {impl spec : Sem Iface.empty F Ev}
    (R : impl.St → spec.St → Prop)
    (init_sim : ∀ q s1, impl.init q s1 → ∃ s2, spec.init q s2 ∧ R s1 s2)
    (step_sim : ∀ s1 es s1' s2, R s1 s2 → impl.step s1 es s1' →
      ∃ s2', spec.Plus s2 es s2' ∧ R s1' s2')
    (ends_sim : ∀ s1 es k s1' s2, R s1 s2 → impl.Term s1 es k s1' →
      ∃ s2', spec.EndsWith s2 es k s2') : SimUp impl spec where
  Idx := Unit
  ord := noOrd
  wf := noOrd.wf
  R _ := R
  Rc q _ _ := q.elim
  init_sim q s1 h := by
    obtain ⟨s2, h2, hR⟩ := init_sim q s1 h
    exact ⟨(), s2, h2, hR⟩
  step_sim _ s1 es s1' s2 hR hs := by
    obtain ⟨s2', hp, hR'⟩ := step_sim s1 es s1' s2 hR hs
    exact .inl ⟨(), s2', hp, hR'⟩
  ends_sim _ s1 es k s1' s2 hR ht := by
    obtain ⟨s2', he⟩ := ends_sim s1 es k s1' s2 hR ht
    exact ⟨s2', he, fun q => q.elim⟩
  after_call_sim q := q.elim

def onDomain {impl spec : Sem E F Ev} (sim : SimUp impl spec) (D : F.Q → Prop) :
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

def refl (S : Sem E F Ev) : SimUp S S where
  Idx := Unit
  ord := noOrd
  wf := noOrd.wf
  R _ a b := b = a
  Rc _ a b := b = a
  init_sim q s1 h := ⟨(), s1, h, rfl⟩
  step_sim _ s1 es s1' s2 hR hs := by
    subst hR
    exact .inl ⟨(), s1', .single hs, rfl⟩
  ends_sim _ s1 es k s1' s2 hR ht := by
    subst hR
    exact ⟨s1', .ofTerm ht, fun _ _ => rfl⟩
  after_call_sim q s1 r s1' s2 hRc ha := by
    subst hRc
    exact ⟨(), s1', ha, rfl⟩

def trans {M1 M2 M3 : Sem E F Ev} (h12 : SimUp M1 M2) (h23 : SimUp M2 M3) : SimUp M1 M3 where
  Idx := h23.Idx × h12.Idx
  ord := Prod.Lex (TC h23.ord) (TC h12.ord)
  wf := (Prod.lex ⟨_, TC.wf h23.wf⟩ ⟨_, TC.wf h12.wf⟩).wf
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
    · rcases h23.plus hR23 hp2 with ⟨i23', s3', hp3, hR23'⟩ | ⟨he, i23', hlt23, hR23'⟩
      · exact .inl ⟨(i23', i12'), s3', hp3, s2', hR12', hR23'⟩
      · exact .inr ⟨he, (i23', i12'), .left _ _ hlt23, s2', hR12', hR23'⟩
    · exact .inr ⟨he, (idx.1, i12'), .right _ (.single hlt12), s2, hR12', hR23⟩
  ends_sim idx s1 es k s1' s3 hR ht := by
    obtain ⟨s2, hR12, hR23⟩ := hR
    obtain ⟨s2', hends2, hrc12⟩ := h12.ends_sim idx.2 s1 es k s1' s2 hR12 ht
    obtain ⟨s3', hends3, hrc23⟩ := h23.endsWith hR23 hends2
    exact ⟨s3', hends3, fun q hk => ⟨s2', hrc12 q hk, hrc23 q hk⟩⟩
  after_call_sim q s1 r s1' s3 hRc ha := by
    obtain ⟨s2, hRc12, hRc23⟩ := hRc
    obtain ⟨i12, s2', ha2, hR12⟩ := h12.after_call_sim q s1 r s1' s2 hRc12 ha
    obtain ⟨i23, s3', ha3, hR23⟩ := h23.after_call_sim q s2 r s2' s3 hRc23 ha2
    exact ⟨(i23, i12), s3', ha3, s2', hR12, hR23⟩

end SimUp

namespace Sem

variable {E F : Iface} {Ev : Type}

def absorbUB_intro (P : UInt16 → Prop) (S : Sem E F Ev) : SimUp S (S.absorbUB P) where
  Idx := Unit
  ord := noOrd
  wf := noOrd.wf
  R _ a b := b = some a
  Rc _ a b := b = some a
  init_sim q s1 h := ⟨(), some s1, ⟨s1, h, rfl⟩, rfl⟩
  step_sim _ s1 es s1' s2 hR hs := by
    subst hR
    exact .inl ⟨(), some s1', .single (S := S.absorbUB P) hs, rfl⟩
  ends_sim _ s1 es k s1' s2 hR ht := by
    subst hR
    cases ht with
    | ret h => exact ⟨some s1, .ofTerm (.ret (S := S.absorbUB P) h), fun _ hk => by cases hk⟩
    | abort h => exact ⟨some s1, .ofTerm (.abort (S := S.absorbUB P) h), fun _ hk => by cases hk⟩
    | call h => exact ⟨some s1', .ofTerm (.call (S := S.absorbUB P) h), fun _ _ => rfl⟩
  after_call_sim q s1 r s1' s2 hRc ha := by
    subst hRc
    exact ⟨(), some s1', ha, rfl⟩

def absorbUB_mono {P P' : UInt16 → Prop} (hP : ∀ l, P l → P' l) (S : Sem E F Ev) :
    SimUp (S.absorbUB P) (S.absorbUB P') where
  Idx := Unit
  ord := noOrd
  wf := noOrd.wf
  R _ a b := b = a ∨ b = none
  Rc _ a b := b = a ∨ b = none
  init_sim q s1 h := ⟨(), s1, h, .inl rfl⟩
  step_sim _ s1 es s1' s2 hR hs := by
    rcases hR with hR | hR
    · subst s2
      refine .inl ⟨(), s1', .single (S := S.absorbUB P') ?_, .inl rfl⟩
      cases s1 with
      | none => cases s1' with
        | none => exact True.intro
        | some b => exact hs.elim
      | some a =>
        cases s1' with
        | some b => exact hs
        | none =>
          obtain ⟨q, l, hl, hret⟩ := hs
          exact ⟨q, l, hP l hl, hret⟩
    · subst s2
      exact .inl ⟨(), none, .single (S := S.absorbUB P') (s1 := none) (s2 := none) True.intro,
        .inr rfl⟩
  ends_sim _ s1 es k s1' s2 hR ht := by
    rcases hR with hR | hR
    · subst s2
      cases ht with
      | ret h => exact ⟨s1, .ofTerm (.ret (S := S.absorbUB P') h), fun _ hk => by cases hk⟩
      | abort h => exact ⟨s1, .ofTerm (.abort (S := S.absorbUB P') h), fun _ hk => by cases hk⟩
      | call h => exact ⟨s1', .ofTerm (.call (S := S.absorbUB P') h), fun _ _ => .inl rfl⟩
    · subst s2
      cases ht with
      | ret h =>
        exact ⟨none, .ofTerm (.ret (S := S.absorbUB P') (s := none) True.intro),
          fun _ hk => by cases hk⟩
      | abort h =>
        exact ⟨none, .ofTerm (.abort (S := S.absorbUB P') (s := none) True.intro),
          fun _ hk => by cases hk⟩
      | call h =>
        exact ⟨none, .ofTerm (.call (S := S.absorbUB P') (s := none) (s' := none) True.intro),
          fun _ _ => .inr rfl⟩
  after_call_sim q s1 r s1' s2 hRc ha := by
    rcases hRc with hRc | hRc
    · subst s2
      exact ⟨(), s1', ha, .inl rfl⟩
    · subst s2
      exact ⟨(), none, True.intro, .inr rfl⟩

end Sem

def SimUp.absorbUB {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
    (sim : SimUp impl spec) (P : UInt16 → Prop) : SimUp impl (spec.absorbUB P) :=
  sim.trans (Sem.absorbUB_intro P spec)

structure Refines {E F : Iface} {Ev : Type} (impl spec : Sem E F Ev) : Prop where
  total : impl.Total
  accepts_mono : ∀ q, spec.accepts q → impl.accepts q
  sim : Nonempty (SimUp impl spec)

namespace Refines

variable {E F : Iface} {Ev : Type}

theorem ofSim {impl spec : Sem E F Ev} (ht : impl.Total)
    (hacc : ∀ q, spec.accepts q → impl.accepts q) (sim : SimUp impl spec) : Refines impl spec :=
  ⟨ht, hacc, ⟨sim⟩⟩

theorem refl {S : Sem E F Ev} (h : S.Total) : Refines S S :=
  ⟨h, fun _ ha => ha, ⟨SimUp.refl S⟩⟩

theorem trans {M1 M2 M3 : Sem E F Ev} (h12 : Refines M1 M2) (h23 : Refines M2 M3) :
    Refines M1 M3 :=
  ⟨h12.total, fun q ha => h12.accepts_mono q (h23.accepts_mono q ha),
    h12.sim.elim fun a => h23.sim.elim fun b => ⟨a.trans b⟩⟩

theorem absorbUB {impl spec : Sem E F Ev} (h : Refines impl spec) (P : UInt16 → Prop) :
    Refines impl (spec.absorbUB P) :=
  ⟨h.total, h.accepts_mono, h.sim.elim fun a => ⟨a.absorbUB P⟩⟩

theorem absorbUB_mono {impl spec : Sem E F Ev} {P P' : UInt16 → Prop}
    (hP : ∀ l, P l → P' l) (h : Refines impl (spec.absorbUB P)) :
    Refines impl (spec.absorbUB P') :=
  ⟨h.total, h.accepts_mono, h.sim.elim fun a => ⟨a.trans (Sem.absorbUB_mono hP spec)⟩⟩

theorem onDomain {impl spec : Sem E F Ev} (h : Refines impl spec) (D : F.Q → Prop) :
    Refines (impl.onDomain D) (spec.onDomain D) :=
  ⟨h.total.onDomain D, fun q ha => ⟨h.accepts_mono q ha.1, ha.2⟩,
    h.sim.elim fun a => ⟨a.onDomain D⟩⟩

theorem accepted_init {impl spec : Sem E F Ev} (h : Refines impl spec) {q : F.Q}
    (ha : spec.accepts q) : ∃ s1 s2, impl.init q s1 ∧ spec.init q s2 := by
  obtain ⟨s1, h1⟩ := h.total.init_total q (h.accepts_mono q ha)
  obtain ⟨sim⟩ := h.sim
  obtain ⟨_, s2, h2, _⟩ := sim.init_sim q s1 h1
  exact ⟨s1, s2, h1, h2⟩

end Refines

end KayoPrelude
