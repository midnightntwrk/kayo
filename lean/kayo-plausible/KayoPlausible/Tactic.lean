module

public import KayoPlausible.Relational
public meta import KayoPlausible.Relational
public import KayoPrelude.RefineLayer
public meta import Lean.Elab.Tactic
public meta import Lean.Elab.Command
public meta import Lean.Elab.GuardMsgs
public meta import Lean.Compiler.Options

@[expose] public section
namespace KayoPlausible

open KayoPrelude

structure ExecSem (St Ev K : Type) where
  step : St → Option (List Ev × St)
  term : St → Option (List Ev × K × St) := fun _ => none

namespace ExecSem

variable {St Ev K : Type}

def plus [BEq Ev] [LawfulBEq Ev] (m : ExecSem St Ev K) (ok : St → Bool) :
    Nat → St → List Ev → Option Bool
  | 0, _, _ => none
  | fuel + 1, s, es =>
    match m.step s with
    | none => some false
    | some (es1, s') =>
      match es1.isPrefixOf? es with
      | none => some false
      | some rest => if rest.isEmpty && ok s' then some true else m.plus ok fuel s' rest

def ends (m : ExecSem St Ev K) : Nat → St → Option (Option (List Ev × K × St))
  | 0, _ => none
  | fuel + 1, s =>
    match m.term s with
    | some e => some (some e)
    | none =>
      match m.step s with
      | none => some none
      | some (es0, s') => (m.ends fuel s').map (·.map fun (es, k, t) => (es0 ++ es, k, t))

def sameEnd [BEq Ev] [LawfulBEq Ev] [BEq K] [LawfulBEq K] {A B : Type} (b : ExecSem B Ev K)
    (relCall : K → A → B → Bool) (fuel : Nat) (e : List Ev × K × A) (t : B) : Option Bool :=
  match b.ends fuel t with
  | none => none
  | some none => some false
  | some (some (es, k, t')) => some (e.1 == es && e.2.1 == k && relCall k e.2.2 t')

theorem isPrefixOf?_append {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {l₁ l₂ t : List α}, l₁.isPrefixOf? l₂ = some t → l₂ = l₁ ++ t
  | [], _, _, h => by simpa [List.isPrefixOf?] using h
  | _ :: _, [], _, h => by simp [List.isPrefixOf?] at h
  | x :: l₁, y :: l₂, t, h => by
    simp only [List.isPrefixOf?] at h
    split at h
    · rename_i hxy
      rw [eq_of_beq hxy, isPrefixOf?_append h]
      rfl
    · cases h

theorem isPrefixOf?_self_append {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l t : List α), l.isPrefixOf? (l ++ t) = some t
  | [], _ => by simp [List.isPrefixOf?]
  | _ :: l, t => by simp [List.isPrefixOf?, isPrefixOf?_self_append l t]

/--
The fields `step` and `term` justify a `some true` verdict.
The `_complete` fields exclude a model that answers `none` on a state where `S` has a transition.
Determinism of `S` is not part of this contract: each `_refute` theorem takes `S.Det`.
-/
structure Sound {E F : Iface} (S : Sem E F Ev) (m : ExecSem S.St Ev (End E F)) : Prop where
  step : ∀ {s es s'}, m.step s = some (es, s') → S.step s es s'
  term : ∀ {s es k s'}, m.term s = some (es, k, s') → S.Term s es k s'
  step_complete : ∀ {s es s'}, S.step s es s' → (m.step s).isSome = true
  term_complete : ∀ {s es k s'}, S.Term s es k s' → (m.term s).isSome = true

section Sound

variable {E F : Iface} {S : Sem E F Ev} {m : ExecSem S.St Ev (End E F)}

theorem plus_sound [BEq Ev] [LawfulBEq Ev] (h : m.Sound S) (ok : S.St → Bool) :
    ∀ fuel s es, m.plus ok fuel s es = some true → ∃ s', S.Plus s es s' ∧ ok s' = true
  | 0, _, _, hp => by simp [plus] at hp
  | fuel + 1, s, es, hp => by
    simp only [plus] at hp
    split at hp
    · cases hp
    · rename_i es1 s' hs
      split at hp
      · cases hp
      · rename_i rest hpre
        have he := isPrefixOf?_append hpre
        split at hp
        · rename_i hok
          simp at hok
          refine ⟨s', ?_, hok.2⟩
          rw [he, hok.1, List.append_nil]
          exact .single (h.step hs)
        · obtain ⟨t, ht, hokt⟩ := plus_sound h ok fuel s' rest hp
          exact ⟨t, .cons (h.step hs) ht he, hokt⟩

theorem ends_sound (h : m.Sound S) :
    ∀ fuel s {es k s'}, m.ends fuel s = some (some (es, k, s')) → S.EndsWith s es k s'
  | 0, _, _, _, _, he => by simp [ends] at he
  | fuel + 1, s, es, k, s', he => by
    simp only [ends] at he
    split at he
    · rename_i e ht
      cases he
      exact .ofTerm (h.term ht)
    · split at he
      · cases he
      · rename_i es0 t hs
        match hr : m.ends fuel t, he with
        | none, he => simp at he
        | some none, he => simp at he
        | some (some (es1, k1, t1)), he =>
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          exact .prepend (.single (h.step hs)) (ends_sound h fuel t hr)

theorem sameEnd_sound [BEq Ev] [LawfulBEq Ev] [BEq (End E F)] [LawfulBEq (End E F)] {A : Type}
    (h : m.Sound S) {relCall : End E F → A → S.St → Bool} {fuel : Nat}
    {e : List Ev × End E F × A} {t : S.St} (hs : sameEnd m relCall fuel e t = some true) :
    ∃ t', S.EndsWith t e.1 e.2.1 t' ∧ relCall e.2.1 e.2.2 t' = true := by
  unfold sameEnd at hs
  split at hs
  · cases hs
  · cases hs
  · rename_i es k t' hr
    simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨rfl, rfl⟩, hc⟩ := hs
    exact ⟨t', ends_sound h fuel t hr, hc⟩

theorem Sound.no_step (h : m.Sound S) {s s' : S.St} {es : List Ev} (hn : m.step s = none) :
    ¬ S.step s es s' := fun hs => by
  simpa [hn] using h.step_complete hs

theorem Sound.no_term (h : m.Sound S) {s s' : S.St} {es : List Ev} {k : End E F}
    (hn : m.term s = none) : ¬ S.Term s es k s' := fun ht => by
  simpa [hn] using h.term_complete ht

theorem Sound.step_exact (h : m.Sound S) (hd : S.Det) {s s' : S.St} {es : List Ev}
    (hs : S.step s es s') : m.step s = some (es, s') := by
  cases hm : m.step s with
  | none => exact (h.no_step hm hs).elim
  | some p =>
    obtain ⟨he, ht⟩ := hd.step_det _ _ _ _ _ (h.step (es := p.1) (s' := p.2) hm) hs
    rw [← he, ← ht]

theorem Sound.term_exact (h : m.Sound S) (hd : S.Det) {s s' : S.St} {es : List Ev} {k : End E F}
    (ht : S.Term s es k s') : m.term s = some (es, k, s') := by
  cases hm : m.term s with
  | none => exact (h.no_term hm ht).elim
  | some p =>
    obtain ⟨he, hk, hs⟩ :=
      hd.term_det _ _ _ _ _ _ _ (h.term (es := p.1) (k := p.2.1) (s' := p.2.2) hm) ht
    rw [← he, ← hk, ← hs]

theorem plus_refute [BEq Ev] [LawfulBEq Ev] (h : m.Sound S) (hd : S.Det) (ok : S.St → Bool) :
    ∀ fuel s es, m.plus ok fuel s es = some false → ¬ ∃ s', S.Plus s es s' ∧ ok s' = true
  | 0, _, _, hp => by simp [plus] at hp
  | fuel + 1, s, es, hp => by
    intro ⟨t, ht, hokt⟩
    simp only [plus] at hp
    split at hp
    · rename_i hn
      cases ht with
      | single hst => exact h.no_step hn hst
      | cons hst _ _ => exact h.no_step hn hst
    · rename_i es1 s' hs
      have first : ∀ {e1 : List Ev} {s1 : S.St}, S.step s e1 s1 → es1 = e1 ∧ s' = s1 :=
        fun hst => Prod.mk.inj (Option.some.inj (hs.symm.trans (h.step_exact hd hst)))
      split at hp
      · rename_i hpre
        have stuck : ∀ {e1 es2 : List Ev} {s1 : S.St}, S.step s e1 s1 → es = e1 ++ es2 → False := by
          intro e1 es2 s1 hst he
          rw [he, ← (first hst).1, isPrefixOf?_self_append] at hpre
          cases hpre
        cases ht with
        | single hst => exact stuck hst (List.append_nil _).symm
        | cons hst _ he => exact stuck hst he
      · rename_i rest hpre
        have he := isPrefixOf?_append hpre
        split at hp
        · cases hp
        · rename_i hok
          cases ht with
          | single hst =>
            obtain ⟨hE, hS⟩ := first hst
            rw [hE] at he
            have hr : rest = [] := by simpa using he
            exact hok (by simp [hr, hS, hokt])
          | cons hst hpl he2 =>
            obtain ⟨hE, hS⟩ := first hst
            rw [he2, ← hE] at he
            rw [← hS, List.append_cancel_left he] at hpl
            exact plus_refute h hd ok fuel s' rest hp ⟨t, hpl, hokt⟩

theorem ends_none (h : m.Sound S) (hd : S.Det) :
    ∀ fuel s, m.ends fuel s = some none → ¬ ∃ es k s', S.EndsWith s es k s'
  | 0, _, he => by simp [ends] at he
  | fuel + 1, s, he => by
    intro ⟨es, k, s', hw⟩
    simp only [ends] at he
    split at he
    · cases he
    · rename_i hnt
      cases hw with
      | intro hst hterm _ =>
        split at he
        · rename_i hn
          cases hst with
          | refl => exact h.no_term hnt hterm
          | cons h1 _ _ => exact h.no_step hn h1
        · rename_i es0 t hs
          cases hst with
          | refl => exact h.no_term hnt hterm
          | cons h1 hrest _ =>
            have ht := (Prod.mk.inj (Option.some.inj (hs.symm.trans (h.step_exact hd h1)))).2
            rw [← ht] at hrest
            match hr : m.ends fuel t, he with
            | none, he => simp at he
            | some (some _), he => simp at he
            | some none, _ => exact ends_none h hd fuel t hr ⟨_, _, _, .intro hrest hterm rfl⟩

/--
The refuted diagram applies `relCall` to every end kind.
It equals `ends_sim` only when `relCall` is `true` on `.ret` and `.abort` ends.
-/
theorem sameEnd_refute [BEq Ev] [LawfulBEq Ev] [BEq (End E F)] [LawfulBEq (End E F)] {A : Type}
    (h : m.Sound S) (hd : S.Det) {relCall : End E F → A → S.St → Bool} {fuel : Nat}
    {e : List Ev × End E F × A} {t : S.St} (hs : sameEnd m relCall fuel e t = some false) :
    ¬ ∃ t', S.EndsWith t e.1 e.2.1 t' ∧ relCall e.2.1 e.2.2 t' = true := by
  intro ⟨t', hw, hc⟩
  unfold sameEnd at hs
  split at hs
  · cases hs
  · rename_i hr
    exact ends_none h hd fuel t hr ⟨_, _, _, hw⟩
  · rename_i es k t2 hr
    obtain ⟨h1, h2, h3⟩ := hd.endsWith_unique hw (ends_sound h fuel t hr)
    rw [h2, h3] at hc
    simp [h1, h2, hc] at hs

end Sound

end ExecSem

structure SimUpCheck (I S Ev K : Type) where
  impl : ExecSem I Ev K
  spec : ExecSem S Ev K
  rel : I → S → Bool
  relCall : K → I → S → Bool := fun _ _ _ => true
  measure : I → Nat := fun _ => 0

structure SimDownCheck (I S Ev K : Type) where
  impl : ExecSem I Ev K
  spec : ExecSem S Ev K
  rel : S → I → Bool
  relCall : K → S → I → Bool := fun _ _ _ => true

variable {I S Ev K : Type}

def SimUpCheck.step [BEq Ev] [LawfulBEq Ev] (c : SimUpCheck I S Ev K) (fuel : Nat) (s1 : I)
    (s2 : S) : Option Bool :=
  if !c.rel s1 s2 then none else
    match c.impl.step s1 with
    | none => none
    | some (es, s1') =>
      if es.isEmpty && c.measure s1' < c.measure s1 && c.rel s1' s2 then some true
      else c.spec.plus (c.rel s1') fuel s2 es

def SimUpCheck.ends [BEq Ev] [LawfulBEq Ev] [BEq K] [LawfulBEq K] (c : SimUpCheck I S Ev K)
    (fuel : Nat) (s1 : I) (s2 : S) : Option Bool :=
  if !c.rel s1 s2 then none else
    match c.impl.term s1 with
    | none => none
    | some e => ExecSem.sameEnd c.spec c.relCall fuel e s2

def SimDownCheck.ends [BEq Ev] [LawfulBEq Ev] [BEq K] [LawfulBEq K] (c : SimDownCheck I S Ev K)
    (fuel : Nat) (s2 : S) (s1 : I) : Option Bool :=
  if !c.rel s2 s1 then none else
    match c.spec.ends fuel s2 with
    | some (some e) => ExecSem.sameEnd c.impl c.relCall fuel e s1
    | _ => none

section Sound

variable {E F : Iface} {Ev : Type} [BEq Ev] [LawfulBEq Ev] {impl spec : Sem E F Ev}

theorem SimUpCheck.step_sound {c : SimUpCheck impl.St spec.St Ev (End E F)}
    (h : c.spec.Sound spec) {fuel : Nat} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev}
    (hs : c.impl.step s1 = some (es, s1')) (hc : c.step fuel s1 s2 = some true) :
    (∃ s2', spec.Plus s2 es s2' ∧ c.rel s1' s2' = true) ∨
      (es = [] ∧ c.measure s1' < c.measure s1 ∧ c.rel s1' s2 = true) := by
  unfold SimUpCheck.step at hc
  split at hc
  · cases hc
  · simp only [hs] at hc
    split at hc
    · rename_i hok
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hok
      exact .inr ⟨hok.1.1, hok.1.2, hok.2⟩
    · exact .inl (ExecSem.plus_sound h _ fuel s2 es hc)

theorem SimUpCheck.step_refute {c : SimUpCheck impl.St spec.St Ev (End E F)}
    (h : c.spec.Sound spec) (hd : spec.Det) {fuel : Nat} {s1 s1' : impl.St} {s2 : spec.St}
    {es : List Ev} (hs : c.impl.step s1 = some (es, s1')) (hc : c.step fuel s1 s2 = some false) :
    ¬ ((∃ s2', spec.Plus s2 es s2' ∧ c.rel s1' s2' = true) ∨
      (es = [] ∧ c.measure s1' < c.measure s1 ∧ c.rel s1' s2 = true)) := by
  unfold SimUpCheck.step at hc
  split at hc
  · cases hc
  · simp only [hs] at hc
    split at hc
    · cases hc
    · rename_i hok
      intro hor
      rcases hor with hpl | ⟨he, hm, hr⟩
      · exact ExecSem.plus_refute h hd _ fuel s2 es hc hpl
      · exact hok (by simp [he, hm, hr])

theorem SimUpCheck.ends_sound [BEq (End E F)] [LawfulBEq (End E F)]
    {c : SimUpCheck impl.St spec.St Ev (End E F)}
    (h : c.spec.Sound spec) {fuel : Nat} {s1 s1' : impl.St} {s2 : spec.St} {es : List Ev}
    {k : End E F} (ht : c.impl.term s1 = some (es, k, s1')) (hc : c.ends fuel s1 s2 = some true) :
    ∃ s2', spec.EndsWith s2 es k s2' ∧ c.relCall k s1' s2' = true := by
  unfold SimUpCheck.ends at hc
  split at hc
  · cases hc
  · simp only [ht] at hc
    exact ExecSem.sameEnd_sound h hc

/--
The refuted diagram applies `relCall` to every end kind.
It equals `SimUp.ends_sim` only when `relCall` is `true` on `.ret` and `.abort` ends.
-/
theorem SimUpCheck.ends_refute [BEq (End E F)] [LawfulBEq (End E F)]
    {c : SimUpCheck impl.St spec.St Ev (End E F)}
    (h : c.spec.Sound spec) (hd : spec.Det) {fuel : Nat} {s1 s1' : impl.St} {s2 : spec.St}
    {es : List Ev} {k : End E F} (ht : c.impl.term s1 = some (es, k, s1'))
    (hc : c.ends fuel s1 s2 = some false) :
    ¬ ∃ s2', spec.EndsWith s2 es k s2' ∧ c.relCall k s1' s2' = true := by
  unfold SimUpCheck.ends at hc
  split at hc
  · cases hc
  · simp only [ht] at hc
    exact ExecSem.sameEnd_refute h hd hc

theorem SimDownCheck.ends_sound [BEq (End E F)] [LawfulBEq (End E F)]
    {c : SimDownCheck impl.St spec.St Ev (End E F)}
    (h : c.impl.Sound impl) {fuel : Nat} {s1 : impl.St} {s2 s2' : spec.St} {es : List Ev}
    {k : End E F} (he : c.spec.ends fuel s2 = some (some (es, k, s2')))
    (hc : c.ends fuel s2 s1 = some true) :
    ∃ s1', impl.EndsWith s1 es k s1' ∧ c.relCall k s2' s1' = true := by
  unfold SimDownCheck.ends at hc
  split at hc
  · cases hc
  · simp only [he] at hc
    exact ExecSem.sameEnd_sound h hc

/--
The refuted diagram applies `relCall` to every end kind.
It equals `SimDown.ends_sim` only when `relCall` is `true` on `.ret` and `.abort` ends.
-/
theorem SimDownCheck.ends_refute [BEq (End E F)] [LawfulBEq (End E F)]
    {c : SimDownCheck impl.St spec.St Ev (End E F)}
    (h : c.impl.Sound impl) (hd : impl.Det) {fuel : Nat} {s1 : impl.St} {s2 s2' : spec.St}
    {es : List Ev} {k : End E F} (he : c.spec.ends fuel s2 = some (some (es, k, s2')))
    (hc : c.ends fuel s2 s1 = some false) :
    ¬ ∃ s1', impl.EndsWith s1 es k s1' ∧ c.relCall k s2' s1' = true := by
  unfold SimDownCheck.ends at hc
  split at hc
  · cases hc
  · simp only [he] at hc
    exact ExecSem.sameEnd_refute h hd hc

end Sound

structure ExecCrashModel (St Disk Rec Ev : Type) where
  enabled : St → Bool
  crash : St → Option Disk
  recoverStart : Disk → Option Rec
  recoverStep : Rec → Option (List Ev × Rec) := fun _ => none
  recoverCrash : Rec → Option Disk
  recoverDone : Rec → Option (List Ev × St)

def ExecSem.enabled {St Ev K : Type} (m : ExecSem St Ev K) (s : St) : Bool :=
  (m.step s).isSome || (m.term s).isSome

def ExecCrashModel.recEnabled {St Disk Rec Ev : Type} (m : ExecCrashModel St Disk Rec Ev)
    (r : Rec) : Bool :=
  (m.recoverStep r).isSome || (m.recoverDone r).isSome

def ExecCrashModel.atomic {St Disk Ev : Type} (enabled : St → Bool) (crash : St → Option Disk)
    (recover : Disk → Option (List Ev × St)) : ExecCrashModel St Disk Disk Ev where
  enabled := enabled
  crash := crash
  recoverStart := some
  recoverCrash := some
  recoverDone := recover

structure CrashSimCheck (I S Di Ds Ri Rs Ev : Type) where
  impl : ExecCrashModel I Di Ri Ev
  spec : ExecCrashModel S Ds Rs Ev
  rel : I → S → Bool
  relDisk : Di → Ds → Bool
  relRec : Ri → Rs → Bool
  measure : Ri → Nat := fun _ => 0

namespace CrashSimCheck

variable {Di Ds Ri Rs : Type}

def crash (c : CrashSimCheck I S Di Ds Ri Rs Ev) (s1 : I) (s2 : S) : Option Bool :=
  if !c.rel s1 s2 || !c.impl.enabled s1 then none else
    match c.impl.crash s1 with
    | none => none
    | some d1 =>
      match c.spec.crash s2 with
      | none => some false
      | some d2 => some (c.spec.enabled s2 && c.relDisk d1 d2)

def run [BEq Ev] [LawfulBEq Ev] (c : CrashSimCheck I S Di Ds Ri Rs Ev) :
    Nat → List Nat → (Di × Ds) ⊕ (Ri × Rs) → Option Bool
  | 0, _, _ => none
  | fuel + 1, crashes, .inl (d1, d2) =>
    match c.impl.recoverStart d1 with
    | none => none
    | some r1 =>
      match c.spec.recoverStart d2 with
      | none => some false
      | some r2 => if c.relRec r1 r2 then c.run fuel crashes (.inr (r1, r2)) else some false
  | fuel + 1, crashes, .inr (r1, r2) =>
    match crashes with
    | 0 :: crashes =>
      if !c.impl.recEnabled r1 then none else
        match c.impl.recoverCrash r1 with
        | none => none
        | some d1 =>
          match c.spec.recoverCrash r2 with
          | none => some false
          | some d2 =>
            if c.spec.recEnabled r2 && c.relDisk d1 d2 then c.run fuel crashes (.inl (d1, d2))
            else some false
    | crashes =>
      match c.impl.recoverDone r1 with
      | some (es, s1) =>
        match c.spec.recoverDone r2 with
        | none => some false
        | some (es2, s2) => some (es == es2 && c.rel s1 s2)
      | none =>
        match c.impl.recoverStep r1 with
        | none => none
        | some (es, r1') =>
          if es.isEmpty && c.measure r1' < c.measure r1 && c.relRec r1' r2 then
            c.run fuel (crashes.modifyHead (· - 1)) (.inr (r1', r2))
          else
            match c.spec.recoverStep r2 with
            | none => some false
            | some (es2, r2') =>
              if es == es2 && c.relRec r1' r2' then
                c.run fuel (crashes.modifyHead (· - 1)) (.inr (r1', r2'))
              else some false

def recover [BEq Ev] [LawfulBEq Ev] (c : CrashSimCheck I S Di Ds Ri Rs Ev) (fuel : Nat)
    (crashes : List Nat) (d1 : Di) (d2 : Ds) : Option Bool :=
  if !c.relDisk d1 d2 then none else c.run fuel crashes (.inl (d1, d2))

end CrashSimCheck

theorem ExecSem.enabled_sound {E F : Iface} {Ev : Type} {S : Sem E F Ev}
    {m : ExecSem S.St Ev (End E F)} (h : m.Sound S) {s : S.St} (he : m.enabled s = true) :
    S.Enabled s := by
  unfold ExecSem.enabled at he
  cases hs : m.step s with
  | some p => exact .inl ⟨p.1, p.2, h.step hs⟩
  | none =>
    cases ht : m.term s with
    | some p => exact .inr ⟨p.1, p.2.1, p.2.2, h.term ht⟩
    | none => simp [hs, ht] at he

theorem ExecSem.enabled_complete {E F : Iface} {Ev : Type} {S : Sem E F Ev}
    {m : ExecSem S.St Ev (End E F)} (h : m.Sound S) {s : S.St} (he : S.Enabled s) :
    m.enabled s = true := by
  unfold ExecSem.enabled
  rcases he with ⟨_, _, hs⟩ | ⟨_, _, _, ht⟩
  · simp [h.step_complete hs]
  · simp [h.term_complete ht]

/--
The first six fields justify a `some true` verdict.
The `_complete` fields exclude a model that answers `none` or `false` where `S` or `C` has a transition.
Determinism of `C` is not part of this contract: each `_refute` theorem takes `CrashDet`.
-/
structure ExecCrashModel.Sound {E F : Iface} {Ev : Type} (S : Sem E F Ev)
    (C : CrashModel S.St Ev) (m : ExecCrashModel S.St C.Disk C.Rec Ev) : Prop where
  enabled : ∀ {s}, m.enabled s = true → S.Enabled s
  crash : ∀ {s d}, m.crash s = some d → C.crash s d
  recoverStart : ∀ {d r}, m.recoverStart d = some r → C.recoverStart d r
  recoverStep : ∀ {r es r'}, m.recoverStep r = some (es, r') → C.recoverStep r es r'
  recoverCrash : ∀ {r d}, m.recoverCrash r = some d → C.recoverCrash r d
  recoverDone : ∀ {r es s}, m.recoverDone r = some (es, s) → C.recoverDone r es s
  enabled_complete : ∀ {s}, S.Enabled s → m.enabled s = true
  crash_complete : ∀ {s d}, C.crash s d → (m.crash s).isSome = true
  recoverStart_complete : ∀ {d r}, C.recoverStart d r → (m.recoverStart d).isSome = true
  recoverStep_complete : ∀ {r es r'}, C.recoverStep r es r' → (m.recoverStep r).isSome = true
  recoverCrash_complete : ∀ {r d}, C.recoverCrash r d → (m.recoverCrash r).isSome = true
  recoverDone_complete : ∀ {r es s}, C.recoverDone r es s → (m.recoverDone r).isSome = true

structure CrashDet {St Ev : Type} (C : CrashModel St Ev) : Prop where
  crash_det : ∀ {s d1 d2}, C.crash s d1 → C.crash s d2 → d1 = d2
  recoverStart_det : ∀ {d r1 r2}, C.recoverStart d r1 → C.recoverStart d r2 → r1 = r2
  recoverStep_det : ∀ {r es1 r1 es2 r2}, C.recoverStep r es1 r1 → C.recoverStep r es2 r2 →
    es1 = es2 ∧ r1 = r2
  recoverCrash_det : ∀ {r d1 d2}, C.recoverCrash r d1 → C.recoverCrash r d2 → d1 = d2
  recoverDone_det : ∀ {r es1 s1 es2 s2}, C.recoverDone r es1 s1 → C.recoverDone r es2 s2 →
    es1 = es2 ∧ s1 = s2

section CrashSound

variable {E F : Iface} {Ev : Type} {impl spec : Sem E F Ev}
variable {Ci : CrashModel impl.St Ev} {Cs : CrashModel spec.St Ev}

theorem ExecCrashModel.Sound.recEnabled {S : Sem E F Ev} {C : CrashModel S.St Ev}
    {m : ExecCrashModel S.St C.Disk C.Rec Ev} (h : m.Sound S C) {r : C.Rec}
    (he : m.recEnabled r = true) : C.RecEnabled r := by
  unfold ExecCrashModel.recEnabled at he
  cases hs : m.recoverStep r with
  | some p => exact .inl ⟨p.1, p.2, h.recoverStep hs⟩
  | none =>
    cases hd : m.recoverDone r with
    | some p => exact .inr ⟨p.1, p.2, h.recoverDone hd⟩
    | none => simp [hs, hd] at he

theorem ExecCrashModel.Sound.recEnabled_complete {S : Sem E F Ev} {C : CrashModel S.St Ev}
    {m : ExecCrashModel S.St C.Disk C.Rec Ev} (h : m.Sound S C) {r : C.Rec}
    (he : C.RecEnabled r) : m.recEnabled r = true := by
  unfold ExecCrashModel.recEnabled
  rcases he with ⟨_, _, hs⟩ | ⟨_, _, hd⟩
  · simp [h.recoverStep_complete hs]
  · simp [h.recoverDone_complete hd]

theorem CrashSimCheck.crash_sound
    {c : CrashSimCheck impl.St spec.St Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev}
    (h : c.spec.Sound spec Cs) {s1 : impl.St} {s2 : spec.St} {d1 : Ci.Disk}
    (hd : c.impl.crash s1 = some d1) (hc : c.crash s1 s2 = some true) :
    ∃ d2, spec.Enabled s2 ∧ Cs.crash s2 d2 ∧ c.relDisk d1 d2 = true := by
  unfold CrashSimCheck.crash at hc
  split at hc
  · cases hc
  · simp only [hd] at hc
    split at hc
    · cases hc
    · rename_i d2 hd2
      simp only [Option.some.injEq, Bool.and_eq_true] at hc
      exact ⟨d2, h.enabled hc.1, h.crash hd2, hc.2⟩

theorem CrashSimCheck.crash_refute
    {c : CrashSimCheck impl.St spec.St Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev}
    (h : c.spec.Sound spec Cs) (hd : CrashDet Cs) {s1 : impl.St} {s2 : spec.St} {d1 : Ci.Disk}
    (hd1 : c.impl.crash s1 = some d1) (hc : c.crash s1 s2 = some false) :
    ¬ ∃ d2, spec.Enabled s2 ∧ Cs.crash s2 d2 ∧ c.relDisk d1 d2 = true := by
  intro ⟨d2, hen, hcr, hrel⟩
  unfold CrashSimCheck.crash at hc
  split at hc
  · cases hc
  · simp only [hd1] at hc
    split at hc
    · rename_i hn
      simpa [hn] using h.crash_complete hcr
    · rename_i d2' hd2
      rw [← hd.crash_det (h.crash hd2) hcr] at hrel
      simp [h.enabled_complete hen, hrel] at hc

def CrashSimCheck.implAt {I Di Ds Ri Rs : Type} : (Di × Ds) ⊕ (Ri × Rs) → CrashSt I Di Ri
  | .inl (d1, _) => .down d1
  | .inr (r1, _) => .recovering r1

def CrashSimCheck.specAt {S Di Ds Ri Rs : Type} : (Di × Ds) ⊕ (Ri × Rs) → CrashSt S Ds Rs
  | .inl (_, d2) => .down d2
  | .inr (_, r2) => .recovering r2

def CrashSimCheck.relAt {I S Di Ds Ri Rs Ev : Type} (c : CrashSimCheck I S Di Ds Ri Rs Ev) :
    (Di × Ds) ⊕ (Ri × Rs) → Bool
  | .inl (d1, d2) => c.relDisk d1 d2
  | .inr (r1, r2) => c.relRec r1 r2

/--
The per-transition recovery diagram that `CrashSim.ofMeasure` consumes,
with `D`, `Rr` and `measure` read from the checker `c`.
-/
structure CrashSimCheck.RecoverSim {I S Ev : Type} (Ci : CrashModel I Ev) (Cs : CrashModel S Ev)
    (c : CrashSimCheck I S Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev) : Prop where
  start : ∀ d1 d2 r1, c.relDisk d1 d2 = true → Ci.recoverStart d1 r1 →
    ∃ r2, Cs.recoverStart d2 r2 ∧ c.relRec r1 r2 = true
  step : ∀ r1 r2 es r1', c.relRec r1 r2 = true → Ci.recoverStep r1 es r1' →
    (∃ r2', Cs.recoverStep r2 es r2' ∧ c.relRec r1' r2' = true) ∨
    (es = [] ∧ c.measure r1' < c.measure r1 ∧ c.relRec r1' r2 = true)
  crash : ∀ r1 r2 d1, c.relRec r1 r2 = true → Ci.RecEnabled r1 → Ci.recoverCrash r1 d1 →
    ∃ d2, Cs.RecEnabled r2 ∧ Cs.recoverCrash r2 d2 ∧ c.relDisk d1 d2 = true
  done : ∀ r1 r2 es s1, c.relRec r1 r2 = true → Ci.recoverDone r1 es s1 →
    ∃ s2, Cs.recoverDone r2 es s2 ∧ c.rel s1 s2 = true

def CrashSimCheck.RecoverSim.toCrashSim {sim : SimUp impl spec}
    {c : CrashSimCheck impl.St spec.St Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev}
    (h : CrashSimCheck.RecoverSim Ci Cs c)
    (hR : ∀ s1 s2, c.rel s1 s2 = true → ∃ i, sim.R i s1 s2)
    (crash_sim : ∀ i s1 s2 d1, sim.R i s1 s2 → impl.Enabled s1 → Ci.crash s1 d1 →
      ∃ d2, spec.Enabled s2 ∧ Cs.crash s2 d2 ∧ c.relDisk d1 d2 = true) :
    CrashSim sim Ci Cs :=
  CrashSim.ofMeasure (fun a b => c.relDisk a b = true) (fun a b => c.relRec a b = true) c.measure
    crash_sim h.start h.step h.crash
    fun r1 r2 es s1 hr hdn =>
      let ⟨s2, hd2, hrel⟩ := h.done r1 r2 es s1 hr hdn
      let ⟨i, hi⟩ := hR s1 s2 hrel
      ⟨i, s2, hd2, hi⟩

theorem CrashSimCheck.run_sound [BEq Ev] [LawfulBEq Ev]
    {c : CrashSimCheck impl.St spec.St Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev}
    (hi : c.impl.Sound impl Ci) (hs : c.spec.Sound spec Cs) :
    ∀ (fuel : Nat) (crashes : List Nat) (p : (Ci.Disk × Cs.Disk) ⊕ (Ci.Rec × Cs.Rec)),
      c.run fuel crashes p = some true →
      ∃ es s1 s2,
        (impl.withCrash Ci).Steps (implAt p) es (.up s1) ∧
        (spec.withCrash Cs).Steps (specAt p) es (.up s2) ∧
        c.rel s1 s2 = true
  | 0, _, _, h => by simp [CrashSimCheck.run] at h
  | fuel + 1, crashes, .inl (d1, d2), h => by
    simp only [CrashSimCheck.run] at h
    split at h
    · cases h
    · rename_i r1 h1
      split at h
      · cases h
      · rename_i r2 h2
        split at h
        · obtain ⟨es, s1, s2, hI, hS, hr⟩ := run_sound hi hs fuel _ _ h
          exact ⟨es, s1, s2,
            .cons (S := impl.withCrash Ci) (Crash.Step.recoverStart (hi.recoverStart h1)) hI rfl,
            .cons (S := spec.withCrash Cs) (Crash.Step.recoverStart (hs.recoverStart h2)) hS rfl,
            hr⟩
        · cases h
  | fuel + 1, crashes, .inr (r1, r2), h => by
    simp only [CrashSimCheck.run] at h
    split at h
    · split at h
      · cases h
      · rename_i hen
        split at h
        · cases h
        · rename_i d1 h1
          split at h
          · cases h
          · rename_i d2 h2
            split at h
            · rename_i hok
              simp only [Bool.and_eq_true] at hok
              obtain ⟨es, s1, s2, hI, hS, hr⟩ := run_sound hi hs fuel _ _ h
              exact ⟨es, s1, s2,
                .cons (S := impl.withCrash Ci)
                  (Crash.Step.recoverCrash (hi.recEnabled (by simpa using hen))
                    (hi.recoverCrash h1)) hI rfl,
                .cons (S := spec.withCrash Cs)
                  (Crash.Step.recoverCrash (hs.recEnabled hok.1) (hs.recoverCrash h2)) hS rfl,
                hr⟩
            · cases h
    · split at h
      · rename_i es s1 hd1
        split at h
        · cases h
        · rename_i es2 s2 hd2
          simp only [Option.some.injEq, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, hr⟩ := h
          exact ⟨es, s1, s2,
            .cons (S := impl.withCrash Ci) (Crash.Step.recoverDone (hi.recoverDone hd1))
              (.refl _) (List.append_nil _).symm,
            .cons (S := spec.withCrash Cs) (Crash.Step.recoverDone (hs.recoverDone hd2))
              (.refl _) (List.append_nil _).symm,
            hr⟩
      · split at h
        · cases h
        · rename_i es r1' hst
          split at h
          · rename_i hok
            simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
            obtain ⟨es', s1, s2, hI, hS, hr⟩ := run_sound hi hs fuel _ _ h
            refine ⟨es', s1, s2, ?_, hS, hr⟩
            refine .cons (S := impl.withCrash Ci)
              (Crash.Step.recoverStep (hi.recoverStep hst)) hI ?_
            rw [hok.1.1]
            rfl
          · split at h
            · cases h
            · rename_i es2 r2' hst2
              split at h
              · rename_i hok
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨es', s1, s2, hI, hS, hr⟩ := run_sound hi hs fuel _ _ h
                refine ⟨es ++ es', s1, s2, ?_, ?_, hr⟩
                · exact .cons (S := impl.withCrash Ci)
                    (Crash.Step.recoverStep (hi.recoverStep hst)) hI rfl
                · exact .cons (S := spec.withCrash Cs)
                    (Crash.Step.recoverStep (hs.recoverStep (hok.1 ▸ hst2))) hS rfl
              · cases h

theorem CrashSimCheck.run_refute [BEq Ev] [LawfulBEq Ev]
    {c : CrashSimCheck impl.St spec.St Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev}
    (hi : c.impl.Sound impl Ci) (hs : c.spec.Sound spec Cs) (hd : CrashDet Cs) :
    ∀ (fuel : Nat) (crashes : List Nat) (p : (Ci.Disk × Cs.Disk) ⊕ (Ci.Rec × Cs.Rec)),
      c.relAt p = true → c.run fuel crashes p = some false →
      ¬ CrashSimCheck.RecoverSim Ci Cs c
  | 0, _, _, _, h => by simp [CrashSimCheck.run] at h
  | fuel + 1, crashes, .inl (d1, d2), hrel, h => by
    intro hsim
    simp only [CrashSimCheck.run] at h
    split at h
    · cases h
    · rename_i r1 h1
      obtain ⟨r2, hst, hrr⟩ := hsim.start d1 d2 r1 hrel (hi.recoverStart h1)
      split at h
      · rename_i hn
        simpa [hn] using hs.recoverStart_complete hst
      · rename_i r2' h2
        rw [← hd.recoverStart_det (hs.recoverStart h2) hst] at hrr
        split at h
        · exact run_refute hi hs hd fuel _ (.inr (r1, r2')) hrr h hsim
        · rename_i hno
          exact hno hrr
  | fuel + 1, crashes, .inr (r1, r2), hrel, h => by
    intro hsim
    simp only [CrashSimCheck.run] at h
    split at h
    · split at h
      · cases h
      · rename_i hen
        split at h
        · cases h
        · rename_i d1 h1
          obtain ⟨d2, hre, hcr, hdd⟩ := hsim.crash r1 r2 d1 hrel
            (hi.recEnabled (by simpa using hen)) (hi.recoverCrash h1)
          split at h
          · rename_i hn
            simpa [hn] using hs.recoverCrash_complete hcr
          · rename_i d2' h2
            rw [← hd.recoverCrash_det (hs.recoverCrash h2) hcr] at hdd
            split at h
            · exact run_refute hi hs hd fuel _ (.inl (d1, d2')) hdd h hsim
            · rename_i hno
              exact hno (by simp [hs.recEnabled_complete hre, hdd])
    · split at h
      · rename_i es s1 hd1
        obtain ⟨s2, hdn, hr⟩ := hsim.done r1 r2 es s1 hrel (hi.recoverDone hd1)
        split at h
        · rename_i hn
          simpa [hn] using hs.recoverDone_complete hdn
        · rename_i es2 s2' hd2
          obtain ⟨he, hs2⟩ := hd.recoverDone_det (hs.recoverDone hd2) hdn
          rw [← hs2] at hr
          simp [he, hr] at h
      · split at h
        · cases h
        · rename_i es r1' hst
          split at h
          · rename_i hok
            simp only [Bool.and_eq_true] at hok
            exact run_refute hi hs hd fuel _ (.inr (r1', r2)) hok.2 h hsim
          · rename_i hno
            rcases hsim.step r1 r2 es r1' hrel (hi.recoverStep hst) with
              ⟨r2', hst2, hrr⟩ | ⟨he, hm, hrr⟩
            · split at h
              · rename_i hn
                simpa [hn] using hs.recoverStep_complete hst2
              · rename_i es2 r2'' hst2'
                obtain ⟨he, hr2⟩ := hd.recoverStep_det (hs.recoverStep hst2') hst2
                rw [← hr2] at hrr
                split at h
                · exact run_refute hi hs hd fuel _ (.inr (r1', r2'')) hrr h hsim
                · rename_i hno2
                  exact hno2 (by simp [he, hrr])
            · exact hno (by simp [he, hm, hrr])

theorem CrashSimCheck.recover_sound [BEq Ev] [LawfulBEq Ev]
    {c : CrashSimCheck impl.St spec.St Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev}
    (hi : c.impl.Sound impl Ci) (hs : c.spec.Sound spec Cs) {fuel : Nat} {crashes : List Nat}
    {d1 : Ci.Disk} {d2 : Cs.Disk} (hc : c.recover fuel crashes d1 d2 = some true) :
    ∃ es s1 s2,
      (impl.withCrash Ci).Steps (.down d1) es (.up s1) ∧
      (spec.withCrash Cs).Steps (.down d2) es (.up s2) ∧
      c.rel s1 s2 = true := by
  unfold CrashSimCheck.recover at hc
  split at hc
  · cases hc
  · exact CrashSimCheck.run_sound hi hs fuel crashes (.inl (d1, d2)) hc

/--
The refuted property is the per-transition diagram `RecoverSim`.
A `some false` verdict does not exclude a successful recovery under another crash schedule.
-/
theorem CrashSimCheck.recover_refute [BEq Ev] [LawfulBEq Ev]
    {c : CrashSimCheck impl.St spec.St Ci.Disk Cs.Disk Ci.Rec Cs.Rec Ev}
    (hi : c.impl.Sound impl Ci) (hs : c.spec.Sound spec Cs) (hd : CrashDet Cs) {fuel : Nat}
    {crashes : List Nat} {d1 : Ci.Disk} {d2 : Cs.Disk}
    (hc : c.recover fuel crashes d1 d2 = some false) : ¬ CrashSimCheck.RecoverSim Ci Cs c := by
  unfold CrashSimCheck.recover at hc
  split at hc
  · cases hc
  · rename_i hg
    exact CrashSimCheck.run_refute hi hs hd fuel crashes (.inl (d1, d2))
      (by simpa [CrashSimCheck.relAt] using hg) hc

/-- info: 'KayoPlausible.ExecSem.enabled_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExecSem.enabled_sound

/-- info: 'KayoPlausible.CrashSimCheck.crash_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CrashSimCheck.crash_sound

/-- info: 'KayoPlausible.CrashSimCheck.recover_sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms CrashSimCheck.recover_sound

/-- info: 'KayoPlausible.ExecSem.plus_refute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExecSem.plus_refute

/-- info: 'KayoPlausible.ExecSem.sameEnd_refute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ExecSem.sameEnd_refute

/-- info: 'KayoPlausible.CrashSimCheck.crash_refute' depends on axioms: [propext] -/
#guard_msgs in
#print axioms CrashSimCheck.crash_refute

/-- info: 'KayoPlausible.CrashSimCheck.recover_refute' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms CrashSimCheck.recover_refute

end CrashSound

structure NotFalsified (r : Option Bool) : Prop where
  ok : r ≠ some false

inductive Verdict where
  | holds
  | fails
  | vacuous
  | unknown
  deriving BEq, DecidableEq, Repr

namespace Verdict

def ofCheck : Option Bool → Verdict
  | some true => holds
  | some false => fails
  | none => unknown

def toCheck : Verdict → Option Bool
  | holds => some true
  | fails => some false
  | vacuous | unknown => none

def and : Verdict → Verdict → Verdict
  | fails, _ | _, fails => fails
  | unknown, _ | _, unknown => unknown
  | vacuous, vacuous => vacuous
  | _, _ => holds

def or : Verdict → Verdict → Verdict
  | holds, _ | _, holds => holds
  | vacuous, _ | _, vacuous => vacuous
  | fails, fails => fails
  | _, _ => unknown

end Verdict

class Witnessed {P : Sort _} (p : P) where
  property : Property
  verdict : property.Input → Verdict
  values : property.Input → List String
  check_eq : ∀ x, property.check x = (verdict x).toCheck

def Witnessed.constant (v : Verdict) : Property := .constant v.toCheck

instance (r : Option Bool) : Witnessed (NotFalsified r) where
  property := Witnessed.constant (.ofCheck r)
  verdict _ := .ofCheck r
  values _ := []
  check_eq _ := rfl

instance (priority := low) (p : Prop) [Decidable p] : Witnessed p where
  property := Witnessed.constant (.ofCheck (some (decide p)))
  verdict _ := .ofCheck (some (decide p))
  values _ := []
  check_eq _ := rfl

instance (pre post : Prop) [Decidable pre] [h : Witnessed post] : Witnessed (pre → post) :=
  if pre then ⟨h.property, h.verdict, h.values, h.check_eq⟩
  else ⟨Witnessed.constant .vacuous, fun _ => .vacuous, fun _ => [], fun _ => rfl⟩

def Property.bothVerdict {p q : Property} (combine : Verdict → Verdict → Verdict)
    (vp : p.Input → Verdict) (vq : q.Input → Verdict) (s : Option p.Input × Option q.Input) :
    Verdict :=
  combine ((s.1.map vp).getD .unknown) ((s.2.map vq).getD .unknown)

def Property.both (combine : Verdict → Verdict → Verdict) (p q : Property)
    (vp : p.Input → Verdict) (vq : q.Input → Verdict) : Property where
  Input := Option p.Input × Option q.Input
  generate := do
    let a ← p.generate
    let b ← q.generate
    pure (some (a, b))
  shrink s :=
    (match s.1 with
      | some a => (p.shrink a).map fun a' => (some a', s.2)
      | none => []) ++
    (match s.2 with
      | some b => (q.shrink b).map fun b' => (s.1, some b')
      | none => [])
  check s := (Property.bothVerdict combine vp vq s).toCheck
  render s :=
    String.intercalate ", "
      (((s.1.map p.render).toList ++ (s.2.map q.render).toList).filter (!·.isEmpty))

def Witnessed.bothValues {p q : Property} (vp : p.Input → List String)
    (vq : q.Input → List String) (s : Option p.Input × Option q.Input) : List String :=
  (s.1.map vp).getD [] ++ (s.2.map vq).getD []

instance (p q : Prop) [hp : Witnessed p] [hq : Witnessed q] : Witnessed (p ∧ q) where
  property := .both .and hp.property hq.property hp.verdict hq.verdict
  verdict := Property.bothVerdict .and hp.verdict hq.verdict
  values := Witnessed.bothValues hp.values hq.values
  check_eq _ := rfl

instance (p q : Prop) [hp : Witnessed p] [hq : Witnessed q] : Witnessed (p ∨ q) where
  property := .both .or hp.property hq.property hp.verdict hq.verdict
  verdict := Property.bothVerdict .or hp.verdict hq.verdict
  values := Witnessed.bothValues hp.values hq.values
  check_eq _ := rfl

instance {α : Type} [Arbitrary α] [Shrinkable α] [Repr α] (p : α → Prop)
    [h : ∀ x, Witnessed (p x)] : Witnessed (∀ x, p x) where
  property := Property.quantify fun x => (h x).property
  verdict s := (h s.x).verdict s.inner
  values s := reprStr s.x :: (h s.x).values s.inner
  check_eq s := s.ok.trans ((h s.x).check_eq s.inner)

def Witnessed.discards {P : Sort _} (p : P) [h : Witnessed p] (cfg : Config) :
    Nat → Nat → Rng → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, vacuous, unknown => (vacuous, unknown)
  | fuel + 1, i, rng, passed, vacuous, unknown =>
    let draw := h.property.generate.run { size := i % (cfg.maxSize + 1), guards := cfg.guards } rng
    match draw.1.map h.verdict with
    | some .fails => (vacuous, unknown)
    | some .holds =>
      if passed + 1 = cfg.tests then (vacuous, unknown)
      else discards p cfg fuel (i + 1) draw.2 (passed + 1) vacuous unknown
    | some .vacuous =>
      if vacuous + unknown + 1 ≥ cfg.maxDiscards then (vacuous + 1, unknown)
      else discards p cfg fuel (i + 1) draw.2 passed (vacuous + 1) unknown
    | some .unknown | none =>
      if vacuous + unknown + 1 ≥ cfg.maxDiscards then (vacuous, unknown + 1)
      else discards p cfg fuel (i + 1) draw.2 passed vacuous (unknown + 1)

def Witnessed.report {P : Sort _} (p : P) [h : Witnessed p] (tests : Nat) : Lean.Syntax :=
  let cfg : Config := { tests }
  let atoms := match h.property.search cfg with
    | .passed xs => ["passed", toString xs.length]
    | .gaveUp n k =>
      let (vacuous, unknown) :=
        if tests = 0 then (0, 0)
        else Witnessed.discards p cfg (cfg.tests + cfg.maxDiscards) 0 ⟨cfg.seed⟩ 0 0 0
      ["gaveUp", toString n, toString k, toString vacuous, toString unknown]
    | .falsified x steps trial => "falsified" :: toString trial :: toString steps :: h.values x.val
  .node .none `null (atoms.map (.atom .none)).toArray

end KayoPlausible

open Lean Meta Elab Tactic

namespace KayoPlausible.Tactic

meta def run (target : Expr) (tests : Nat) : MetaM (List String) := do
  let inst ← try synthInstance (← mkAppM ``Witnessed #[target]) catch _ =>
    throwError "kayo_plausible cannot test the goal: each quantified type needs Arbitrary, \
      Shrinkable, and Repr instances, and each proposition needs a Decidable instance; \
      NotFalsified supports only ∀, →, ∧, and ∨{indentExpr target}"
  let value ← mkAppOptM ``Witnessed.report #[none, target, inst, mkNatLit tests]
  let stx ← withoutModifyingEnv do
    let name ← mkAuxDeclName `_kayo_plausible
    modifyEnv (markMeta · name)
    withOptions (Elab.async.set · false) do
    withOptions (Compiler.compiler.postponeCompile.set · false) do
    withOptions (Compiler.compiler.relaxedMetaCheck.set · true) do
      addAndCompile <| .defnDecl {
        name, levelParams := [], type := mkConst ``Lean.Syntax, value
        hints := .opaque, safety := .safe }
    match (evalSyntaxConstant (← getEnv) (← getOptions) name).run with
    | .ok stx => pure stx
    | .error e => throwError "kayo_plausible could not evaluate the check: {e}"
  return stx.getArgs.toList.map (·.getAtomVal)

meta def witnessTerm (type : Expr) (text : String) : TermElabM (Option Expr) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `term text | return none
  try
    let e ← Term.withoutErrToSorry <| Term.elabTermEnsuringType stx type
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    return if e.hasMVar then none else some e
  catch _ => return none

meta def explain (target : Expr) (values : List String) : TermElabM MessageData := do
  let mut body := target
  let mut rest := values
  let mut premises := #[]
  let mut lines := #[]
  for _ in [:target.getNumHeadForalls] do
    let .forallE name type next _ := body | break
    if ← isProp type then
      if next.hasLooseBVars then break
      premises := premises.push type
      body := next
    else
      let text :: tail := rest | break
      let some e ← witnessTerm type text | break
      lines := lines.push m!"\n  {name} := {e}"
      body := next.instantiate1 e
      rest := tail
  for text in rest do
    lines := lines.push m!"\n  {text}"
  let failed ← premises.foldrM (fun p q => pure (mkForall `h .default p q)) body
  return lines.foldl (· ++ ·) m!"" ++ (if rest.isEmpty then m!"\nfalse instance:{indentExpr failed}" else m!"")

syntax (name := kayoPlausible) "kayo_plausible" (ppSpace num)? : tactic

@[tactic kayoPlausible]
meta def evalKayoPlausible : Tactic := fun stx => withMainContext do
  let tests := (stx[1].getOptional?.map (·.isNatLit?.getD 100)).getD 100
  let hyps := (← getLCtx).getFVars.filterM fun x => return !(← x.fvarId!.getDecl).isImplementationDetail
  let target ← instantiateMVars (← mkForallFVars (← hyps) (← getMainTarget))
  if target.hasMVar || target.hasLevelParam then
    throwError "kayo_plausible needs a goal without metavariables or universe parameters{indentExpr target}"
  match ← run target tests with
  | ["passed", n] =>
    unless n == toString tests do
      throwError "kayo_plausible gave up: {n} of {tests} trials passed"
  | ["gaveUp", n, k, vacuous, unknown] =>
    throwError "kayo_plausible gave up: {n} of {tests} trials passed and {k} trials were discarded \
      ({vacuous} vacuous, {unknown} unknown)"
  | "falsified" :: trial :: steps :: values =>
    throwError "kayo_plausible falsified the goal on trial {trial} after {steps} shrinks\
      {← explain target values}"
  | other => throwError "kayo_plausible read an unknown report {other}"

end KayoPlausible.Tactic

namespace KayoPlausible.TacticTest

def countdown (skip : Nat) : ExecSem Nat Nat Bool where
  step n := if n = 0 then none else some ([n], if n = skip then n - 2 else n - 1)
  term n := if n = 0 then some ([], true, 0) else none

def up (skip : Nat) : SimUpCheck Nat Nat Nat Bool :=
  { impl := countdown skip, spec := countdown 0, rel := (· == ·) }

def down (skip : Nat) : SimDownCheck Nat Nat Nat Bool :=
  { impl := countdown skip, spec := countdown 0, rel := (· == ·) }

def replay (clearLog : Bool) :
    CrashSimCheck Nat Nat (Nat × Nat) Nat ((Nat × Nat) × Bool) Nat Nat where
  impl := {
    enabled := fun _ => true
    crash := fun s => some (s, 0)
    recoverStart := fun d => some (d, false)
    recoverStep := fun r =>
      if r.2 then none else some ([], ((r.1.1 + r.1.2, if clearLog then 0 else r.1.2), true))
    recoverCrash := fun r => some r.1
    recoverDone := fun r => if r.2 then some ([1], r.1.1) else none }
  spec := .atomic (fun _ => true) some fun d => some ([1], d)
  rel := (· == ·)
  relDisk := fun d1 d2 => d1.1 + d1.2 == d2
  relRec := fun r1 r2 => (if r1.2 then r1.1.1 else r1.1.1 + r1.1.2) == r2
  measure := fun r => if r.2 then 0 else 1

local elab "#within_ms " limit:num " in " cmd:command : command => do
  let start ← IO.monoMsNow
  Command.elabCommand cmd
  let elapsed := (← IO.monoMsNow) - start
  if elapsed > limit.getNat then throwError "took {elapsed} ms, limit {limit.getNat} ms"

set_option Elab.async false

/--
error: kayo_plausible falsified the goal on trial 6 after 0 shrinks
  s := 3
false instance:
  NotFalsified ((up 3).step 8 3 3)
-/
#guard_msgs in
#within_ms 1000 in
example : ∀ s : Nat, NotFalsified ((up 3).step 8 s s) := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 6 after 0 shrinks
  s := 3
false instance:
  NotFalsified ((down 3).ends 200 3 3)
-/
#guard_msgs in
#within_ms 1000 in
example : ∀ s : Nat, NotFalsified ((down 3).ends 200 s s) := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ s : Nat, NotFalsified ((down 0).ends 0 s s) := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 0 trials passed and 0 trials were discarded (0 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, x = x := by
  kayo_plausible 0

/--
error: kayo_plausible falsified the goal on trial 14 after 3 shrinks
  x := 255
  y := 1
false instance:
  1 ≠ 0 → 255 + 1 > 255
-/
#guard_msgs in
example : ∀ x : UInt8, ∀ y : Int, y ≠ 0 → x + 1 > x := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  n := 0
false instance:
  0 = 1
-/
#guard_msgs in
example (n : Nat) : n = 1 := by
  kayo_plausible

#guard_msgs in
#within_ms 1000 in
example : ∀ s : Nat, NotFalsified ((up 0).step 8 s s) := by
  kayo_plausible
  intro s
  refine ⟨?_⟩
  cases s <;> simp [SimUpCheck.step, up, countdown, ExecSem.plus, List.isPrefixOf?]

#guard_msgs in
#within_ms 1000 in
example : ∀ s : Nat, s < 4 → NotFalsified ((down 0).ends 200 s s) := by
  kayo_plausible
  refine fun n hn => ⟨?_⟩
  revert n
  decide

/--
error: kayo_plausible falsified the goal on trial 2 after 1 shrinks
  d := (0, 1)
  crashes := [1]
false instance:
  NotFalsified ((replay false).recover 16 [1] (0, 1) ((0, 1).fst + (0, 1).snd))
-/
#guard_msgs in
#within_ms 1000 in
example : ∀ (d : Nat × Nat) (crashes : List Nat),
    NotFalsified ((replay false).recover 16 crashes d (d.1 + d.2)) := by
  kayo_plausible

#guard_msgs in
#within_ms 1000 in
example : ∀ k : Nat, k < 4 → NotFalsified ((replay true).recover 16 [k, k] (2, 3) 5) := by
  kayo_plausible
  refine fun n hn => ⟨?_⟩
  revert n
  decide

#guard_msgs in
example : ∀ x y : Nat, x + y = y + x := by
  kayo_plausible 500
  omega

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ _ : Nat, NotFalsified none ∧ NotFalsified none := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ _ : Nat, NotFalsified none ∨ NotFalsified none := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ _ : Nat, NotFalsified (some true) ∧ NotFalsified none := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  n := 0
false instance:
  NotFalsified none ∧ NotFalsified (some false)
-/
#guard_msgs in
example : ∀ n : Nat, NotFalsified none ∧ NotFalsified (some false) := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  n := 0
false instance:
  NotFalsified (some false) ∨ NotFalsified (some false)
-/
#guard_msgs in
example : ∀ n : Nat, NotFalsified (some false) ∨ NotFalsified (some false) := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ _ : Nat, NotFalsified (some false) ∨ NotFalsified none := by
  kayo_plausible

#guard_msgs in
example : ∀ _ : Nat, NotFalsified none ∨ NotFalsified (some true) := by
  kayo_plausible
  intro _
  exact .inr ⟨by decide⟩

#guard_msgs in
example : ∀ _ : Nat, NotFalsified (some true) ∧ NotFalsified (some true) := by
  kayo_plausible
  intro _
  exact ⟨⟨by decide⟩, ⟨by decide⟩⟩

/--
error: kayo_plausible cannot test the goal: each quantified type needs Arbitrary, Shrinkable, and Repr instances, and each proposition needs a Decidable instance; NotFalsified supports only ∀, →, ∧, and ∨
  ∀ (x : Nat), ¬NotFalsified none
-/
#guard_msgs in
example : ∀ _ : Nat, ¬ NotFalsified none := by
  kayo_plausible

/--
error: kayo_plausible cannot test the goal: each quantified type needs Arbitrary, Shrinkable, and Repr instances, and each proposition needs a Decidable instance; NotFalsified supports only ∀, →, ∧, and ∨
  ∀ (x : Nat), NotFalsified none ↔ True
-/
#guard_msgs in
example : ∀ _ : Nat, NotFalsified none ↔ True := by
  kayo_plausible

#guard_msgs in
example : ∀ x : Nat, (x > 5 → x > 0) ∧ (x ≤ 5 → x ≤ 10) := by
  kayo_plausible
  omega

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ _ : Nat, NotFalsified none ∧ True := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (1000 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x < 0 → True) ∧ (x < 0 → True) := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x < 0 → True) ∧ NotFalsified none := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (1000 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x < 0 → True) ∨ NotFalsified (some false) := by
  kayo_plausible

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  x := 0
false instance:
  (0 > 5 → 0 > 0) ∧ (0 ≤ 5 → 0 > 10)
-/
#guard_msgs in
example : ∀ x : Nat, (x > 5 → x > 0) ∧ (x ≤ 5 → x > 10) := by
  kayo_plausible

/--
error: Tactic `unfold` failed to unfold `NotFalsified` in
  NotFalsified none
-/
#guard_msgs in
example : NotFalsified none := by
  unfold NotFalsified
  decide

/-- error: `simp` made no progress -/
#guard_msgs in
example : NotFalsified none := by
  simp [NotFalsified]

/-- error: `simp` made no progress -/
#guard_msgs in
example : NotFalsified none := by
  simp

/--
error: failed to synthesize
  Decidable (NotFalsified none)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
example : NotFalsified none := by
  decide

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (0 vacuous, 1000 unknown) -/
#guard_msgs in
example : ∀ _ : Nat, NotFalsified none := by
  try simp
  kayo_plausible

/-- error: kayo_plausible gave up: 45 of 100 trials passed and 1000 trials were discarded (1000 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x == 0) → True := by
  kayo_plausible

/-- error: kayo_plausible gave up: 0 of 100 trials passed and 1000 trials were discarded (1000 vacuous, 0 unknown) -/
#guard_msgs in
example : ∀ x : Nat, (x == 123456789) → True := by
  kayo_plausible

def crashOnly (specEnabled : Bool) : CrashSimCheck Nat Nat Nat Nat Nat Nat Nat where
  impl := .atomic (fun _ => true) some fun d => some ([], d)
  spec := .atomic (fun _ => specEnabled) some fun d => some ([], d)
  rel := (· == ·)
  relDisk := (· == ·)
  relRec := (· == ·)

def stuckRecovery (specLive : Bool) : CrashSimCheck Nat Nat Nat Nat Nat Nat Nat where
  impl := .atomic (fun _ => true) some fun d => some ([], d)
  spec := .atomic (fun _ => true) some fun d => if specLive then some ([], d) else none
  rel := (· == ·)
  relDisk := (· == ·)
  relRec := (· == ·)

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  s := 0
false instance:
  NotFalsified ((crashOnly false).crash 0 0)
-/
#guard_msgs in
example : ∀ s : Nat, NotFalsified ((crashOnly false).crash s s) := by
  kayo_plausible

#guard_msgs in
example : ∀ s : Nat, s < 4 → NotFalsified ((crashOnly true).crash s s) := by
  kayo_plausible
  refine fun n hn => ⟨?_⟩
  revert n
  decide

/--
error: kayo_plausible falsified the goal on trial 1 after 0 shrinks
  d := 0
false instance:
  NotFalsified ((stuckRecovery false).recover 8 [0] 0 0)
-/
#guard_msgs in
example : ∀ d : Nat, NotFalsified ((stuckRecovery false).recover 8 [0] d d) := by
  kayo_plausible

#guard_msgs in
example : ∀ d : Nat, d < 4 → NotFalsified ((stuckRecovery true).recover 8 [0] d d) := by
  kayo_plausible
  refine fun n hn => ⟨?_⟩
  revert n
  decide

end KayoPlausible.TacticTest
