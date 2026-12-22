module

public import KayoPrelude.V2
public import KayoPrelude.Tests.V2Smoke

@[expose] public section
namespace KayoPrelude.Tests.M1Tests

open KayoPrelude
open KayoPrelude.Tests.V2Smoke

theorem abstract_det : abstract.Det where
  init_det _ s1 s2 h1 h2 := h1.trans h2.symm
  step_det s es1 s1 es2 s2 h1 h2 := by
    rcases h1 with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rcases h2 with ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
      subst a b c b' c' <;> first | exact ⟨rfl, rfl⟩ | cases a'
  term_det s es1 k1 s1 es2 k2 s2 h1 h2 := by
    cases h1 with
    | ret h => exact h.elim
    | call h => exact h.elim
    | abort h1 =>
      cases h2 with
      | ret h => exact h.elim
      | call h => exact h.elim
      | abort h2 =>
        obtain ⟨_, b, c⟩ := h1
        obtain ⟨_, b', c'⟩ := h2
        subst b c b' c'
        exact ⟨rfl, rfl, rfl⟩
  step_term s es s' et k s'' h1 h2 := by
    cases h2 with
    | ret h => exact h.elim
    | call h => exact h.elim
    | abort h2 =>
      obtain ⟨a, _, _⟩ := h2
      subst a
      rcases h1 with ⟨a, _, _⟩ | ⟨a, _, _⟩ <;> cases a
  after_det q := q.elim

def batchedDown : SimDown batched abstract := batchedAbstract.toSimDown abstract_det batched_total

theorem abstract_trap_realised :
    ∃ s1 s1', batched.init () s1 ∧ batched.EndsWith s1 [.e0, .e1] (.abort 7) s1' :=
  batchedDown.behav (q := ()) (s2 := .a0) (s2' := .a2) True.intro rfl
    (.intro (S := abstract) (sm := .a2) (es0 := [.e0, .e1]) (es1 := [])
      (.cons (S := abstract) (s2 := .a1) (es1 := [.e0]) (es2 := [.e1])
        (.inl ⟨rfl, rfl, rfl⟩) (.single (S := abstract) (.inr ⟨rfl, rfl, rfl⟩)) rfl)
      (.abort ⟨rfl, rfl, rfl⟩) rfl)

abbrev Service := Sem Iface.empty unitIface Obs

def svcImpl : Service where
  St := Unit
  init _ _ := True
  step _ _ _ := False
  ret _ _ es o := es = [.e0] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def svcSpec : Service where
  St := Bool
  init _ s := s = false
  step s es s' := s = false ∧ es = [.e0] ∧ s' = true
  ret _ s es o := s = true ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def svcSim : SimUp svcImpl svcSpec where
  Idx := Unit
  ord := noOrd
  wf := noOrd_wf
  R _ _ b := b = false
  Rc q _ _ := q.elim
  init_sim _ _ _ := ⟨(), false, rfl, rfl⟩
  step_sim _ _ _ _ _ _ hs := hs.elim
  ends_sim _ s1 es k s1' s2 hR ht := by
    subst hR
    cases ht with
    | abort h => exact h.elim
    | call h => exact h.elim
    | ret h =>
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact ⟨true,
        .intro (S := svcSpec) (sm := true) (es0 := [.e0]) (es1 := [])
          (.single (S := svcSpec) ⟨rfl, rfl, rfl⟩) (.ret ⟨rfl, rfl, rfl⟩) rfl,
        fun _ hk => by cases hk⟩
  after_call_sim q := q.elim

theorem svcImpl_total : svcImpl.Total where
  init_total _ _ := ⟨(), True.intro⟩
  progress _ _ := .inr ⟨[.e0], .ret () (.ok ()), (), .ret ⟨rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem svc_refines : Refines svcImpl svcSpec := ⟨svcImpl_total, ⟨svcSim⟩⟩

def client : Sem unitIface unitIface Obs where
  St := Bool
  init _ s := s = false
  step _ _ _ := False
  ret _ s es o := s = true ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call s es _ s' := s = false ∧ es = [.e1] ∧ s' = true
  afterCall _ s _ s' := s = true ∧ s' = true

theorem client_total : client.Total where
  init_total _ _ := ⟨false, rfl⟩
  progress s _ := by
    cases s with
    | false => exact .inr ⟨[.e1], .call (), true, .call ⟨rfl, rfl, rfl⟩⟩
    | true => exact .inr ⟨[], .ret () (.ok ()), true, .ret ⟨rfl, rfl, rfl⟩⟩
  receptive s es q sc _ hcall r := by
    obtain ⟨_, _, h⟩ := hcall
    exact ⟨true, h, rfl⟩

theorem client_svc_compat : Sem.LayerCompat client svcImpl where
  accepts _ _ _ _ _ _ := True.intro
  answers _ _ _ _ _ _ _ := rfl

theorem layered_refines : Refines (client.layer svcImpl) (client.layer svcSpec) :=
  Ref.layer (Refines.refl client_total) svc_refines client_svc_compat

theorem layered_trace_observed :
    ∃ s2 s2', (client.layer svcSpec).init () s2 ∧
      (client.layer svcSpec).EndsWith s2 [.e1, .e0] (.ret () (.ok ())) s2' :=
  ((SimUp.refl client).layer svcSim).behav (q := ()) (s1 := .top false) (s1' := .top true)
    ⟨false, rfl, rfl⟩
    (.intro (S := client.layer svcImpl) (sm := .top true) (es0 := [.e1, .e0]) (es1 := [])
      (.cons (S := client.layer svcImpl) (s2 := .run () true ()) (es1 := [.e1]) (es2 := [.e0])
        (Layer.Step.enter (hi := client) (lo := svcImpl) (q := ()) ⟨rfl, rfl, rfl⟩ True.intro)
        (.single (S := client.layer svcImpl)
          (Layer.Step.leave (hi := client) (lo := svcImpl) (o := .ok ()) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩))
        rfl)
      (.ret (Layer.Ret.mk (hi := client) (lo := svcImpl) ⟨rfl, rfl, rfl⟩)) rfl)

abbrev Store := Sem Iface.empty unitIface Obs

def store : Store where
  St := Nat × Nat
  init _ s := s.2 = 0
  step s es s' := (es = [] ∧ s' = (s.1, s.2 + 1)) ∨ (es = [.e0] ∧ s' = (s.1 + s.2, 0))
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def walCrash : CrashModel store.St Obs where
  Disk := Nat
  crash s d := d = s.1
  recover d es s := es = [.e1] ∧ s = (d, 0)

theorem store_total : store.Total where
  init_total _ _ := ⟨(0, 0), rfl⟩
  progress s _ := .inl ⟨[], (s.1, s.2 + 1), .inl ⟨rfl, rfl⟩⟩
  receptive _ _ q := q.elim

def walCrashSim : CrashSim (SimUp.refl store) walCrash walCrash where
  D d1 d2 := d2 = d1
  crash_sim _ s1 s2 d1 hR hc := by
    subst hR
    exact ⟨d1, hc, rfl⟩
  recover_sim d1 d2 es s1 hD hr := by
    subst hD
    exact ⟨(), s1, hr, rfl⟩

theorem store_withCrash_total : (store.withCrash walCrash).Total :=
  Sem.withCrash_total store_total (fun s => ⟨s.1, rfl⟩) (fun d => ⟨[.e1], (d, 0), rfl, rfl⟩)
    (fun d _ s h => by
      obtain ⟨_, hs⟩ := h
      subst hs
      exact .init (q := ()) True.intro rfl)

theorem store_crash_refines : Refines (store.withCrash walCrash) (store.withCrash walCrash) :=
  Ref.withCrash store_withCrash_total (SimUp.refl store) walCrashSim

theorem volatile_lost_on_crash :
    (store.withCrash walCrash).Steps (.up ((5 : Nat), (3 : Nat))) [.e1] (.up ((5 : Nat), (0 : Nat))) :=
  .cons (S := store.withCrash walCrash) (s2 := .down (5 : Nat)) (es1 := []) (es2 := [.e1])
    (Crash.Step.crash (S := store) (C := walCrash) (s := ((5 : Nat), (3 : Nat))) rfl)
    (.single (S := store.withCrash walCrash)
      (Crash.Step.recover (S := store) (C := walCrash) ⟨rfl, rfl⟩)) rfl

def coin : Bool → Machine
  | true => batched
  | false => eventThenTrap

theorem coin_half : ProbRef (ErrBound.dyadic 1 1) coin (fun _ => small) := by
  refine ⟨fun ω => !ω, ?_, by decide⟩
  intro ω h
  cases ω with
  | true => exact batched_refines_small
  | false => cases h

theorem small_exact : ProbRef (Ω := Bool) 0 (fun _ => small) (fun _ => abstract) :=
  small_refines_abstract.toProbRef Bool

theorem coin_abstract_sum : ProbRef (ErrBound.dyadic 1 1 + 0) coin (fun _ => abstract) :=
  coin_half.trans small_exact

theorem coin_abstract : ProbRef (ErrBound.dyadic 1 1) coin (fun _ => abstract) :=
  coin_abstract_sum.mono (ErrBound.add_zero_le _)

example : ErrBound.dyadic 1 2 + ErrBound.dyadic 1 2 ≤ ErrBound.dyadic 1 1 := by decide

example : ¬ (ErrBound.dyadic 1 1 ≤ ErrBound.dyadic 1 2) := by decide

structure Secret where
  pubIo : Nat
  key : Nat

def digest (k : Nat) : Nat := k % 7

inductive LeakEv where
  | io (n : Nat)
  | digest (n : Nat)
  | internal

def leakOf : LeakEv → Option Nat
  | .io n => some n
  | .digest n => some n
  | .internal => none

def disclosed (s : Secret) : Nat × Nat := (s.pubIo, digest s.key)

abbrev CtMachine := Sem Iface.empty unitIface LeakEv

def ctSpec : CtMachine where
  St := Secret × Bool
  init _ s := s.2 = false
  step s es s' := s.2 = false ∧ es = [.io s.1.pubIo] ∧ s' = (s.1, true)
  ret _ s es o := s.2 = true ∧ es = [.digest (digest s.1.key)] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem ctSpec_steps_done {s s' : ctSpec.St} {es : List LeakEv} (h : ctSpec.Steps s es s')
    (h1 : s.2 = true) : es = [] ∧ s' = s := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | cons hstep _ _ =>
    exact Bool.noConfusion (h1.symm.trans hstep.1)

theorem ctSpec_steps {s s' : ctSpec.St} {es : List LeakEv} (h : ctSpec.Steps s es s') :
    (es = [] ∧ s' = s) ∨ (es = [.io s.1.pubIo] ∧ s' = (s.1, true)) := by
  cases h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | cons hstep hrest he =>
    obtain ⟨_, h2, h3⟩ := hstep
    subst h2 h3
    obtain ⟨h4, h5⟩ := ctSpec_steps_done hrest rfl
    subst h4 h5
    exact .inr ⟨he, rfl⟩

theorem ctSpec_ends {s s' : ctSpec.St} {es : List LeakEv} {k : End Iface.empty unitIface}
    (h : ctSpec.EndsWith s es k s') (h0 : s.2 = false) :
    leakTrace leakOf es = [s.1.pubIo, digest s.1.key] := by
  cases h with
  | intro hs ht he =>
    cases ht with
    | abort h => exact h.elim
    | call h => exact h.elim
    | ret h =>
      obtain ⟨h1, h2, _⟩ := h
      rcases ctSpec_steps hs with ⟨_, hsm⟩ | ⟨hes, hsm⟩
      · subst hsm
        rw [h0] at h1
        cases h1
      · subst hsm h2 hes he
        rfl

theorem ctSpec_ct : NonInterferent ctSpec (fun s => disclosed s.1) leakOf where
  ends q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1 hi2 hd he1 he2 := by
    rw [ctSpec_ends he1 hi1, ctSpec_ends he2 hi2]
    have hd' : (s1.1.pubIo, digest s1.1.key) = (s2.1.pubIo, digest s2.1.key) := hd
    have hp : s1.1.pubIo = s2.1.pubIo := congrArg Prod.fst hd'
    have hk : digest s1.1.key = digest s2.1.key := congrArg Prod.snd hd'
    show [s1.1.pubIo, digest s1.1.key] = [s2.1.pubIo, digest s2.1.key]
    rw [hp, hk]
  steps q1 q2 s1 s2 es1 es2 s1' s2' hi1 hi2 hd hs1 hs2 := by
    have hd' : (s1.1.pubIo, digest s1.1.key) = (s2.1.pubIo, digest s2.1.key) := hd
    have hp : s1.1.pubIo = s2.1.pubIo := congrArg Prod.fst hd'
    rcases ctSpec_steps hs1 with ⟨h1, _⟩ | ⟨h1, _⟩
    · subst h1
      exact .inl (List.nil_prefix)
    · rcases ctSpec_steps hs2 with ⟨h2, _⟩ | ⟨h2, _⟩
      · subst h2
        exact .inr (List.nil_prefix)
      · subst h1 h2
        rw [hp]
        exact .inl (List.prefix_refl _)

def ctBatched : CtMachine where
  St := Secret
  init _ _ := True
  step _ _ _ := False
  ret _ s es o := es = [.io s.pubIo, .digest (digest s.key)] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def ctBatchedSim : SimUp ctBatched ctSpec where
  Idx := Unit
  ord := noOrd
  wf := noOrd_wf
  R _ a b := b = (a, false)
  Rc q _ _ := q.elim
  init_sim _ s1 _ := ⟨(), (s1, false), rfl, rfl⟩
  step_sim _ _ _ _ _ _ hs := hs.elim
  ends_sim _ s1 es k s1' s2 hR ht := by
    subst hR
    cases ht with
    | abort h => exact h.elim
    | call h => exact h.elim
    | ret h =>
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact ⟨(s1, true),
        .intro (S := ctSpec) (sm := (s1, true)) (es0 := [.io s1.pubIo])
          (es1 := [.digest (digest s1.key)])
          (.single (S := ctSpec) ⟨rfl, rfl, rfl⟩) (.ret ⟨rfl, rfl, rfl⟩) rfl,
        fun _ hk => by cases hk⟩
  after_call_sim q := q.elim

def ctBatchedEdge : HEdge ctBatched ctSpec disclosed (fun s => disclosed s.1) where
  sim := ctBatchedSim
  up := id
  init_disclosed _ s1 _ := ⟨(), (s1, false), rfl, rfl, rfl⟩

def ctCached : CtMachine where
  St := Nat × Nat × Nat
  init _ s := s.2.2 = digest s.2.1
  step _ _ _ := False
  ret _ s es o := s.2.2 = digest s.2.1 ∧ es = [.io s.1, .digest s.2.2] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def cachedDisclosed (s : Nat × Nat × Nat) : Nat × Nat := (s.1, s.2.2)

def ctCachedSim : SimUp ctCached ctBatched where
  Idx := Unit
  ord := noOrd
  wf := noOrd_wf
  R _ a b := b = ⟨a.1, a.2.1⟩
  Rc q _ _ := q.elim
  init_sim _ s1 _ := ⟨(), ⟨s1.1, s1.2.1⟩, True.intro, rfl⟩
  step_sim _ _ _ _ _ _ hs := hs.elim
  ends_sim _ s1 es k s1' s2 hR ht := by
    subst hR
    cases ht with
    | abort h => exact h.elim
    | call h => exact h.elim
    | ret h =>
      obtain ⟨h0, h1, h2⟩ := h
      subst h1 h2
      refine ⟨⟨s1.1, s1.2.1⟩, .ofTerm (.ret (S := ctBatched) ?_), fun _ hk => by cases hk⟩
      exact ⟨by rw [h0], rfl⟩
  after_call_sim q := q.elim

def ctCachedEdge : HEdge ctCached ctBatched cachedDisclosed disclosed where
  sim := ctCachedSim
  up := id
  init_disclosed _ s1 hinit :=
    ⟨(), ⟨s1.1, s1.2.1⟩, True.intro, rfl, by
      show (s1.1, digest s1.2.1) = (s1.1, s1.2.2)
      rw [hinit]⟩

theorem ctBatched_ct : NonInterferent ctBatched disclosed leakOf :=
  ctBatchedEdge.transfer ctSpec_ct

theorem ctCached_ct : NonInterferent ctCached cachedDisclosed leakOf :=
  HEdge.transfer₂ ctCachedEdge ctBatchedEdge ctSpec_ct

theorem ctCached_equal_leakage (s1 s2 : Nat × Nat × Nat)
    (h1 : s1.2.2 = digest s1.2.1) (h2 : s2.2.2 = digest s2.2.1)
    (hpub : s1.1 = s2.1) (hdig : s1.2.2 = s2.2.2)
    {es1 es2 : List LeakEv} {k1 k2 : End Iface.empty unitIface} {t1 t2 : Nat × Nat × Nat}
    (he1 : ctCached.EndsWith s1 es1 k1 t1) (he2 : ctCached.EndsWith s2 es2 k2 t2) :
    leakTrace leakOf es1 = leakTrace leakOf es2 :=
  ctCached_ct.ends () () s1 s2 es1 es2 k1 k2 t1 t2 h1 h2
    (show (s1.1, s1.2.2) = (s2.1, s2.2.2) by rw [hpub, hdig]) he1 he2

abbrev natIface : Iface := ⟨Nat, fun _ => Nat⟩

def succOracle : Oracle natIface where
  eval q r := r = .ok (q + 1)
  functional _ _ _ h1 h2 := h1.trans h2.symm

def tape : HookTape natIface := [⟨1, .ok 2⟩, ⟨3, .ok 4⟩, ⟨1, .ok 2⟩]

theorem tape_consistent : HookTape.Consistent succOracle tape :=
  HookTape.Consistent.cons rfl (HookTape.Consistent.cons rfl
    (HookTape.Consistent.cons rfl (HookTape.Consistent.nil _)))

theorem tape_functional : HookTape.Functional tape := tape_consistent.functional

theorem tape_congr {r : Out Nat} (h : (⟨1, r⟩ : HookEntry natIface) ∈ tape) : r = .ok 2 :=
  succOracle.congr tape_consistent h (List.Mem.head _)

theorem conflicting_tape_rejected :
    ¬ ∃ O : Oracle natIface,
      HookTape.Consistent O [(⟨1, .ok 2⟩ : HookEntry natIface), ⟨1, .ok 5⟩] := by
  intro ⟨O, h⟩
  have := O.congr h (q := 1) (r1 := .ok 2) (r2 := .ok 5) (List.Mem.head _)
    (List.Mem.tail _ (List.Mem.head _))
  cases this

def hooked : Sem natIface unitIface Obs where
  St := Option Nat
  init _ s := s = none
  step _ _ _ := False
  ret _ s es o := s = some 8 ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call s es q s' := s = none ∧ es = [.e0] ∧ q = 7 ∧ s' = none
  afterCall _ _ r s' := ∃ n, r = .ok n ∧ s' = some n

theorem hooked_step :
    (hooked.withOracle succOracle).step ((none : Option Nat), []) [.e0]
      ((some 8 : Option Nat), [⟨7, .ok 8⟩]) :=
  Hook.Step.hook (S := hooked) (O := succOracle) (sc := (none : Option Nat)) ⟨rfl, rfl, rfl, rfl⟩ rfl
    ⟨8, rfl, rfl⟩

theorem hooked_tapes_functional {st : (hooked.withOracle succOracle).St}
    (h : (hooked.withOracle succOracle).Reach st) : HookTape.Functional st.2 :=
  Hook.reach_functional h

def hookedSim : SimUp (hooked.withOracle succOracle) (hooked.withOracle succOracle) :=
  (SimUp.refl hooked).withOracle succOracle

section TacticTests

open KayoPrelude.Tactics

example (w : Nat) (x : BitVec w) : x.toNat < 2 ^ w := by kayo_bv0

example (w n : Nat) : n % 2 ^ w < 2 ^ w := by kayo_bv0

example (w : Nat) (x y z : BitVec w) : x + y + z = z + (y + x) := by kayo_bv1

example (w : Nat) (x y z : BitVec w) : x * (y + z) = z * x + x * y := by kayo_bv1

example (x y : BitVec 8) (h : x.toNat + y.toNat < 256) : (x + y).toNat = x.toNat + y.toNat := by
  kayo_bv2

example (w : Nat) (x y : BitVec w) (h : x.toNat + y.toNat < 2 ^ w) : x ≤ x + y :=
  BV2.add_le_of_no_overflow h

example : Refines batched abstract := by
  have h1 := batched_refines_small
  have h2 := small_refines_abstract
  kayo_refine

example : Refines small small := by
  have h := small_total
  kayo_refine

end TacticTests

end KayoPrelude.Tests.M1Tests
