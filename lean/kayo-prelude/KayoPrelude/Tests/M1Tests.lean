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

def svcSim : SimUp svcImpl svcSpec :=
  SimUp.ofClosed (R := fun _ b => b = false)
    (init_sim := fun _ _ _ => ⟨false, rfl, rfl⟩)
    (step_sim := fun _ _ _ _ _ hs => hs.elim)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      subst hR
      cases ht with
      | abort h => exact h.elim
      | call h => exact h.elim
      | ret h =>
        obtain ⟨h1, h2⟩ := h
        subst h1 h2
        exact ⟨true,
          .intro (S := svcSpec) (sm := true) (es0 := [.e0]) (es1 := [])
            (.single (S := svcSpec) ⟨rfl, rfl, rfl⟩) (.ret ⟨rfl, rfl, rfl⟩) rfl⟩)

theorem svcImpl_total : svcImpl.Total where
  init_total _ _ := ⟨(), True.intro⟩
  progress _ _ := .inr ⟨[.e0], .ret () (.ok ()), (), .ret ⟨rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem svc_refines : Refines svcImpl svcSpec := ⟨svcImpl_total, fun _ h => h, ⟨svcSim⟩⟩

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
  answers _ _ _ es o _ h := ⟨es, o, h⟩

theorem layered_refines : Refines (client.layer svcImpl) (client.layer svcSpec) :=
  Refines.layer (Refines.refl client_total) svc_refines client_svc_compat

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

def walCrash : CrashModel store.St Obs :=
  .atomic Nat (fun s d => d = s.1) (fun d es s => es = [.e1] ∧ s = (d, 0))

theorem store_total : store.Total where
  init_total _ _ := ⟨(0, 0), rfl⟩
  progress s _ := .inl ⟨[], (s.1, s.2 + 1), .inl ⟨rfl, rfl⟩⟩
  receptive _ _ q := q.elim

def walCrashSim : CrashSim (SimUp.refl store) walCrash walCrash :=
  .atomic (fun d1 d2 => d2 = d1)
    (fun _ s1 s2 d1 hR hen hc => by
      subst hR
      exact ⟨d1, hen, hc, rfl⟩)
    (fun d1 d2 es s1 hD hr => by
      subst hD
      exact ⟨(), s1, hr, rfl⟩)

theorem walCrash_start (d : walCrash.Disk) : ∃ r, walCrash.recoverStart d r := ⟨d, rfl⟩

theorem walCrash_live (r : walCrash.Rec) : walCrash.RecEnabled r :=
  .inr ⟨[.e1], (r, 0), rfl, rfl⟩

theorem walCrash_reach (r : walCrash.Rec) (es : List Obs) (s : store.St)
    (h : walCrash.recoverDone r es s) : store.Reach s := by
  obtain ⟨_, hs⟩ := h
  subst hs
  exact .init (q := ()) True.intro rfl

theorem store_withCrash_total : (store.withCrash walCrash).Total :=
  Sem.withCrash_total store_total walCrash_start walCrash_live walCrash_reach

theorem store_crash_refines : Refines (store.withCrash walCrash) (store.withCrash walCrash) :=
  Refines.withCrash store_total (fun _ h => h) (SimUp.refl store) walCrashSim walCrash_start
    walCrash_live walCrash_reach

theorem volatile_lost_on_crash :
    (store.withCrash walCrash).Steps (.up ((5 : Nat), (3 : Nat))) [.e1] (.up ((5 : Nat), (0 : Nat))) :=
  .cons (S := store.withCrash walCrash) (s2 := .down (5 : Nat)) (es1 := []) (es2 := [.e1])
    (Crash.Step.crash (S := store) (C := walCrash) (s := ((5 : Nat), (3 : Nat)))
      (.inl ⟨[], ((5 : Nat), (4 : Nat)), .inl ⟨rfl, rfl⟩⟩) rfl)
    (.cons (S := store.withCrash walCrash) (s2 := .recovering (5 : Nat)) (es1 := []) (es2 := [.e1])
      (Crash.Step.recoverStart (S := store) (C := walCrash) rfl)
      (.single (S := store.withCrash walCrash)
        (Crash.Step.recoverDone (S := store) (C := walCrash) ⟨rfl, rfl⟩)) rfl) rfl

def replayCrash : CrashModel store.St Obs where
  Disk := Nat × Nat
  Rec := (Nat × Nat) × Bool
  crash s d := d.1 + d.2 = s.1
  recoverStart d r := r = (d, false)
  recoverStep r es r' := r.2 = false ∧ es = [] ∧ r' = ((r.1.1 + r.1.2, 0), true)
  recoverCrash r d := d = r.1
  recoverDone r es s := r.2 = true ∧ es = [.e1] ∧ s = (r.1.1, 0)

theorem replayCrash_live (r : replayCrash.Rec) : replayCrash.RecEnabled r := by
  obtain ⟨d, _ | _⟩ := r
  · exact .inl ⟨[], ((d.1 + d.2, 0), true), rfl, rfl, rfl⟩
  · exact .inr ⟨[.e1], (d.1, 0), rfl, rfl, rfl⟩

def replayCrashSim : CrashSim (SimUp.refl store) replayCrash walCrash :=
  .ofMeasure
    (D := fun d1 d2 => d2 = d1.1 + d1.2)
    (Rr := fun r1 r2 => r2 = r1.1.1 + r1.1.2 ∧ (r1.2 = true → r1.1.2 = 0))
    (measure := fun r => if r.2 then 0 else 1)
    (crash_sim := fun _ s1 s2 d1 hR hen hc => by
      subst hR
      exact ⟨d1.1 + d1.2, hen, hc, rfl⟩)
    (recover_start_sim := fun d1 d2 r1 hD hs => by
      subst hD hs
      exact ⟨d1.1 + d1.2, rfl, rfl, fun h => by cases h⟩)
    (recover_step_sim := fun r1 r2 es r1' hR hs => by
      obtain ⟨hp, he, hr⟩ := hs
      obtain ⟨hR, _⟩ := hR
      subst hR hr
      exact .inr ⟨he, by simp [hp], rfl, fun _ => rfl⟩)
    (recover_crash_sim := fun r1 r2 d1 hR _ hc => by
      obtain ⟨hR, _⟩ := hR
      subst hR hc
      exact ⟨r1.1.1 + r1.1.2, walCrash_live _, rfl, rfl⟩)
    (recover_done_sim := fun r1 r2 es s1 hR hd => by
      obtain ⟨hp, he, hs⟩ := hd
      obtain ⟨hR, hlog⟩ := hR
      subst hR he hs
      exact ⟨(), (r1.1.1 + r1.1.2, 0), ⟨rfl, rfl⟩, by rw [hlog hp]; rfl⟩)

theorem replay_crash_refines :
    Refines (store.withCrash replayCrash) (store.withCrash walCrash) :=
  Refines.withCrash store_total (fun _ h => h) (SimUp.refl store) replayCrashSim
    (fun d => ⟨(d, false), rfl⟩) replayCrash_live
    (fun r _ s h => by
      obtain ⟨_, _, hs⟩ := h
      subst hs
      exact .init (q := ()) True.intro rfl)

theorem replay_crash_during_recovery :
    (store.withCrash replayCrash).Steps (.down ((2 : Nat), (3 : Nat))) [.e1]
      (.up ((5 : Nat), (0 : Nat))) :=
  .cons (S := store.withCrash replayCrash) (s2 := .recovering (((2 : Nat), (3 : Nat)), false))
    (es1 := []) (es2 := [.e1])
    (Crash.Step.recoverStart (S := store) (C := replayCrash) rfl)
    (.cons (S := store.withCrash replayCrash) (s2 := .recovering (((5 : Nat), (0 : Nat)), true))
      (es1 := []) (es2 := [.e1])
      (Crash.Step.recoverStep (S := store) (C := replayCrash) ⟨rfl, rfl, rfl⟩)
      (.cons (S := store.withCrash replayCrash) (s2 := .down ((5 : Nat), (0 : Nat)))
        (es1 := []) (es2 := [.e1])
        (Crash.Step.recoverCrash (S := store) (C := replayCrash) (replayCrash_live _) rfl)
        (.cons (S := store.withCrash replayCrash)
          (s2 := .recovering (((5 : Nat), (0 : Nat)), false)) (es1 := []) (es2 := [.e1])
          (Crash.Step.recoverStart (S := store) (C := replayCrash) rfl)
          (.cons (S := store.withCrash replayCrash)
            (s2 := .recovering (((5 : Nat), (0 : Nat)), true)) (es1 := []) (es2 := [.e1])
            (Crash.Step.recoverStep (S := store) (C := replayCrash) ⟨rfl, rfl, rfl⟩)
            (.single (S := store.withCrash replayCrash)
              (Crash.Step.recoverDone (S := store) (C := replayCrash) ⟨rfl, rfl, rfl⟩))
            rfl) rfl) rfl) rfl) rfl

/--
info: 'KayoPrelude.Tests.M1Tests.replay_crash_refines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms replay_crash_refines

def stuckRecovery : CrashModel store.St Obs where
  Disk := Unit
  Rec := Unit
  crash _ _ := True
  recoverStart _ _ := True
  recoverStep _ _ _ := False
  recoverCrash _ _ := True
  recoverDone _ _ _ := False

theorem stuck_recovery_not_refined (spec : Sem Iface.empty unitIface Obs) :
    ¬ Refines (store.withCrash stuckRecovery) spec := fun h => by
  have hreach : (store.withCrash stuckRecovery).Reach (.recovering ()) :=
    .step (.step (.init (q := ()) True.intro ⟨(0, 0), rfl, rfl⟩)
      (Crash.Step.crash (S := store) (C := stuckRecovery) (d := ())
        (store_total.progress _ (.init (q := ()) True.intro rfl)) True.intro))
      (Crash.Step.recoverStart (S := store) (C := stuckRecovery) (r := ()) True.intro)
  rcases Sem.withCrash_recovering_enabled h.total hreach with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h

def stuckSem : Sem Iface.empty unitIface Obs where
  St := Unit
  init _ _ := True
  step _ _ _ := False
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def trivCrash : CrashModel stuckSem.St Obs :=
  .atomic Unit (fun _ _ => True) (fun _ es _ => es = [])

theorem stuckSem_not_enabled : ¬ stuckSem.Enabled () := by
  rintro (⟨_, _, h⟩ | ⟨_, _, _, h⟩)
  · exact h
  · cases h with
    | ret h => exact h
    | abort h => exact h
    | call h => exact h

theorem stuckSem_not_total : ¬ stuckSem.Total := fun h =>
  stuckSem_not_enabled (h.progress () (.init (q := ()) True.intro True.intro))

theorem stuck_withCrash_not_total : ¬ (stuckSem.withCrash trivCrash).Total := fun h =>
  stuckSem_not_enabled
    (Sem.withCrash_up_enabled h (.init (q := ()) True.intro ⟨(), True.intro, rfl⟩))

theorem stuck_crash_not_refined (spec : Sem Iface.empty unitIface Obs) :
    ¬ Refines (stuckSem.withCrash trivCrash) spec := fun h =>
  stuck_withCrash_not_total h.total

def slowCrash : CrashModel store.St Obs where
  Disk := Nat × Nat
  Rec := (Nat × Nat) × Nat
  crash s d := d.1 + d.2 = s.1
  recoverStart d r := r = (d, 2)
  recoverStep r es r' := ∃ n, r.2 = n + 1 ∧ es = [] ∧ r' = (r.1, n)
  recoverCrash r d := d = r.1
  recoverDone r es s := r.2 = 0 ∧ es = [.e1] ∧ s = (r.1.1 + r.1.2, 0)

theorem slowCrash_live (r : slowCrash.Rec) : slowCrash.RecEnabled r := by
  obtain ⟨d, _ | n⟩ := r
  · exact .inr ⟨[.e1], (d.1 + d.2, 0), rfl, rfl, rfl⟩
  · exact .inl ⟨[], (d, n), n, rfl, rfl, rfl⟩

def slowCrashSim : CrashSim (SimUp.refl store) slowCrash replayCrash :=
  .ofMeasure
    (D := fun d1 d2 => d2.1 + d2.2 = d1.1 + d1.2)
    (Rr := fun r1 r2 =>
      (r1.2 = 0 → r2.2 = true ∧ r2.1.2 = 0 ∧ r2.1.1 = r1.1.1 + r1.1.2) ∧
      (r1.2 ≠ 0 → r2.2 = false ∧ r2.1.1 + r2.1.2 = r1.1.1 + r1.1.2))
    (measure := fun r => r.2)
    (crash_sim := fun _ s1 s2 d1 hR hen hc => by
      subst hR
      exact ⟨d1, hen, hc, rfl⟩)
    (recover_start_sim := fun d1 d2 r1 hD hs => by
      subst hs
      exact ⟨(d2, false), rfl, ⟨fun h => (Nat.succ_ne_zero 1 h).elim, fun _ => ⟨rfl, hD⟩⟩⟩)
    (recover_step_sim := fun r1 r2 es r1' hR hs => by
      obtain ⟨n, hn, he, hr⟩ := hs
      subst hr
      obtain ⟨hf, hsum⟩ := hR.2 (by rw [hn]; exact Nat.succ_ne_zero n)
      cases n with
      | zero =>
        exact .inl ⟨((r2.1.1 + r2.1.2, 0), true), ⟨hf, he, rfl⟩,
          ⟨fun _ => ⟨rfl, rfl, hsum⟩, fun h => (h rfl).elim⟩⟩
      | succ m =>
        exact .inr ⟨he, by rw [hn]; exact Nat.lt_succ_self _,
          ⟨fun h => (Nat.succ_ne_zero m h).elim, fun _ => ⟨hf, hsum⟩⟩⟩)
    (recover_crash_sim := fun r1 r2 d1 hR _ hc => by
      subst hc
      refine ⟨r2.1, replayCrash_live _, rfl, ?_⟩
      obtain ⟨d, _ | n⟩ := r1
      · obtain ⟨_, h0, h1⟩ := hR.1 rfl
        show r2.1.1 + r2.1.2 = d.1 + d.2
        rw [h0, h1]
        rfl
      · exact (hR.2 (Nat.succ_ne_zero n)).2)
    (recover_done_sim := fun r1 r2 es s1 hR hd => by
      obtain ⟨h0, he, hs⟩ := hd
      obtain ⟨ht, _, hsum⟩ := hR.1 h0
      subst he hs
      exact ⟨(), (r2.1.1, 0), ⟨ht, rfl, rfl⟩, by rw [hsum]; rfl⟩)

def slowWalCrashSim :
    CrashSim ((SimUp.refl store).trans (SimUp.refl store)) slowCrash walCrash :=
  slowCrashSim.trans replayCrashSim

theorem slow_crash_refines : Refines (store.withCrash slowCrash) (store.withCrash walCrash) :=
  Refines.withCrash store_total (fun _ h => h) _ slowWalCrashSim
    (fun d => ⟨(d, 2), rfl⟩) slowCrash_live
    (fun r _ s h => by
      obtain ⟨_, _, hs⟩ := h
      subst hs
      exact .init (q := ()) True.intro rfl)

theorem slow_visible_crash_refines :
    Refines (store.withVisibleCrash slowCrash) (store.withVisibleCrash walCrash) :=
  Refines.withVisibleCrash slow_crash_refines.total (fun _ h => h) _ slowWalCrashSim

theorem slow_crash_trace_in_wal :
    (store.withCrash walCrash).Steps (.down (5 : Nat)) [.e1] (.up ((5 : Nat), (0 : Nat))) := by
  have hsteps : (store.withCrash slowCrash).Steps (.down ((2 : Nat), (3 : Nat))) [.e1]
      (.up ((5 : Nat), (0 : Nat))) :=
    .cons (S := store.withCrash slowCrash) (s2 := .recovering (((2 : Nat), (3 : Nat)), 2))
      (es1 := []) (es2 := [.e1])
      (Crash.Step.recoverStart (S := store) (C := slowCrash) rfl)
      (.cons (S := store.withCrash slowCrash) (s2 := .recovering (((2 : Nat), (3 : Nat)), 1))
        (es1 := []) (es2 := [.e1])
        (Crash.Step.recoverStep (S := store) (C := slowCrash) ⟨1, rfl, rfl, rfl⟩)
        (.cons (S := store.withCrash slowCrash)
          (s2 := .recovering (((2 : Nat), (3 : Nat)), 0)) (es1 := []) (es2 := [.e1])
          (Crash.Step.recoverStep (S := store) (C := slowCrash) ⟨0, rfl, rfl, rfl⟩)
          (.single (S := store.withCrash slowCrash)
            (Crash.Step.recoverDone (S := store) (C := slowCrash) ⟨rfl, rfl, rfl⟩))
          rfl) rfl) rfl
  have hR : (SimUp.withCrash _ slowWalCrashSim).R (.inr (.inl ()))
      (.down ((2 : Nat), (3 : Nat))) (.down (5 : Nat)) :=
    .down ⟨((2 : Nat), (3 : Nat)), rfl, rfl⟩
  obtain ⟨_, s2', h, hR'⟩ := (SimUp.withCrash _ slowWalCrashSim).steps hR hsteps
  cases hR' with
  | up hup =>
    obtain ⟨_, h1, h2⟩ := hup
    subst h1 h2
    exact h

/--
info: 'KayoPrelude.Tests.M1Tests.slow_crash_refines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms slow_crash_refines

def epochStore : Store where
  St := Nat × Nat
  init _ s := s = (0, 0)
  step s es s' := es = [] ∧ s' = (s.1, s.2 + 1)
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

@[reducible] def epochCrash : CrashModel epochStore.St Obs where
  Disk := Nat
  Rec := Nat
  crash s d := d = s.1
  recoverStart d r := r = d + 1
  recoverStep _ _ _ := False
  recoverCrash r d := d = r
  recoverDone r es s := r ≠ 0 ∧ es = [.e1] ∧ s = (r, 0)

theorem epochStore_reach_epoch {s : epochStore.St} (h : epochStore.Reach s) : s.1 = 0 := by
  induction h with
  | init _ hinit =>
    cases hinit
    rfl
  | step _ hstep ih =>
    obtain ⟨_, hs⟩ := hstep
    subst hs
    exact ih
  | afterCall _ hcall _ _ => exact hcall.elim

theorem epoch_recovery_leaves_crash_free_reach :
    ¬ ∀ r es s, epochCrash.recoverDone r es s → epochStore.Reach s := fun h =>
  Nat.succ_ne_zero 0 (epochStore_reach_epoch (h 1 [.e1] (1, 0) ⟨Nat.succ_ne_zero 0, rfl, rfl⟩))

theorem epoch_recovery_not_everywhere_live : ¬ ∀ r, epochCrash.RecEnabled r := fun h => by
  rcases h 0 with ⟨_, _, h⟩ | ⟨_, _, h, _⟩
  · exact h
  · exact h rfl

def epochInv : CrashInvariant epochStore epochCrash where
  up _ := True
  down _ := True
  recovering r := r ≠ 0
  init_inv _ _ _ _ := True.intro
  step_inv _ _ _ _ _ := True.intro
  after_call_inv _ _ _ _ _ _ _ _ _ := True.intro
  crash_inv _ _ _ _ _ := True.intro
  recover_start_inv d r _ h := by
    cases h
    exact Nat.succ_ne_zero d
  recover_step_inv _ _ _ _ h := h.elim
  recover_crash_inv _ _ _ _ _ := True.intro
  recover_done_inv _ _ _ _ _ := True.intro

theorem epochStore_enabled (s : epochStore.St) : epochStore.Enabled s :=
  .inl ⟨[], (s.1, s.2 + 1), rfl, rfl⟩

theorem epochCrash_live (r : epochCrash.Rec) (hr : r ≠ 0) : epochCrash.RecEnabled r :=
  .inr ⟨[.e1], (r, 0), hr, rfl, rfl⟩

theorem epoch_withCrash_total : (epochStore.withCrash epochCrash).Total :=
  Sem.withCrash_total_reach (fun _ _ => ⟨(0, 0), rfl⟩) (fun s _ => epochStore_enabled s)
    (fun _ _ q => q.elim) (fun d _ => ⟨d + 1, rfl⟩)
    (fun r h => epochCrash_live r (epochInv.reach h))

theorem epoch_crash_refines :
    Refines (epochStore.withCrash epochCrash) (epochStore.withCrash epochCrash) :=
  Refines.withCrash_reach (fun _ _ => ⟨(0, 0), rfl⟩) (fun _ h => h) (SimUp.refl epochStore)
    (CrashSim.refl epochCrash) (fun s _ => epochStore_enabled s) (fun _ _ q => q.elim)
    (fun d _ => ⟨d + 1, rfl⟩) (fun r h => epochCrash_live r (epochInv.reach h))

theorem epoch_crash_refines_inv :
    Refines (epochStore.withCrash epochCrash) (epochStore.withCrash epochCrash) :=
  Refines.withCrash_inv epochInv (fun _ _ => ⟨(0, 0), rfl⟩) (fun _ h => h)
    (SimUp.refl epochStore) (CrashSim.refl epochCrash) (fun s _ => epochStore_enabled s)
    (fun _ _ q => q.elim) (fun d _ => ⟨d + 1, rfl⟩) epochCrash_live

theorem epoch_visible_crash_refines :
    Refines (epochStore.withVisibleCrash epochCrash) (epochStore.withVisibleCrash epochCrash) :=
  Refines.withVisibleCrash epoch_withCrash_total (fun _ h => h) (SimUp.refl epochStore)
    (CrashSim.refl epochCrash)

theorem epoch_bumped_reachable :
    (epochStore.withCrash epochCrash).Reach (.up ((1 : Nat), (0 : Nat))) :=
  .step (.step (.step (.init (q := ()) True.intro ⟨(0, 0), rfl, rfl⟩)
    (Crash.Step.crash (S := epochStore) (C := epochCrash) (d := (0 : Nat))
      (epochStore_enabled (0, 0)) rfl))
    (Crash.Step.recoverStart (S := epochStore) (C := epochCrash) (r := (1 : Nat)) rfl))
    (Crash.Step.recoverDone (S := epochStore) (C := epochCrash) (es := [.e1])
      ⟨Nat.succ_ne_zero 0, rfl, rfl⟩)

theorem epoch_bumped_not_crash_free : ¬ epochStore.Reach ((1 : Nat), (0 : Nat)) := fun h =>
  Nat.succ_ne_zero 0 (epochStore_reach_epoch h)

/--
info: 'KayoPrelude.Tests.M1Tests.epoch_crash_refines' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms epoch_crash_refines

inductive DurEv where
  | ack
  | saw (durable : Bool)
  deriving DecidableEq, Repr

abbrev DurStore := Sem Iface.empty unitIface DurEv

def syncedStore : DurStore where
  St := Bool
  init _ s := s = false
  step s es s' := (s = false ∧ es = [.ack] ∧ s' = true) ∨ (s = true ∧ es = [] ∧ s' = true)
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def syncedCrash : CrashModel syncedStore.St DurEv :=
  .atomic Bool (fun s d => d = s) (fun d es s => es = [.saw d] ∧ s = d)

def unsyncedStore : DurStore where
  St := Bool × Bool
  init _ s := s = (false, false)
  step s es s' := (s = (false, false) ∧ es = [.ack] ∧ s' = (true, false)) ∨
    (s.1 = true ∧ es = [] ∧ s' = (true, true))
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def unsyncedCrash : CrashModel unsyncedStore.St DurEv :=
  .atomic Bool (fun s d => d = s.2) (fun d es s => es = [.saw d] ∧ s = (d, d))

theorem unsynced_ack_lost :
    (unsyncedStore.withVisibleCrash unsyncedCrash).Steps (.up (false, false))
      [.inl .ack, .inr .crash, .inl (.saw false)] (.up (false, false)) :=
  .cons (S := unsyncedStore.withVisibleCrash unsyncedCrash) (s2 := .up (true, false))
    (es1 := [.inl .ack]) (es2 := [.inr .crash, .inl (.saw false)])
    (Crash.VStep.run (S := unsyncedStore) (C := unsyncedCrash) (es := [.ack])
      (.inl ⟨rfl, rfl, rfl⟩) rfl)
    (.cons (S := unsyncedStore.withVisibleCrash unsyncedCrash) (s2 := .down false)
      (es1 := [.inr .crash]) (es2 := [.inl (.saw false)])
      (Crash.VStep.crash (S := unsyncedStore) (C := unsyncedCrash) (s := (true, false))
        (.inl ⟨[], (true, true), .inr ⟨rfl, rfl, rfl⟩⟩) rfl)
      (.cons (S := unsyncedStore.withVisibleCrash unsyncedCrash) (s2 := .recovering false)
        (es1 := []) (es2 := [.inl (.saw false)])
        (Crash.VStep.recoverStart (S := unsyncedStore) (C := unsyncedCrash) rfl)
        (.single (S := unsyncedStore.withVisibleCrash unsyncedCrash)
          (Crash.VStep.recoverDone (S := unsyncedStore) (C := unsyncedCrash)
            (es := [.saw false]) ⟨rfl, rfl⟩ rfl)) rfl) rfl) rfl

theorem unsynced_ack_lost_silent :
    (unsyncedStore.withCrash unsyncedCrash).Steps (.up (false, false))
      [.ack, .saw false] (.up (false, false)) :=
  Sem.withVisibleCrash_steps_erase unsynced_ack_lost

def syncedDurable : Crash.St syncedStore syncedCrash → Prop
  | .up s => s = true
  | .down d => d = true
  | .recovering r => r = true

theorem synced_durable_step {s s' : Crash.St syncedStore syncedCrash}
    {ves : List (DurEv ⊕ CrashEv)} (h : Crash.VStep syncedStore syncedCrash s ves s')
    (hs : syncedDurable s) : syncedDurable s' ∧ Sum.inl (DurEv.saw false) ∉ ves := by
  cases h with
  | @run s0 s1 es ves hstep hv =>
    have hs : s0 = true := hs
    rcases hstep with ⟨a, _, _⟩ | ⟨_, b, c⟩
    · rw [hs] at a
      cases a
    · subst b c hv
      exact ⟨rfl, by simp⟩
  | @crash s0 d hen hc =>
    have hs : s0 = true := hs
    have hc : d = s0 := hc
    exact ⟨hc.trans hs, by simp⟩
  | @recoverStart d r hstart =>
    have hs : d = true := hs
    have hstart : r = d := hstart
    exact ⟨hstart.trans hs, by simp⟩
  | recoverStep hstep _ => exact hstep.elim
  | @recoverCrash r d hen hc =>
    have hs : r = true := hs
    have hc : d = r := hc
    exact ⟨hc.trans hs, by simp⟩
  | @recoverDone r es ves s0 hdone hv =>
    have hs : r = true := hs
    obtain ⟨he, hd⟩ := hdone
    subst he hv hs
    exact ⟨hd, by simp⟩

theorem synced_durable_steps {s s' : (syncedStore.withVisibleCrash syncedCrash).St}
    {ves : List (DurEv ⊕ CrashEv)}
    (h : (syncedStore.withVisibleCrash syncedCrash).Steps s ves s') (hs : syncedDurable s) :
    Sum.inl (DurEv.saw false) ∉ ves := by
  induction h with
  | refl s => simp
  | cons h1 _ he ih =>
    obtain ⟨hs', hn⟩ := synced_durable_step h1 hs
    subst he
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hn hm
    · exact ih hs' hm

theorem synced_never_loses_ack_from {s s' : (syncedStore.withVisibleCrash syncedCrash).St}
    {ves : List (DurEv ⊕ CrashEv)}
    (h : (syncedStore.withVisibleCrash syncedCrash).Steps s ves s') (hs : s = .up false)
    (hv : ves = [.inl .ack, .inr .crash, .inl (.saw false)]) : False := by
  cases h with
  | refl => cases hv
  | cons h1 hrest he =>
    subst hs hv
    cases h1 with
    | run hstep hv =>
      rcases hstep with ⟨_, b, c⟩ | ⟨a, _, _⟩
      · subst b c hv
        simp at he
        subst he
        exact synced_durable_steps hrest rfl (by simp)
      · cases a
    | crash hen hc => simp at he

theorem synced_never_loses_ack {s' : (syncedStore.withVisibleCrash syncedCrash).St} :
    ¬ (syncedStore.withVisibleCrash syncedCrash).Steps (.up false)
      [.inl .ack, .inr .crash, .inl (.saw false)] s' :=
  fun h => synced_never_loses_ack_from h rfl rfl

theorem unsynced_visible_crash_not_refined :
    ¬ Refines (unsyncedStore.withVisibleCrash unsyncedCrash)
      (syncedStore.withVisibleCrash syncedCrash) := fun h => by
  obtain ⟨sim⟩ := h.sim
  obtain ⟨i, s2, hinit, hR⟩ :=
    sim.init_sim () (.up (false, false)) ⟨(false, false), rfl, rfl⟩
  obtain ⟨s0, hs0, rfl⟩ := hinit
  cases hs0
  obtain ⟨_, s2', hsteps, _⟩ := sim.steps hR unsynced_ack_lost
  exact synced_never_loses_ack hsteps

/--
info: 'KayoPrelude.Tests.M1Tests.unsynced_visible_crash_not_refined' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms unsynced_visible_crash_not_refined

theorem synced_visible_crash_refines :
    Refines (syncedStore.withVisibleCrash syncedCrash)
      (syncedStore.withVisibleCrash syncedCrash) :=
  Refines.withVisibleCrash
    (Sem.withCrash_total_reach (fun _ _ => ⟨false, rfl⟩)
      (fun s _ => by
        cases s with
        | false => exact .inl ⟨[.ack], true, .inl ⟨rfl, rfl, rfl⟩⟩
        | true => exact .inl ⟨[], true, .inr ⟨rfl, rfl, rfl⟩⟩)
      (fun _ _ q => q.elim) (fun d _ => ⟨d, rfl⟩)
      (fun r _ => .inr ⟨[.saw r], r, rfl, rfl⟩))
    (fun _ h => h) (SimUp.refl syncedStore) (CrashSim.refl syncedCrash)

def forgetful : DurStore where
  St := Bool
  init _ s := s = false
  step s es s' := (s = false ∧ es = [.ack] ∧ s' = true) ∨ (s = true ∧ es = [] ∧ s' = true) ∨
    (s = true ∧ es = [] ∧ s' = false)
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def amnesia : CrashModel Bool DurEv :=
  .atomic Unit (fun _ _ => True) (fun _ es s => es = [] ∧ s = false)

theorem syncedStore_enabled (s : syncedStore.St) : syncedStore.Enabled s := by
  cases s with
  | false => exact .inl ⟨[.ack], true, .inl ⟨rfl, rfl, rfl⟩⟩
  | true => exact .inl ⟨[], true, .inr ⟨rfl, rfl, rfl⟩⟩

theorem forgetful_enabled (s : forgetful.St) : forgetful.Enabled s := by
  cases s with
  | false => exact .inl ⟨[.ack], true, .inl ⟨rfl, rfl, rfl⟩⟩
  | true => exact .inl ⟨[], true, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩

theorem amnesia_live (r : Unit) : (amnesia : CrashModel syncedStore.St DurEv).RecEnabled r :=
  .inr ⟨[], false, rfl, rfl⟩

theorem forgetful_withCrash_total : (forgetful.withCrash amnesia).Total :=
  Sem.withCrash_total_reach (fun _ _ => ⟨false, rfl⟩) (fun s _ => forgetful_enabled s)
    (fun _ _ q => q.elim) (fun d _ => ⟨d, rfl⟩) (fun _ _ => .inr ⟨[], false, rfl, rfl⟩)

theorem synced_amnesia_forgets :
    (syncedStore.withCrash amnesia).Plus (.up true) [] (.up false) :=
  .cons (S := syncedStore.withCrash amnesia) (s2 := .down ()) (es1 := []) (es2 := [])
    (Crash.Step.crash (S := syncedStore) (C := amnesia) (syncedStore_enabled true) True.intro)
    (.cons (S := syncedStore.withCrash amnesia) (s2 := .recovering ()) (es1 := []) (es2 := [])
      (Crash.Step.recoverStart (S := syncedStore) (C := amnesia) rfl)
      (.single (S := syncedStore.withCrash amnesia)
        (Crash.Step.recoverDone (S := syncedStore) (C := amnesia) ⟨rfl, rfl⟩)) rfl) rfl

def forgetfulSilentSim : SimUp (forgetful.withCrash amnesia) (syncedStore.withCrash amnesia) :=
  .ofClosed (fun s1 s2 => s2 = s1)
    (fun _ s1 h => ⟨s1, h, rfl⟩)
    (fun s1 es s1' s2 hR hs => by
      cases hs with
      | run hstep =>
        subst hR
        rcases hstep with h | h | ⟨a, b, c⟩
        · exact ⟨_, .single (S := syncedStore.withCrash amnesia)
            (Crash.Step.run (S := syncedStore) (C := amnesia) (.inl h)), rfl⟩
        · exact ⟨_, .single (S := syncedStore.withCrash amnesia)
            (Crash.Step.run (S := syncedStore) (C := amnesia) (.inr h)), rfl⟩
        · subst a b c
          exact ⟨_, synced_amnesia_forgets, rfl⟩
      | crash _ hc =>
        subst hR
        exact ⟨_, .single (S := syncedStore.withCrash amnesia)
          (Crash.Step.crash (S := syncedStore) (C := amnesia) (syncedStore_enabled _) hc), rfl⟩
      | recoverStart h =>
        subst hR
        exact ⟨_, .single (S := syncedStore.withCrash amnesia)
          (Crash.Step.recoverStart (S := syncedStore) (C := amnesia) h), rfl⟩
      | recoverStep h => exact h.elim
      | recoverCrash _ h =>
        subst hR
        exact ⟨_, .single (S := syncedStore.withCrash amnesia)
          (Crash.Step.recoverCrash (S := syncedStore) (C := amnesia) (amnesia_live _) h), rfl⟩
      | recoverDone h =>
        subst hR
        exact ⟨_, .single (S := syncedStore.withCrash amnesia)
          (Crash.Step.recoverDone (S := syncedStore) (C := amnesia) h), rfl⟩)
    (fun s1 es k s1' s2 _ ht => by
      cases ht with
      | ret h => cases h with | mk h => exact h.elim
      | abort h => cases h with | mk h => exact h.elim
      | call h => cases h with | mk h => exact h.elim)

theorem forgetful_silent_crash_refines :
    Refines (forgetful.withCrash amnesia) (syncedStore.withCrash amnesia) :=
  ⟨forgetful_withCrash_total, fun _ h => h, ⟨forgetfulSilentSim⟩⟩

theorem forgetful_double_ack :
    (forgetful.withVisibleCrash amnesia).Steps (.up false) [.inl .ack, .inl .ack] (.up true) :=
  .cons (S := forgetful.withVisibleCrash amnesia) (s2 := .up true)
    (es1 := [.inl .ack]) (es2 := [.inl .ack])
    (Crash.VStep.run (S := forgetful) (C := amnesia) (es := [.ack]) (.inl ⟨rfl, rfl, rfl⟩) rfl)
    (.cons (S := forgetful.withVisibleCrash amnesia) (s2 := .up false)
      (es1 := []) (es2 := [.inl .ack])
      (Crash.VStep.run (S := forgetful) (C := amnesia) (es := [])
        (.inr (.inr ⟨rfl, rfl, rfl⟩)) rfl)
      (.single (S := forgetful.withVisibleCrash amnesia)
        (Crash.VStep.run (S := forgetful) (C := amnesia) (es := [.ack])
          (.inl ⟨rfl, rfl, rfl⟩) rfl)) rfl) rfl

theorem forgetful_double_ack_silent :
    (forgetful.withCrash amnesia).Steps (.up false) [.ack, .ack] (.up true) :=
  Sem.withVisibleCrash_steps_erase forgetful_double_ack

theorem synced_acked_quiet {s s' : (syncedStore.withVisibleCrash amnesia).St}
    {ves : List (DurEv ⊕ CrashEv)}
    (h : (syncedStore.withVisibleCrash amnesia).Steps s ves s') (hs : s = .up true)
    (hc : Sum.inr CrashEv.crash ∉ ves) : ves = [] := by
  induction h with
  | refl s => rfl
  | cons h1 _ he ih =>
    subst hs he
    cases h1 with
    | run hstep hv =>
      rcases hstep with ⟨a, _, _⟩ | ⟨_, b, c⟩
      · cases a
      · subst b c hv
        exact ih rfl (fun hm => hc (List.mem_append.mpr (.inr hm)))
    | crash _ _ => exact (hc (List.mem_append.mpr (.inl (List.mem_singleton.mpr rfl)))).elim

theorem synced_no_double_ack_from {s s' : (syncedStore.withVisibleCrash amnesia).St}
    {ves : List (DurEv ⊕ CrashEv)}
    (h : (syncedStore.withVisibleCrash amnesia).Steps s ves s') (hs : s = .up false)
    (hv : ves = [.inl .ack, .inl .ack]) : False := by
  cases h with
  | refl => cases hv
  | cons h1 hrest he =>
    subst hs hv
    cases h1 with
    | run hstep hv =>
      rcases hstep with ⟨_, b, c⟩ | ⟨a, _, _⟩
      · subst b c hv
        simp at he
        subst he
        have := synced_acked_quiet hrest rfl (by simp)
        simp at this
      · cases a
    | crash hen hc => simp at he

theorem synced_no_double_ack {s' : (syncedStore.withVisibleCrash amnesia).St} :
    ¬ (syncedStore.withVisibleCrash amnesia).Steps (.up false) [.inl .ack, .inl .ack] s' :=
  fun h => synced_no_double_ack_from h rfl rfl

theorem forgetful_visible_crash_not_refined :
    ¬ Refines (forgetful.withVisibleCrash amnesia) (syncedStore.withVisibleCrash amnesia) :=
  fun h => by
    obtain ⟨sim⟩ := h.sim
    obtain ⟨i, s2, hinit, hR⟩ := sim.init_sim () (.up false) ⟨false, rfl, rfl⟩
    obtain ⟨s0, hs0, rfl⟩ := hinit
    cases hs0
    obtain ⟨_, s2', hsteps, _⟩ := sim.steps hR forgetful_double_ack
    exact synced_no_double_ack hsteps

theorem synced_amnesia_double_ack_silent :
    ∃ s', (syncedStore.withCrash amnesia).Steps (.up false) [.ack, .ack] s' := by
  obtain ⟨_, s', h, _⟩ := forgetfulSilentSim.steps (i := ()) (s2 := .up false) rfl
    forgetful_double_ack_silent
  exact ⟨s', h⟩

theorem synced_crash_refines_by_erasure :
    Refines (syncedStore.withCrash syncedCrash) (syncedStore.withCrash syncedCrash) :=
  synced_visible_crash_refines.hideCrashEv

/--
info: 'KayoPrelude.Tests.M1Tests.forgetful_silent_crash_refines' does not depend on any axioms
-/
#guard_msgs in
#print axioms forgetful_silent_crash_refines

/--
info: 'KayoPrelude.Tests.M1Tests.forgetful_visible_crash_not_refined' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms forgetful_visible_crash_not_refined

def bottom (E F : Iface) (Ev : Type) : Sem E F Ev where
  St := Empty
  accepts _ := False
  init _ _ := False
  step _ _ _ := False
  ret _ _ _ _ := False
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem bottom_total (E F : Iface) (Ev : Type) : (bottom E F Ev).Total :=
  ⟨fun _ h => h.elim, fun s _ => s.elim, fun s => s.elim⟩

theorem bottom_not_refines {E F : Iface} {Ev : Type} (spec : Sem E F Ev)
    (h : ∃ q, spec.accepts q) : ¬ Refines (bottom E F Ev) spec := fun hr =>
  h.elim fun q hq => hr.accepts_mono q hq

theorem bottom_not_refines_abstract : ¬ Refines (bottom Iface.empty unitIface Obs) abstract :=
  bottom_not_refines abstract ⟨(), True.intro⟩

theorem refines_accepted_init : ∃ s1 s2, batched.init () s1 ∧ abstract.init () s2 :=
  batched_refines_abstract.accepted_init (q := ()) True.intro

abbrev NatMachine := Sem Iface.empty unitIface Nat

def fine : NatMachine where
  St := Nat
  init _ s := s = 0
  step s es s' := (s = 0 ∧ es = [0] ∧ s' = 1) ∨ (s = 1 ∧ es = [1] ∧ s' = 2)
  ret _ s es o := s = 2 ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def coarse : NatMachine where
  St := Nat
  init _ s := s = 0
  step s es s' := s = 0 ∧ es = [0, 1] ∧ s' = 1
  ret _ s es o := s = 1 ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem coarse_plus {s s' : coarse.St} {es : List Nat} (h : coarse.Plus s es s') : es = [0, 1] := by
  cases h with
  | single hs => exact hs.2.1
  | cons hs hp' he =>
    cases hp' with
    | single hs' => exact absurd (hs.2.2.symm.trans hs'.1) Nat.one_ne_zero
    | cons hs' _ _ => exact absurd (hs.2.2.symm.trans hs'.1) Nat.one_ne_zero

theorem fine_not_sim_coarse : ¬ Nonempty (SimUp fine coarse) := by
  intro ⟨sim⟩
  obtain ⟨i, s2, h2, hR⟩ := sim.init_sim () (0 : Nat) rfl
  rcases sim.step_sim i (0 : Nat) [0] (1 : Nat) s2 hR (.inl ⟨rfl, rfl, rfl⟩) with
    ⟨_, _, hp, _⟩ | ⟨he, _⟩
  · exact absurd (coarse_plus hp) (by decide)
  · cases he

theorem fine_reach {s : fine.St} (h : fine.Reach s) :
    s = (0 : Nat) ∨ s = (1 : Nat) ∨ s = (2 : Nat) := by
  induction h with
  | init _ hi => exact .inl hi
  | step _ hs _ =>
    rcases hs with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  | afterCall _ hc _ _ => exact hc.elim

theorem fine_total : fine.Total where
  init_total _ _ := ⟨(0 : Nat), rfl⟩
  progress s hr := by
    rcases fine_reach hr with h | h | h <;> subst h
    · exact .inl ⟨[0], (1 : Nat), .inl ⟨rfl, rfl, rfl⟩⟩
    · exact .inl ⟨[1], (2 : Nat), .inr ⟨rfl, rfl, rfl⟩⟩
    · exact .inr ⟨[], .ret () (.ok ()), (2 : Nat), .ret ⟨rfl, rfl, rfl⟩⟩
  receptive _ _ q := q.elim

def fineCoarseAtom : SimUp fine coarse.atomize :=
  SimUp.ofClosed
    (R := fun (a : Nat) (st : List Nat × AtomK Nat Iface.empty unitIface) =>
      (a = 0 ∧ st = ([], .st 0)) ∨ (a = 1 ∧ st = ([1], .st 1)) ∨ (a = 2 ∧ st = ([], .st 1)))
    (init_sim := fun _ _ h => ⟨([], .st (0 : Nat)), ⟨(0 : Nat), rfl, rfl⟩, .inl ⟨h, rfl⟩⟩)
    (step_sim := by
      intro s1 es s1' s2 hR hs
      rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> subst h1 h2 h3
      · rcases hR with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · subst h
          exact ⟨([1], .st (1 : Nat)),
            .cons (S := coarse.atomize) (s2 := ([0, 1], .st (1 : Nat))) (es1 := []) (es2 := [0])
              (Atom.Step.load (S := coarse) (s := (0 : Nat)) ⟨rfl, rfl, rfl⟩)
              (.single (S := coarse.atomize) Atom.Step.emit) rfl,
            .inr (.inl ⟨rfl, rfl⟩)⟩
        · cases h
        · cases h
      · rcases hR with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · cases h
        · subst h
          exact ⟨([], .st (1 : Nat)), .single (S := coarse.atomize) Atom.Step.emit,
            .inr (.inr ⟨rfl, rfl⟩)⟩
        · cases h)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      cases ht with
      | abort h => exact h.elim
      | call h => exact h.elim
      | ret h =>
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        rcases hR with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · cases h
        · subst h
          exact ⟨([], .ret () (.ok ())),
            .intro (S := coarse.atomize) (sm := ([], .ret () (.ok ()))) (es0 := []) (es1 := [])
              (.single (S := coarse.atomize)
                (Atom.Step.ret (S := coarse) (s := (1 : Nat)) (q := ()) ⟨rfl, rfl, rfl⟩))
              (.ret Atom.Ret.mk) rfl⟩)

theorem fine_refines_coarse_atom : Refines fine coarse.atomize :=
  ⟨fine_total, fun _ h => h, ⟨fineCoarseAtom⟩⟩

theorem fine_atom_refines_coarse_atom : Refines fine.atomize coarse.atomize :=
  fine_refines_coarse_atom.atomizeLeft

theorem fine_behaviour_is_coarse :
    ∃ s2 s2', coarse.init () s2 ∧ coarse.EndsWith s2 [0, 1] (.ret () (.ok ())) s2' :=
  fine_refines_coarse_atom.atomize_behav (q := ()) (s1 := (0 : Nat)) (s1' := (2 : Nat)) rfl
    (.intro (S := fine) (sm := (2 : Nat)) (es0 := [0, 1]) (es1 := [])
      (.cons (S := fine) (s2 := (1 : Nat)) (es1 := [0]) (es2 := [1]) (.inl ⟨rfl, rfl, rfl⟩)
        (.single (S := fine) (.inr ⟨rfl, rfl, rfl⟩)) rfl)
      (.ret ⟨rfl, rfl, rfl⟩) rfl)

theorem batched_atom_refines_abstract_atom : Refines batched.atomize abstract.atomize :=
  batched_refines_abstract.atomize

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

theorem coin_has_good_sample : ∃ ω, Refines (coin ω) small := coin_half.exists_good (by decide)

theorem coin_exact_everywhere (ω : Bool) : Refines small abstract := small_exact.exact ω

example : ErrBound.dyadic 1 2 + ErrBound.dyadic 1 3 ≤ ErrBound.dyadic 1 1 + ErrBound.dyadic 1 2 :=
  ErrBound.add_le_add (by decide) (by decide)

example (a b c : ErrBound) : a + b + c = a + (b + c) := ErrBound.add_assoc a b c

example : (Sample.support (Ω := Bool × Fin 3)).length = 6 := by decide

example : ¬ (ErrBound.dyadic 1 1 ≤ ErrBound.dyadic 1 2) := by decide

abbrev natIface : Iface := ⟨Nat, fun _ => Nat⟩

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

theorem ctSpec_kind {s s' : ctSpec.St} {es : List LeakEv} {k : End Iface.empty unitIface}
    (h : ctSpec.EndsWith s es k s') : (k.obs : RunObs Iface.empty Nat) = .ret := by
  cases h with
  | intro _ ht _ =>
    cases ht with
    | abort h => exact h.elim
    | call h => exact h.elim
    | ret _ => rfl

theorem ctSpec_ct : NonInterferent ctSpec (fun s => disclosed s.1) leakOf :=
  NonInterferent.ofClosed
    (ends := by
      intro q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1 hi2 hd he1 he2
      refine ⟨?_, (ctSpec_kind he1).trans (ctSpec_kind he2).symm⟩
      rw [ctSpec_ends he1 hi1, ctSpec_ends he2 hi2]
      have hd' : (s1.1.pubIo, digest s1.1.key) = (s2.1.pubIo, digest s2.1.key) := hd
      have hp : s1.1.pubIo = s2.1.pubIo := congrArg Prod.fst hd'
      have hk : digest s1.1.key = digest s2.1.key := congrArg Prod.snd hd'
      show [s1.1.pubIo, digest s1.1.key] = [s2.1.pubIo, digest s2.1.key]
      rw [hp, hk])
    (steps := by
      intro q1 q2 s1 s2 es1 es2 s1' s2' hi1 hi2 hd hs1 hs2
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
          exact .inl (List.prefix_refl _))
    (mixed := by
      intro q1 q2 s1 s2 es1 es2 k2 s1' s2' hi1 hi2 hd hs1 he2
      have hd' : (s1.1.pubIo, digest s1.1.key) = (s2.1.pubIo, digest s2.1.key) := hd
      have hp : s1.1.pubIo = s2.1.pubIo := congrArg Prod.fst hd'
      rw [ctSpec_ends he2 hi2]
      rcases ctSpec_steps hs1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · subst h1
        exact List.nil_prefix
      · subst h1
        rw [← hp]
        exact ⟨[digest s2.1.key], rfl⟩)

def ctBatched : CtMachine where
  St := Secret
  init _ _ := True
  step _ _ _ := False
  ret _ s es o := es = [.io s.pubIo, .digest (digest s.key)] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def ctBatchedSim : SimUp ctBatched ctSpec :=
  SimUp.ofClosed (R := fun a b => b = (a, false))
    (init_sim := fun _ s1 _ => ⟨(s1, false), rfl, rfl⟩)
    (step_sim := fun _ _ _ _ _ hs => hs.elim)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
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
            (.single (S := ctSpec) ⟨rfl, rfl, rfl⟩) (.ret ⟨rfl, rfl, rfl⟩) rfl⟩)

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

def ctCachedSim : SimUp ctCached ctBatched :=
  SimUp.ofClosed (R := fun a b => b = ⟨a.1, a.2.1⟩)
    (init_sim := fun _ s1 _ => ⟨⟨s1.1, s1.2.1⟩, True.intro, rfl⟩)
    (step_sim := fun _ _ _ _ _ hs => hs.elim)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      subst hR
      cases ht with
      | abort h => exact h.elim
      | call h => exact h.elim
      | ret h =>
        obtain ⟨h0, h1, h2⟩ := h
        subst h1 h2
        refine ⟨⟨s1.1, s1.2.1⟩, .ofTerm (.ret (S := ctBatched) ?_)⟩
        exact ⟨by rw [h0], rfl⟩)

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
  (ctCached_ct.ends (q1 := ()) (q2 := ()) h1 h2
    (show (s1.1, s1.2.2) = (s2.1, s2.2.2) by rw [hpub, hdig]) he1 he2).1

def leaky : Sem Iface.empty unitIface Bool where
  St := Bool
  init _ _ := True
  step s es s' := s = true ∧ es = [true] ∧ s' = true
  ret _ s es o := s = false ∧ es = [false] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem leaky_total : leaky.Total where
  init_total _ _ := ⟨true, True.intro⟩
  progress s _ := by
    cases s with
    | true => exact .inl ⟨[true], true, rfl, rfl, rfl⟩
    | false => exact .inr ⟨[false], .ret () (.ok ()), false, .ret ⟨rfl, rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem leaky_rejected :
    ¬ NonInterferent leaky (fun _ => ()) (some : Bool → Option Bool) := by
  intro h
  have hp := h.mixed (q1 := ()) (q2 := ()) (s1 := true) (s2 := false) (s1' := true)
    (s2' := false) (es1 := [true]) (es2 := [false]) (k2 := .ret () (.ok ())) True.intro
    True.intro rfl (.single (S := leaky) ⟨rfl, rfl, rfl⟩)
    (.ofTerm (.ret (S := leaky) ⟨rfl, rfl, rfl⟩))
  simp [leakTrace] at hp

def retOrAbort : Sem Iface.empty unitIface Bool where
  St := Bool
  init _ _ := True
  step _ _ _ := False
  ret _ s es o := s = false ∧ es = [] ∧ o = .ok ()
  abort s es c := s = true ∧ es = [] ∧ c = 1
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem retOrAbort_rejected :
    ¬ NonInterferent retOrAbort (fun _ => ()) (some : Bool → Option Bool) := by
  intro h
  have hk := (h.ends (q1 := ()) (q2 := ()) (s1 := false) (s2 := true) (s1' := false)
    (s2' := true) (es1 := []) (es2 := []) (k1 := .ret () (.ok ())) (k2 := .abort 1) True.intro
    True.intro rfl (.ofTerm (.ret (S := retOrAbort) ⟨rfl, rfl, rfl⟩))
    (.ofTerm (.abort (S := retOrAbort) ⟨rfl, rfl, rfl⟩))).2
  cases hk

theorem differing_answers_excused :
    ObsCompat (E := natIface) (L := Nat)
      [.call 7, .answer 7 (.ok 1), .ev 1, .ret] [.call 7, .answer 7 (.ok 2), .ev 2, .ret] :=
  .cons _ (.diverge _ _ (by intro h; cases h))

theorem same_answer_not_excused :
    ¬ ObsCompat (E := natIface) (L := Nat)
      [.call 7, .answer 7 (.ok 1), .ev 1, .ret] [.call 7, .answer 7 (.ok 1), .ev 2, .ret] := by
  intro h
  cases h with
  | cons _ h =>
    cases h with
    | cons _ h => cases h
    | diverge _ _ hne => exact hne rfl

def leakAfterCall : Sem natIface unitIface Nat where
  St := Nat × Bool
  init _ s := s.2 = false
  step _ _ _ := False
  ret _ s es o := s.2 = true ∧ es = [s.1] ∧ o = .ok ()
  abort _ _ _ := False
  call s es q s' := s.2 = false ∧ es = [] ∧ q = 7 ∧ s' = s
  afterCall _ s _ s' := s' = (s.1, true)

theorem leakAfterCall_run (n : Nat) :
    leakAfterCall.Run (n, false) [.call 7, .answer 7 (.ok 1), .ev n, .ret] :=
  .resume (S := leakAfterCall) (s := (n, false)) (sc := (n, false)) (s' := (n, true)) (es := [])
    (q := 7) (r := .ok 1) (.ofTerm (.call ⟨rfl, rfl, rfl, rfl⟩)) rfl
    (.ends (S := leakAfterCall) (es := [n]) (k := .ret () (.ok ()))
      (.ofTerm (.ret ⟨rfl, rfl, rfl⟩)))

theorem leak_after_call_rejected :
    ¬ NonInterferent leakAfterCall (fun _ => ()) (some : Nat → Option Nat) := by
  intro h
  have hc := h.runs () () ((1 : Nat), false) ((2 : Nat), false) _ _ rfl rfl rfl
    (leakAfterCall_run 1) (leakAfterCall_run 2)
  have h1 : ∀ n : Nat, leakView (E := natIface) (some : Nat → Option Nat)
      [.call 7, .answer 7 (.ok 1), .ev n, .ret] = [.call 7, .answer 7 (.ok 1), .ev n, .ret] :=
    fun _ => rfl
  rw [h1, h1] at hc
  exact same_answer_not_excused hc

def askSecret : Sem natIface unitIface Nat where
  St := Nat × Bool
  init _ s := s.2 = false
  step _ _ _ := False
  ret _ s es o := s.2 = true ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call s es q s' := s.2 = false ∧ es = [] ∧ q = s.1 ∧ s' = s
  afterCall _ s _ s' := s' = (s.1, true)

theorem secret_query_rejected :
    ¬ NonInterferent askSecret (fun _ => ()) (some : Nat → Option Nat) := by
  intro h
  have hk := (h.ends (q1 := ()) (q2 := ()) (s1 := ((1 : Nat), false)) (s2 := ((2 : Nat), false))
    (es1 := []) (es2 := []) (k1 := .call 1) (k2 := .call 2) rfl rfl rfl
    (.ofTerm (.call (S := askSecret) ⟨rfl, rfl, rfl, rfl⟩))
    (.ofTerm (.call (S := askSecret) ⟨rfl, rfl, rfl, rfl⟩))).2
  cases hk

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

def hookedT : Sem natIface unitIface Obs where
  St := Option Nat
  init _ s := s = none
  step _ _ _ := False
  ret _ s es o := (∃ n, s = some n) ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call s es q s' := s = none ∧ es = [.e0] ∧ q = 7 ∧ s' = none
  afterCall _ _ r s' := s' = some (match r with | .ok n => n | _ => 0)

theorem hookedT_total : hookedT.Total where
  init_total _ _ := ⟨none, rfl⟩
  progress s _ := by
    cases s with
    | none => exact .inr ⟨[.e0], .call 7, none, .call ⟨rfl, rfl, rfl, rfl⟩⟩
    | some n => exact .inr ⟨[], .ret () (.ok ()), some n, .ret ⟨⟨n, rfl⟩, rfl, rfl⟩⟩
  receptive _ _ _ _ _ _ r := ⟨_, rfl⟩

theorem succOracle_total : succOracle.Total := fun q => ⟨.ok (q + 1), rfl⟩

theorem hookedT_closed_refines :
    Refines (hookedT.withOracle succOracle) (hookedT.withOracle succOracle) :=
  (Refines.refl hookedT_total).withOracle succOracle succOracle_total

theorem hookedT_closed_total : (hookedT.withOracle succOracle).Total :=
  hookedT_closed_refines.total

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

section CrashErasureAndPoolTests

def walEraseImpl : Sem Iface.empty unitIface Obs where
  St := Nat × Nat
  init _ s := s = (0, 0)
  step s es s' :=
    (s.2 = 0 ∧ es = [] ∧ s' = (s.1, 1)) ∨
    (es = [.e0] ∧ s' = (s.1 + s.2, 0))
  ret _ s es o := s.2 = 0 ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def walEraseSpec : Sem Iface.empty unitIface Obs where
  St := Nat
  init _ s := s = 0
  step s es s' := es = [.e0] ∧ (s' = s ∨ s' = s + 1)
  ret _ _ es o := es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def walEraseCrash : CrashModel walEraseImpl.St Obs :=
  .atomic Nat (fun s d => d = s.1) (fun d es s => es = [] ∧ s = (d, 0))

theorem walEraseImpl_reach {s : walEraseImpl.St} (h : walEraseImpl.Reach s) :
    s.2 = 0 ∨ s.2 = 1 := by
  induction h with
  | init _ hi =>
    subst hi
    exact .inl rfl
  | step _ hs _ =>
    rcases hs with ⟨_, _, hs'⟩ | ⟨_, hs'⟩
    · subst hs'
      exact .inr rfl
    · subst hs'
      exact .inl rfl
  | afterCall _ hc _ _ => exact hc.elim

theorem walEraseImpl_total : walEraseImpl.Total where
  init_total _ _ := ⟨(0, 0), rfl⟩
  progress s _ :=
    .inl ⟨[.e0], (s.1 + s.2, 0), .inr ⟨rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem walEraseImpl_withCrash_total : (walEraseImpl.withCrash walEraseCrash).Total :=
  Sem.withCrash_total_reach
    (fun _ _ => ⟨(0, 0), rfl⟩)
    (fun s _ => .inl ⟨[.e0], (s.1 + s.2, 0), .inr ⟨rfl, rfl⟩⟩)
    (fun _ _ q => q.elim)
    (fun d _ => ⟨d, rfl⟩)
    (fun r _ => .inr ⟨[], (r, 0), rfl, rfl⟩)

def walEraseSim : SimUp walEraseImpl walEraseSpec where
  Idx := Nat
  ord := fun a b => a < b
  wf := natLtWf
  R idx s1 s2 := idx = (if s1.2 = 0 then 1 else 0) ∧ s2 = s1.1 ∧ (s1.2 = 0 ∨ s1.2 = 1)
  Rc q _ _ := q.elim
  init_sim _ s1 hi := by
    subst hi
    exact ⟨(1 : Nat), (0 : Nat), rfl, rfl, rfl, .inl rfl⟩
  step_sim idx s1 es s1' s2 hR hs := by
    obtain ⟨hidx, hs2, hbuf⟩ := hR
    subst hidx hs2
    rcases hs with ⟨h0, he, hs'⟩ | ⟨he, hs'⟩
    · subst he hs'
      rw [h0]
      exact .inr ⟨rfl, (0 : Nat), Nat.lt_succ_self 0, rfl, rfl, .inr rfl⟩
    · subst he hs'
      rcases hbuf with h0 | h1
      · rw [h0]
        exact .inl ⟨(1 : Nat), s1.1 + 0, .single (S := walEraseSpec) ⟨rfl, .inl rfl⟩,
          rfl, rfl, .inl rfl⟩
      · rw [h1]
        exact .inl ⟨(1 : Nat), s1.1 + 1, .single (S := walEraseSpec) ⟨rfl, .inr rfl⟩,
          rfl, rfl, .inl rfl⟩
  ends_sim _ s1 es k s1' s2 hR ht := by
    cases ht with
    | ret hret =>
      obtain ⟨_, he, ho⟩ := hret
      subst he ho
      exact ⟨s2, .ofTerm (.ret (S := walEraseSpec) ⟨rfl, rfl⟩), fun q => q.elim⟩
    | abort hab => exact hab.elim
    | call hc => exact hc.elim
  after_call_sim q := q.elim

def walEraseLaws : CrashEraseLaws walEraseSim walEraseCrash :=
  .atomic (fun d s2 => s2 = d)
    (fun _ s1 s2 d1 hR _ hc => by
      obtain ⟨_, hs2, _⟩ := hR
      subst hs2 hc
      exact ⟨s1.1, Sem.Steps.refl (S := walEraseSpec) s1.1, rfl⟩)
    (fun d1 s2 es s1 hD hr => by
      obtain ⟨he, hs1⟩ := hr
      subst hD he hs1
      exact ⟨(1 : Nat), s2, Sem.Steps.refl (S := walEraseSpec) s2, rfl, rfl, .inl rfl⟩)

theorem walErase_crash_safety :
    ∀ q o, (walEraseImpl.withCrash walEraseCrash).Traces q o → walEraseSpec.Traces q o :=
  CrashEraseSafety walEraseLaws

theorem walErase_crashing_run_in_spec :
    walEraseSpec.Traces () [.ev .e0, .ret] := by
  have hrun : (walEraseImpl.withCrash walEraseCrash).Run (.up (0, 0)) [.ev .e0, .ret] :=
    .ends (S := walEraseImpl.withCrash walEraseCrash) (s' := .up (0, 0)) (es := [Obs.e0])
      (k := .ret () (.ok ()))
      (.intro (S := walEraseImpl.withCrash walEraseCrash) (sm := .up (0, 0))
        (es0 := [.e0]) (es1 := [])
        (.cons (S := walEraseImpl.withCrash walEraseCrash) (s2 := .up (0, 1))
          (es1 := []) (es2 := [.e0])
          (Crash.Step.run (S := walEraseImpl) (C := walEraseCrash) (.inl ⟨rfl, rfl, rfl⟩))
          (.cons (S := walEraseImpl.withCrash walEraseCrash) (s2 := .down (0 : Nat))
            (es1 := []) (es2 := [.e0])
            (Crash.Step.crash (S := walEraseImpl) (C := walEraseCrash)
              (.inl ⟨[.e0], (1, 0), .inr ⟨rfl, rfl⟩⟩) rfl)
            (.cons (S := walEraseImpl.withCrash walEraseCrash) (s2 := .recovering (0 : Nat))
              (es1 := []) (es2 := [.e0])
              (Crash.Step.recoverStart (S := walEraseImpl) (C := walEraseCrash) rfl)
              (.cons (S := walEraseImpl.withCrash walEraseCrash) (s2 := .up (0, 0))
                (es1 := []) (es2 := [.e0])
                (Crash.Step.recoverDone (S := walEraseImpl) (C := walEraseCrash) ⟨rfl, rfl⟩)
                (.cons (S := walEraseImpl.withCrash walEraseCrash) (s2 := .up (0, 0))
                  (es1 := [.e0]) (es2 := [])
                  (Crash.Step.run (S := walEraseImpl) (C := walEraseCrash) (.inr ⟨rfl, rfl⟩))
                  (.refl _) rfl) rfl) rfl) rfl) rfl)
        (.ret (Crash.Ret.mk (S := walEraseImpl) (C := walEraseCrash) ⟨rfl, rfl, rfl⟩)) rfl)
  exact Sem.withCrash_traces_subset walEraseLaws ⟨(0, 0), rfl, rfl⟩ hrun

def walFairEraseLaws : FairCrashEraseLaws walEraseSim walEraseCrash :=
  .atomic (fun d s2 => s2 = d)
    (fun _ s1 s2 d1 hR _ hc => by
      obtain ⟨_, hs2, _⟩ := hR
      subst hs2 hc
      exact ⟨s1.1, Sem.Steps.refl (S := walEraseSpec) s1.1, rfl⟩)
    (fun d1 s2 es s1 hD hr => by
      obtain ⟨he, hs1⟩ := hr
      subst hD he hs1
      exact ⟨(1 : Nat), s2, Sem.Steps.refl (S := walEraseSpec) s2, rfl, rfl, .inl rfl⟩)

theorem walErase_fair_refines :
    Refines (walEraseImpl.withFairCrash walEraseCrash) walEraseSpec :=
  Refines.withFairCrash walEraseImpl_withCrash_total (fun _ h => h) walEraseSim walFairEraseLaws

theorem walErase_fair_fuel_refresh_trace :
    (walEraseImpl.withFairCrash walEraseCrash).Steps (.up (0, 0), 1) [.e0] (.down (0 : Nat), 1) :=
  .cons (S := walEraseImpl.withFairCrash walEraseCrash) (s2 := (.down (0 : Nat), 0))
    (es1 := []) (es2 := [.e0])
    (FairCrash.Step.crash (S := walEraseImpl) (C := walEraseCrash)
      (.inl ⟨[.e0], (0, 0), .inr ⟨rfl, rfl⟩⟩) rfl)
    (.cons (S := walEraseImpl.withFairCrash walEraseCrash) (s2 := (.recovering (0 : Nat), 0))
      (es1 := []) (es2 := [.e0])
      (FairCrash.Step.recoverStart (S := walEraseImpl) (C := walEraseCrash) rfl)
      (.cons (S := walEraseImpl.withFairCrash walEraseCrash) (s2 := (.up (0, 0), 0))
        (es1 := []) (es2 := [.e0])
        (FairCrash.Step.recoverDoneSilent (S := walEraseImpl) (C := walEraseCrash) ⟨rfl, rfl⟩)
        (.cons (S := walEraseImpl.withFairCrash walEraseCrash) (s2 := (.up (0, 0), 2))
          (es1 := [.e0]) (es2 := [])
          (FairCrash.Step.runObs (S := walEraseImpl) (C := walEraseCrash) (f' := 2)
            (.inr ⟨rfl, rfl⟩))
          (.cons (S := walEraseImpl.withFairCrash walEraseCrash) (s2 := (.down (0 : Nat), 1))
            (es1 := []) (es2 := [])
            (FairCrash.Step.crash (S := walEraseImpl) (C := walEraseCrash)
              (.inl ⟨[.e0], (0, 0), .inr ⟨rfl, rfl⟩⟩) rfl)
            (.refl _) rfl) rfl) rfl) rfl) rfl

theorem walErase_silent_no_crash {s : walEraseImpl.St} {st' : (walEraseImpl.withFairCrash walEraseCrash).St}
    (hs : (walEraseImpl.withFairCrash walEraseCrash).Steps (.up s, 0) [] st')
    {d : Nat} (hc : (walEraseImpl.withFairCrash walEraseCrash).step st' [] (.down d, 0)) :
    st'.2 = 0 → False := by
  intro _
  have hle : st'.2 ≤ 0 := FairCrash.steps_silent_fuel_le hs rfl
  cases hc with
  | crash _ _ => exact Nat.not_lt_zero _ hle
  | recoverCrash _ _ => exact Nat.not_lt_zero _ hle

/-- info: 'KayoPrelude.Tests.M1Tests.walErase_crash_safety' does not depend on any axioms -/
#guard_msgs in
#print axioms walErase_crash_safety

/-- info: 'KayoPrelude.Tests.M1Tests.walErase_crashing_run_in_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms walErase_crashing_run_in_spec

/-- info: 'KayoPrelude.Tests.M1Tests.walErase_fair_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms walErase_fair_refines

/-- info: 'KayoPrelude.Tests.M1Tests.walErase_fair_fuel_refresh_trace' does not depend on any axioms -/
#guard_msgs in
#print axioms walErase_fair_fuel_refresh_trace

/-- info: 'KayoPrelude.Tests.M1Tests.walErase_silent_no_crash' does not depend on any axioms -/
#guard_msgs in
#print axioms walErase_silent_no_crash

def openWorker : Sem natIface unitIface Obs where
  St := Option (Out Nat)
  init _ s := s = none
  step _ _ _ := False
  ret _ s es o := (∃ r, s = some r) ∧ es = [.e0] ∧ o = .ok ()
  abort _ _ _ := False
  call s es q s' := s = none ∧ es = [] ∧ q = 7 ∧ s' = none
  afterCall _ _ r s' := s' = some r

def openCommittedModel : OpenCrashModel (E := natIface) openWorker.St Obs where
  Disk := Option (Out Nat)
  Rec := Option (Out Nat)
  crash s d := d = s
  recoverStart d r := r = d
  recoverStep _ _ _ := False
  recoverCrash r d := d = r
  recoverDone r es s := es = [] ∧ s = r
  crashAfterCommit q _ r d := q = 7 ∧ d = some r
  crashBeforeCommit _ _ _ _ := False

def openCommittedLaws : OpenCrashCommittedLaws (SimUp.refl openWorker) openCommittedModel where
  D d s2 := s2 = d
  Rr r s2 := s2 = r
  crash_commit_vis _ s1 s2 d1 hR _ hc := by
    subst hR hc
    exact ⟨_, Sem.Steps.refl (S := openWorker) _, rfl⟩
  recover_start d1 s2 r1 hD hs := by
    subst hD hs
    exact ⟨_, Sem.Steps.refl (S := openWorker) _, rfl⟩
  recover_step _ _ _ _ _ hs := hs.elim
  recover_crash_idem r1 s2 d1 hRr _ hc := by
    subst hRr hc
    exact ⟨_, Sem.Steps.refl (S := openWorker) _, rfl⟩
  recover_done r1 s2 es s1 hRr hd := by
    obtain ⟨he, hs1⟩ := hd
    subst hRr he hs1
    exact ⟨(), _, Sem.Steps.refl (S := openWorker) _, rfl⟩
  crash_after_commit q sc1 sc2 r d1 hRc hc := by
    obtain ⟨hq, hd⟩ := hc
    subst hRc hq hd
    exact ⟨some r, rfl, rfl⟩
  no_uncommitted_crash _ _ _ _ _ _ hc := hc.elim

theorem openCommitted_safety :
    ∀ q o, (openWorker.withOpenCrash openCommittedModel).Traces q o → openWorker.Traces q o :=
  OpenCrashCommittedSafety openCommittedLaws

theorem openCommitted_crash_replay_run :
    (openWorker.withOpenCrash openCommittedModel).Traces ()
      [.call 7, .answer 7 (.ok 42), .ev .e0, .ret] :=
  ⟨.up none, ⟨none, rfl, rfl⟩,
    .resume (S := openWorker.withOpenCrash openCommittedModel)
      (s := .up none) (sc := .pending 7 none) (s' := .down (some (.ok 42)))
      (es := []) (q := 7) (r := .ok 42)
      (.ofTerm (.call (OpenCrash.Call.mk ⟨rfl, rfl, rfl, rfl⟩)))
      (OpenCrash.AfterCall.crashCommitted ⟨rfl, rfl⟩)
      (.ends (S := openWorker.withOpenCrash openCommittedModel)
        (s' := .up (some (.ok 42))) (es := [Obs.e0]) (k := .ret () (.ok ()))
        (.intro (S := openWorker.withOpenCrash openCommittedModel)
          (sm := .up (some (.ok 42))) (es0 := []) (es1 := [.e0])
          (.cons (S := openWorker.withOpenCrash openCommittedModel)
            (s2 := .recovering (some (.ok 42))) (es1 := []) (es2 := [])
            (OpenCrash.Step.recoverStart rfl)
            (.cons (S := openWorker.withOpenCrash openCommittedModel)
              (s2 := .up (some (.ok 42))) (es1 := []) (es2 := [])
              (OpenCrash.Step.recoverDone ⟨rfl, rfl⟩)
              (.refl _) rfl) rfl)
          (.ret (OpenCrash.Ret.mk ⟨⟨.ok 42, rfl⟩, rfl, rfl⟩)) rfl))⟩

theorem openCommitted_replay_in_spec :
    openWorker.Traces () [.call 7, .answer 7 (.ok 42), .ev .e0, .ret] :=
  openCommitted_safety () _ openCommitted_crash_replay_run

def openIdemModel : OpenCrashModel (E := natIface) openWorker.St Obs where
  Disk := Option (Out Nat)
  Rec := Option (Out Nat)
  crash s d := d = s
  recoverStart d r := r = d
  recoverStep _ _ _ := False
  recoverCrash r d := d = r
  recoverDone r es s := es = [] ∧ s = r
  crashAfterCommit q _ r d := q = 7 ∧ d = some r
  crashBeforeCommit q sc _ d := q = 7 ∧ sc = none ∧ d = none

def openIdemLaws : OpenCrashIdemLaws (SimUp.refl openWorker) openIdemModel where
  IsIdem q := q = 7
  D d s2 := s2 = d
  Rr r s2 := s2 = r
  crash_commit_vis _ s1 s2 d1 hR _ hc := by
    subst hR hc
    exact ⟨_, Sem.Steps.refl (S := openWorker) _, rfl⟩
  recover_start d1 s2 r1 hD hs := by
    subst hD hs
    exact ⟨_, Sem.Steps.refl (S := openWorker) _, rfl⟩
  recover_step _ _ _ _ _ hs := hs.elim
  recover_crash_idem r1 s2 d1 hRr _ hc := by
    subst hRr hc
    exact ⟨_, Sem.Steps.refl (S := openWorker) _, rfl⟩
  recover_done r1 s2 es s1 hRr hd := by
    obtain ⟨he, hs1⟩ := hd
    subst hRr he hs1
    exact ⟨(), _, Sem.Steps.refl (S := openWorker) _, rfl⟩
  crash_after_commit q sc1 sc2 r d1 hRc hc := by
    obtain ⟨hq, hd⟩ := hc
    subst hRc hq hd
    exact ⟨some r, rfl, rfl⟩
  DPending q d sc2 := q = 7 ∧ d = none ∧ sc2 = none
  RrPending q r sc2 := q = 7 ∧ r = none ∧ sc2 = none
  UpPending q s1 sc2 := q = 7 ∧ s1 = none ∧ sc2 = none
  crash_before_commit q sc1 sc2 r d1 hRc hc := by
    obtain ⟨hq, hsc, hd⟩ := hc
    subst hRc hq hsc hd
    exact ⟨rfl, ⟨some r, rfl⟩, rfl, rfl, rfl⟩
  pending_recover_start q d1 r1 sc2 hP hs := by
    obtain ⟨hq, hd, hsc⟩ := hP
    subst hs
    exact ⟨hq, hd, hsc⟩
  pending_recover_step _ _ _ _ _ _ hs := hs.elim
  pending_recover_crash q r1 d1 sc2 hP _ hc := by
    obtain ⟨hq, hr, hsc⟩ := hP
    subst hc
    exact ⟨hq, hr, hsc⟩
  pending_recover_done q r1 es s1 sc2 hP hd := by
    obtain ⟨hq, hr, hsc⟩ := hP
    obtain ⟨he, hs⟩ := hd
    subst he hs
    exact ⟨rfl, hq, hr, hsc⟩
  pending_up_step _ _ _ _ _ _ hs := hs.elim
  pending_up_crash q s1 d1 sc2 hP _ hc := by
    obtain ⟨hq, hs, hsc⟩ := hP
    subst hc
    exact ⟨hq, hs, hsc⟩
  pending_up_no_ret q s1 qf es o sc2 hP hret := by
    obtain ⟨_, hs, _⟩ := hP
    obtain ⟨⟨_, hs'⟩, _, _⟩ := hret
    rw [hs] at hs'
    cases hs'
  pending_up_no_abort _ _ _ _ _ _ hab := hab.elim
  pending_up_call q s1 es q' sc1' sc2 hP hcall := by
    obtain ⟨hq, _, hsc⟩ := hP
    obtain ⟨_, he, hq', hsc'⟩ := hcall
    subst hq hsc he hq' hsc'
    exact ⟨rfl, rfl, rfl⟩

theorem openIdem_safety :
    ∀ q o1, (openWorker.withOpenCrash openIdemModel).Traces q o1 →
      ∃ o2, openWorker.Traces q o2 ∧ IdempotentObsEquiv (fun (q : natIface.Q) => q = 7) o1 o2 :=
  OpenCrashIdempotentSafety openIdemLaws

theorem openIdem_reissue_run :
    (openWorker.withOpenCrash openIdemModel).Traces ()
      [.call 7, .answer 7 (.ok 1), .call 7, .answer 7 (.ok 8), .ev .e0, .ret] :=
  ⟨.up none, ⟨none, rfl, rfl⟩,
    .resume (S := openWorker.withOpenCrash openIdemModel)
      (s := .up none) (sc := .pending 7 none) (s' := .down none)
      (es := []) (q := 7) (r := .ok 1)
      (.ofTerm (.call (OpenCrash.Call.mk ⟨rfl, rfl, rfl, rfl⟩)))
      (OpenCrash.AfterCall.crashUncommitted ⟨rfl, rfl, rfl⟩)
      (.resume (S := openWorker.withOpenCrash openIdemModel)
        (s := .down none) (sc := .pending 7 none) (s' := .up (some (.ok 8)))
        (es := []) (q := 7) (r := .ok 8)
        (.intro (S := openWorker.withOpenCrash openIdemModel)
          (sm := .up none) (es0 := []) (es1 := [])
          (.cons (S := openWorker.withOpenCrash openIdemModel)
            (s2 := .recovering none) (es1 := []) (es2 := [])
            (OpenCrash.Step.recoverStart rfl)
            (.cons (S := openWorker.withOpenCrash openIdemModel)
              (s2 := .up none) (es1 := []) (es2 := [])
              (OpenCrash.Step.recoverDone ⟨rfl, rfl⟩)
              (.refl _) rfl) rfl)
          (.call (OpenCrash.Call.mk ⟨rfl, rfl, rfl, rfl⟩)) rfl)
        (OpenCrash.AfterCall.normal rfl)
        (.ends (S := openWorker.withOpenCrash openIdemModel)
          (s' := .up (some (.ok 8))) (es := [Obs.e0]) (k := .ret () (.ok ()))
          (.ofTerm (.ret (OpenCrash.Ret.mk ⟨⟨.ok 8, rfl⟩, rfl, rfl⟩)))))⟩

def isNine : Nat → Bool
  | .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) => true
  | _ => false

def countCall9 : List (RunObs natIface Obs) → Nat
  | [] => 0
  | x :: rest =>
    match x with
    | .ev _ => countCall9 rest
    | .ret => countCall9 rest
    | .abort => countCall9 rest
    | .call q => match isNine q with | true => countCall9 rest + 1 | false => countCall9 rest
    | .answer _ _ => countCall9 rest

theorem idem_preserves_call9 {o1 o2 : List (RunObs natIface Obs)}
    (h : IdempotentObsEquiv (fun (q : natIface.Q) => q = 7) o1 o2) :
    countCall9 o1 = countCall9 o2 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    cases x with
    | ev _ => exact ih
    | ret => exact ih
    | abort => exact ih
    | call q =>
      change (match isNine q with | true => countCall9 _ + 1 | false => countCall9 _) =
        (match isNine q with | true => countCall9 _ + 1 | false => countCall9 _)
      cases isNine q with
      | false => exact ih
      | true => exact congrArg (· + 1) ih
    | answer _ _ => exact ih
  | @retry q _ _ _ hIdem _ ih =>
    subst hIdem
    exact ih

def natIsTwo : Nat → Prop
  | .succ (.succ .zero) => True
  | _ => False

theorem nonIdem_duplicate_rejected :
    ¬ IdempotentObsEquiv (E := natIface) (Ev := Obs) (fun q => q = 7)
        [.call 9, .answer 9 (.ok 1), .call 9, .answer 9 (.ok 1)]
        [.call 9, .answer 9 (.ok 1)] := fun h =>
  Eq.mp (congrArg natIsTwo (idem_preserves_call9 h)) True.intro

/-- info: 'KayoPrelude.Tests.M1Tests.openCommitted_safety' does not depend on any axioms -/
#guard_msgs in
#print axioms openCommitted_safety

/-- info: 'KayoPrelude.Tests.M1Tests.openCommitted_replay_in_spec' does not depend on any axioms -/
#guard_msgs in
#print axioms openCommitted_replay_in_spec

/-- info: 'KayoPrelude.Tests.M1Tests.openIdem_safety' does not depend on any axioms -/
#guard_msgs in
#print axioms openIdem_safety

/-- info: 'KayoPrelude.Tests.M1Tests.openIdem_reissue_run' does not depend on any axioms -/
#guard_msgs in
#print axioms openIdem_reissue_run

/-- info: 'KayoPrelude.Tests.M1Tests.nonIdem_duplicate_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms nonIdem_duplicate_rejected

def jobImpl : Sem Iface.empty unitIface Obs where
  St := Bool × Bool
  init _ s := s = (false, false)
  step s es s' :=
    (s = (false, false) ∧ es = [] ∧ s' = (false, true)) ∨
    (s.1 = false ∧ es = [.e0] ∧ s' = (true, false))
  ret _ s es o := s.1 = true ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def jobSpec : Sem Iface.empty unitIface Obs where
  St := Bool
  init _ s := s = false
  step s es s' := s = false ∧ es = [.e0] ∧ s' = true
  ret _ s es o := s = true ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def jobCrashImpl : CrashModel jobImpl.St Obs :=
  .atomic Bool (fun s d => d = s.1) (fun d es s => es = [] ∧ s = (d, false))

def jobCrashSpec : CrashModel jobSpec.St Obs :=
  .atomic Bool (fun s d => d = s) (fun d es s => es = [] ∧ s = d)

theorem jobImpl_enabled (s : jobImpl.St) : jobImpl.Enabled s := by
  cases s with
  | mk b1 b2 =>
    cases b1 with
    | false => exact .inl ⟨[.e0], (true, false), .inr ⟨rfl, rfl, rfl⟩⟩
    | true => exact .inr ⟨[], .ret () (.ok ()), (true, b2), .ret ⟨rfl, rfl, rfl⟩⟩

theorem jobSpec_enabled (s : jobSpec.St) : jobSpec.Enabled s := by
  cases s with
  | false => exact .inl ⟨[.e0], true, rfl, rfl, rfl⟩
  | true => exact .inr ⟨[], .ret () (.ok ()), true, .ret ⟨rfl, rfl, rfl⟩⟩

theorem jobImpl_total : jobImpl.Total where
  init_total _ _ := ⟨(false, false), rfl⟩
  progress s _ := jobImpl_enabled s
  receptive _ _ q := q.elim

theorem jobImpl_withCrash_total : (jobImpl.withCrash jobCrashImpl).Total :=
  Sem.withCrash_total_reach
    (fun _ _ => ⟨(false, false), rfl⟩)
    (fun s _ => jobImpl_enabled s)
    (fun _ _ q => q.elim)
    (fun d _ => ⟨d, rfl⟩)
    (fun r _ => .inr ⟨[], (r, false), rfl, rfl⟩)

def jobSim : SimUp jobImpl jobSpec where
  Idx := Nat
  ord := fun a b => a < b
  wf := natLtWf
  R idx s1 s2 := idx = (if s1.2 then 0 else 1) ∧ s2 = s1.1
  Rc q _ _ := q.elim
  init_sim _ s1 hi := by
    subst hi
    exact ⟨1, false, rfl, rfl, rfl⟩
  step_sim idx s1 es s1' s2 hR hs := by
    obtain ⟨hidx, hs2⟩ := hR
    subst hidx hs2
    rcases hs with ⟨hs1, he, hs'⟩ | ⟨hf, he, hs'⟩
    · subst hs1 he hs'
      exact .inr ⟨rfl, 0, Nat.lt_succ_self 0, rfl, rfl⟩
    · subst he hs'
      rw [hf]
      exact .inl ⟨1, true, .single (S := jobSpec) ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  ends_sim _ s1 es k s1' s2 hR ht := by
    obtain ⟨_, hs2⟩ := hR
    subst hs2
    cases ht with
    | ret hret =>
      obtain ⟨ht1, he, ho⟩ := hret
      subst he ho
      exact ⟨s1.1, .ofTerm (.ret (S := jobSpec) ⟨ht1, rfl, rfl⟩), fun q => q.elim⟩
    | abort hab => exact hab.elim
    | call hc => exact hc.elim
  after_call_sim q := q.elim

def jobCrashSim : CrashSim jobSim jobCrashImpl jobCrashSpec :=
  .atomic (fun d1 d2 => d2 = d1)
    (fun _ s1 s2 d1 hR _ hc => by
      obtain ⟨_, hs2⟩ := hR
      subst hs2 hc
      exact ⟨s1.1, jobSpec_enabled s1.1, rfl, rfl⟩)
    (fun d1 d2 es s1 hD hr => by
      obtain ⟨he, hs1⟩ := hr
      subst hD he hs1
      exact ⟨(1 : Nat), d2, ⟨rfl, rfl⟩, rfl, rfl⟩)

theorem pool_member_refines : Refines (PoolSem Nat jobImpl) (PoolSem Nat jobSpec) :=
  Refines.pool Nat ⟨jobImpl_total, fun _ h => h, ⟨jobSim⟩⟩
    (fun _ _ _ es o _ hret => ⟨es, o, hret⟩)

theorem pool_crash_refines :
    Refines (PoolCrashSem Nat jobImpl jobCrashImpl) (PoolCrashSem Nat jobSpec jobCrashSpec) :=
  Refines.poolCrash Nat jobImpl_withCrash_total (fun _ h => h) jobSim jobCrashSim
    (fun _ _ _ es o _ hret => ⟨es, o, hret⟩)

theorem pool_crash_prune_refines :
    Refines (PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
      (PoolCrashSem Nat jobImpl jobCrashImpl) :=
  Refines.poolCrash_prune Nat jobImpl jobCrashImpl jobImpl_withCrash_total
    (fun _ _ _ es o _ hret => ⟨es, o, hret⟩)

theorem pool_crash_pruned_refines :
    Refines (PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
      (PoolCrashSem Nat jobSpec jobCrashSpec) :=
  Refines.poolCrash_pruned Nat jobImpl_withCrash_total (fun _ h => h) jobSim jobCrashSim
    (fun _ _ _ es o _ hret => ⟨es, o, hret⟩)

theorem pool_crash_prune_traces :
    ∀ q o, (PoolCrashSem.withPruning Nat jobImpl jobCrashImpl).Traces q o →
      (PoolCrashSem Nat jobImpl jobCrashImpl).Traces q o :=
  PoolCrashSem.prune_traces_subset Nat jobImpl jobCrashImpl

theorem pool_pruned_host_crash_trace :
    (PoolCrashSem Nat jobImpl jobCrashImpl).Traces [(1, ()), (2, ())]
      [.ev (1, .e0), .ev (2, .e0), .ret] := by
  have hrun : (PoolCrashSem.withPruning Nat jobImpl jobCrashImpl).Run
      [⟨1, (), .active (.up (false, false))⟩, ⟨2, (), .active (.up (false, false))⟩]
      [.ev (1, .e0), .ev (2, .e0), .ret] :=
    .ends (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
      (s' := []) (es := [(1, .e0), (2, .e0)]) (k := .ret [(1, ()), (2, ())] (.ok ()))
      (.intro (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
        (sm := []) (es0 := [(1, .e0), (2, .e0)]) (es1 := [])
        (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
          (s2 := [⟨1, (), .active (.up (true, false))⟩, ⟨2, (), .active (.up (false, false))⟩])
          (es1 := [(1, .e0)]) (es2 := [(2, .e0)])
          (PoolCrash.PruneStep.base (.member (.headStep (es := [Obs.e0])
            (Crash.Step.run (S := jobImpl) (C := jobCrashImpl) (.inr ⟨rfl, rfl, rfl⟩)))))
          (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
            (s2 := [⟨1, (), .done⟩, ⟨2, (), .active (.up (false, false))⟩])
            (es1 := []) (es2 := [(2, .e0)])
            (PoolCrash.PruneStep.base (.member (.headRet (es := [])
              (Crash.Ret.mk (S := jobImpl) (C := jobCrashImpl) (o := .ok ()) ⟨rfl, rfl, rfl⟩))))
            (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
              (s2 := [⟨2, (), .active (.up (false, false))⟩])
              (es1 := []) (es2 := [(2, .e0)])
              (PoolCrash.PruneStep.prune (PoolCrash.Prune.head (F := unitIface) 1 () _))
              (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
                (s2 := [⟨2, (), .active (.down false)⟩])
                (es1 := []) (es2 := [(2, .e0)])
                (PoolCrash.PruneStep.base (.crashAll (.up (jobImpl_enabled _) rfl .nil)))
                (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
                  (s2 := [⟨2, (), .active (.recovering false)⟩])
                  (es1 := []) (es2 := [(2, .e0)])
                  (PoolCrash.PruneStep.base (.member (.headStep (es := [])
                    (Crash.Step.recoverStart (S := jobImpl) (C := jobCrashImpl) rfl))))
                  (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
                    (s2 := [⟨2, (), .active (.up (false, false))⟩])
                    (es1 := []) (es2 := [(2, .e0)])
                    (PoolCrash.PruneStep.base (.member (.headStep (es := [])
                      (Crash.Step.recoverDone (S := jobImpl) (C := jobCrashImpl) ⟨rfl, rfl⟩))))
                    (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
                      (s2 := [⟨2, (), .active (.up (true, false))⟩])
                      (es1 := [(2, .e0)]) (es2 := [])
                      (PoolCrash.PruneStep.base (.member (.headStep (es := [Obs.e0])
                        (Crash.Step.run (S := jobImpl) (C := jobCrashImpl) (.inr ⟨rfl, rfl, rfl⟩)))))
                      (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
                        (s2 := [⟨2, (), .done⟩])
                        (es1 := []) (es2 := [])
                        (PoolCrash.PruneStep.base (.member (.headRet (es := [])
                          (Crash.Ret.mk (S := jobImpl) (C := jobCrashImpl) (o := .ok ()) ⟨rfl, rfl, rfl⟩))))
                        (.cons (S := PoolCrashSem.withPruning Nat jobImpl jobCrashImpl)
                          (s2 := [])
                          (es1 := []) (es2 := [])
                          (PoolCrash.PruneStep.prune (PoolCrash.Prune.head (F := unitIface) 2 () []))
                          (.refl _) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)
        (.ret (Pool.Ret.mk Pool.AllDone.nil)) rfl)
  exact pool_crash_prune_traces _ _
    ⟨_, .cons ⟨(false, false), rfl, rfl⟩ (.cons ⟨(false, false), rfl, rfl⟩ .nil), hrun⟩

/-- info: 'KayoPrelude.Tests.M1Tests.pool_member_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms pool_member_refines

/-- info: 'KayoPrelude.Tests.M1Tests.pool_crash_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms pool_crash_refines

/-- info: 'KayoPrelude.Tests.M1Tests.pool_crash_prune_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms pool_crash_prune_refines

/-- info: 'KayoPrelude.Tests.M1Tests.pool_crash_pruned_refines' does not depend on any axioms -/
#guard_msgs in
#print axioms pool_crash_pruned_refines

/-- info: 'KayoPrelude.Tests.M1Tests.pool_crash_prune_traces' does not depend on any axioms -/
#guard_msgs in
#print axioms pool_crash_prune_traces

/-- info: 'KayoPrelude.Tests.M1Tests.pool_pruned_host_crash_trace' does not depend on any axioms -/
#guard_msgs in
#print axioms pool_pruned_host_crash_trace

/-- info: 'KayoPrelude.Tests.M1Tests.idem_preserves_call9' does not depend on any axioms -/
#guard_msgs in
#print axioms idem_preserves_call9

/-- info: 'KayoPrelude.SimUp.hideCrashEv' does not depend on any axioms -/
#guard_msgs in
#print axioms SimUp.hideCrashEv

/-- info: 'KayoPrelude.Refines.hideCrashEv' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.hideCrashEv

/-- info: 'KayoPrelude.SimUp.transLex' does not depend on any axioms -/
#guard_msgs in
#print axioms SimUp.transLex

/-- info: 'KayoPrelude.Refines.transLex' does not depend on any axioms -/
#guard_msgs in
#print axioms Refines.transLex

end CrashErasureAndPoolTests

end KayoPrelude.Tests.M1Tests
