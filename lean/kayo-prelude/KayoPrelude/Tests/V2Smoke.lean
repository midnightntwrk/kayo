module

public import KayoPrelude.V2
meta import KayoPrelude.KayoLRAT

@[expose] public section
namespace KayoPrelude.Tests.V2Smoke

open KayoPrelude

inductive Obs where
  | e0
  | e1
  deriving DecidableEq, Repr

def unitIface : Iface := ⟨Unit, fun _ => Unit⟩

abbrev Machine := Sem Iface.empty unitIface Obs

inductive BSt where
  | b0
  | b1
  deriving DecidableEq, Repr

def batched : Machine where
  St := BSt
  init _ s := s = .b0
  step s es s' := s = .b0 ∧ es = [.e0] ∧ s' = .b1
  ret _ _ _ _ := False
  abort s es c := s = .b1 ∧ es = [.e1] ∧ c = 7
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

inductive PSt where
  | p0
  | p1
  | p2
  | p3
  deriving DecidableEq, Repr

def small : Machine where
  St := PSt
  init _ s := s = .p0
  step s es s' :=
    (s = .p0 ∧ es = [.e0] ∧ s' = .p1) ∨
    (s = .p1 ∧ es = [] ∧ s' = .p2) ∨
    (s = .p2 ∧ es = [.e1] ∧ s' = .p3)
  ret _ _ _ _ := False
  abort s es c := s = .p3 ∧ es = [] ∧ c = 7
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

inductive ASt where
  | a0
  | a1
  | a2
  deriving DecidableEq, Repr

def abstract : Machine where
  St := ASt
  init _ s := s = .a0
  step s es s' :=
    (s = .a0 ∧ es = [.e0] ∧ s' = .a1) ∨
    (s = .a1 ∧ es = [.e1] ∧ s' = .a2)
  ret _ _ _ _ := False
  abort s es c := s = .a2 ∧ es = [] ∧ c = 7
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def batchedSmall : SimUp batched small :=
  SimUp.ofClosed (R := fun b p => (b = .b0 ∧ p = .p0) ∨ (b = .b1 ∧ p = .p1))
    (init_sim := fun _ _ h => ⟨.p0, rfl, .inl ⟨h, rfl⟩⟩)
    (step_sim := by
      intro s1 es s1' s2 hR hs
      obtain ⟨h1, h2, h3⟩ := hs
      subst h1 h2 h3
      rcases hR with ⟨_, h⟩ | ⟨h, _⟩
      · subst h
        exact ⟨.p1, .single (S := small) (.inl ⟨rfl, rfl, rfl⟩), .inr ⟨rfl, rfl⟩⟩
      · cases h)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      cases ht with
      | ret h => exact h.elim
      | call h => exact h.elim
      | abort h =>
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        rcases hR with ⟨h, _⟩ | ⟨_, h⟩
        · cases h
        · subst h
          refine ⟨.p3, ?_⟩
          refine .intro (S := small) (sm := .p3) (es0 := [.e1]) (es1 := []) ?_
            (.abort ⟨rfl, rfl, rfl⟩) rfl
          exact .cons (S := small) (s2 := .p2) (es1 := []) (es2 := [.e1])
            (.inr (.inl ⟨rfl, rfl, rfl⟩))
            (.single (S := small) (.inr (.inr ⟨rfl, rfl, rfl⟩))) rfl)

def smallAbstract : SimUp small abstract where
  Idx := Nat
  ord := fun a b => a < b
  wf := Nat.lt_wfRel.wf
  R i p a :=
    (p = .p0 ∧ a = .a0) ∨ (p = .p1 ∧ a = .a1 ∧ i = 1) ∨
    (p = .p2 ∧ a = .a1 ∧ i = 0) ∨ (p = .p3 ∧ a = .a2)
  Rc q _ _ := q.elim
  init_sim _ s1 h := ⟨0, .a0, rfl, .inl ⟨h, rfl⟩⟩
  step_sim i s1 es s1' s2 hR hs := by
    rcases hs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> subst h1 h2 h3
    · rcases hR with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · subst h
        exact .inl ⟨1, .a1, .single (S := abstract) (.inl ⟨rfl, rfl, rfl⟩),
          .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
      all_goals cases h
    · rcases hR with ⟨h, _⟩ | ⟨_, h, hi⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · cases h
      · subst h hi
        exact .inr ⟨rfl, 0, Nat.zero_lt_one, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
      all_goals cases h
    · rcases hR with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩
      · cases h
      · cases h
      · subst h
        exact .inl ⟨0, .a2, .single (S := abstract) (.inr ⟨rfl, rfl, rfl⟩),
          .inr (.inr (.inr ⟨rfl, rfl⟩))⟩
      · cases h
  ends_sim i s1 es k s1' s2 hR ht := by
    cases ht with
    | ret h => exact h.elim
    | call h => exact h.elim
    | abort h =>
      obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      rcases hR with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · cases h
      · cases h
      · subst h
        exact ⟨.a2, .ofTerm (.abort (S := abstract) ⟨rfl, rfl, rfl⟩), fun _ hk => by cases hk⟩
  after_call_sim q := q.elim

def batchedAbstract : SimUp batched abstract := batchedSmall.trans smallAbstract

theorem batched_total : batched.Total where
  init_total _ _ := ⟨.b0, rfl⟩
  progress s _ := by
    cases s with
    | b0 => exact .inl ⟨[.e0], .b1, rfl, rfl, rfl⟩
    | b1 => exact .inr ⟨[.e1], .abort 7, .b1, .abort ⟨rfl, rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem small_total : small.Total where
  init_total _ _ := ⟨.p0, rfl⟩
  progress s _ := by
    cases s with
    | p0 => exact .inl ⟨[.e0], .p1, .inl ⟨rfl, rfl, rfl⟩⟩
    | p1 => exact .inl ⟨[], .p2, .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
    | p2 => exact .inl ⟨[.e1], .p3, .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
    | p3 => exact .inr ⟨[], .abort 7, .p3, .abort ⟨rfl, rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem batched_refines_small : Refines batched small := ⟨batched_total, fun _ h => h, ⟨batchedSmall⟩⟩

theorem small_refines_abstract : Refines small abstract := ⟨small_total, fun _ h => h, ⟨smallAbstract⟩⟩

theorem batched_refines_abstract : Refines batched abstract :=
  batched_refines_small.trans small_refines_abstract

theorem batched_refines_abstract_absorbUB (P : UInt16 → Prop) :
    Refines batched (abstract.absorbUB P) :=
  batched_refines_abstract.absorbUB P

theorem batched_trap_observed :
    ∃ s2 s2', abstract.init () s2 ∧ abstract.EndsWith s2 [.e0, .e1] (.abort 7) s2' :=
  batchedAbstract.behav (q := ()) (s1 := .b0) (s1' := .b1) rfl
    (.intro (S := batched) (sm := .b1) (es0 := [.e0]) (es1 := [.e1])
      (.single (S := batched) ⟨rfl, rfl, rfl⟩) (.abort ⟨rfl, rfl, rfl⟩) rfl)

def eventThenTrap : Machine where
  St := Unit
  init _ _ := True
  step _ _ _ := False
  ret _ _ _ _ := False
  abort _ es c := es = [.e1] ∧ c = 7
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def trapImmediately : Machine where
  St := Unit
  init _ _ := True
  step _ _ _ := False
  ret _ _ _ _ := False
  abort _ es c := es = [] ∧ c = 7
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

theorem eventThenTrap_total : eventThenTrap.Total where
  init_total _ _ := ⟨(), True.intro⟩
  progress _ _ := .inr ⟨[.e1], .abort 7, (), .abort ⟨rfl, rfl⟩⟩
  receptive _ _ q := q.elim

theorem event_before_abort_not_simulated : ¬ Nonempty (SimUp eventThenTrap trapImmediately) := by
  intro ⟨sim⟩
  obtain ⟨i, s2, _, hR⟩ := sim.init_sim () () True.intro
  obtain ⟨s2', hends, _⟩ :=
    sim.ends_sim i () [.e1] (.abort 7) () s2 hR (.abort (S := eventThenTrap) ⟨rfl, rfl⟩)
  cases hends with
  | intro hs ht he =>
    cases hs with
    | cons hstep _ _ => exact hstep
    | refl =>
      cases ht with
      | abort h =>
        obtain ⟨h1, _⟩ := h
        subst h1
        cases he

theorem event_before_abort_not_refined : ¬ Refines eventThenTrap trapImmediately :=
  fun h => event_before_abort_not_simulated h.sim

def ubSpec : Machine where
  St := Unit
  init _ _ := True
  step _ _ _ := False
  ret _ _ es o := es = [] ∧ o = .undef 3
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def wild : Machine where
  St := Bool
  init _ s := s = false
  step s es s' := s = false ∧ es = [.e0] ∧ s' = true
  ret _ s es o := s = true ∧ es = [] ∧ o = .ok ()
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def wildAbsorbed : SimUp wild (ubSpec.absorbUB (fun l => l = 3)) :=
  SimUp.ofClosed (R := fun w u => (w = false ∧ u = some ()) ∨ u = none)
    (init_sim := fun _ _ h => ⟨some (), ⟨(), True.intro, rfl⟩, .inl ⟨h, rfl⟩⟩)
    (step_sim := by
      intro s1 es s1' s2 hR hs
      obtain ⟨h1, h2, h3⟩ := hs
      subst h1 h2 h3
      rcases hR with ⟨_, h⟩ | h <;> subst h
      · refine ⟨none, ?_, .inr rfl⟩
        exact .cons (S := ubSpec.absorbUB (fun l => l = 3)) (s2 := none) (es1 := []) (es2 := [.e0])
          (show Sem.absorbStep (fun l => l = 3) ubSpec (some ()) [] none from
            ⟨(), 3, rfl, rfl, rfl⟩)
          (.single (S := ubSpec.absorbUB (fun l => l = 3)) (s1 := none) (s2 := none) True.intro) rfl
      · exact ⟨none,
          .single (S := ubSpec.absorbUB (fun l => l = 3)) (s1 := none) (s2 := none) True.intro,
          .inr rfl⟩)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      cases ht with
      | abort h => exact h.elim
      | call h => exact h.elim
      | ret h =>
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        rcases hR with ⟨h, _⟩ | h
        · cases h
        · subst h
          exact ⟨none,
            .ofTerm (.ret (S := ubSpec.absorbUB (fun l => l = 3)) (s := none) True.intro)⟩)

theorem wild_not_simulated_without_absorbUB : ¬ Nonempty (SimUp wild ubSpec) := by
  intro ⟨sim⟩
  obtain ⟨i, s2, _, hR⟩ := sim.init_sim () false rfl
  rcases sim.step_sim i false [.e0] true s2 hR ⟨rfl, rfl, rfl⟩ with ⟨_, _, hp, _⟩ | ⟨he, _⟩
  · cases hp with
    | single hs => exact hs
    | cons hs _ _ => exact hs
  · cases he

def wildAbsorbedWider : SimUp wild (ubSpec.absorbUB (fun l => l = 3 ∨ l = 4)) :=
  wildAbsorbed.trans (Sem.absorbUB_mono (fun _ h => .inl h) ubSpec)

example : (KayoM.get.bind fun n : Nat => KayoM.set (n + 1)) 4 = .ok ((), 5) := by decide +kernel

example :
    ((KayoM.undef 9 : KayoM Nat Unit).bind fun _ => (KayoM.fail 1 : KayoM Nat Unit)) 0 = .undef 9 := by
  decide +kernel

example : ((KayoM.guard false 2 : KayoM Nat Unit).bind fun _ => KayoM.stuck (α := Unit)) 0 = .fail 2 := by
  decide +kernel

example : (do let n ← KayoM.get; KayoM.set (n * 2); pure (n + 1) : KayoM Nat Nat) 21 = .ok (22, 42) := by
  decide +kernel

example : (Out.ok 1 : Out Nat).tag = 0 ∧ (Out.fail 1 : Out Nat).tag = 1 ∧
    (Out.stuck : Out Nat).tag = 2 ∧ (Out.undef 1 : Out Nat).tag = 3 := by
  decide +kernel

def cnf200 : KayoLRAT.Cnf := [
  [(1, true)], [(1, false), (2, true)], [(2, false), (3, true)], [(3, false), (4, true)],
  [(4, false), (5, true)], [(5, false), (6, true)], [(6, false), (7, true)],
  [(7, false), (8, true)], [(8, false), (9, true)], [(9, false), (10, true)],
  [(10, false), (11, true)], [(11, false), (12, true)], [(12, false), (13, true)],
  [(13, false), (14, true)], [(14, false), (15, true)], [(15, false), (16, true)],
  [(16, false), (17, true)], [(17, false), (18, true)], [(18, false), (19, true)],
  [(19, false), (20, true)], [(20, false), (21, true)], [(21, false), (22, true)],
  [(22, false), (23, true)], [(23, false), (24, true)], [(24, false), (25, true)],
  [(25, false), (26, true)], [(26, false), (27, true)], [(27, false), (28, true)],
  [(28, false), (29, true)], [(29, false), (30, true)], [(30, false), (31, true)],
  [(31, false), (32, true)], [(32, false), (33, true)], [(33, false), (34, true)],
  [(34, false), (35, true)], [(35, false), (36, true)], [(36, false), (37, true)],
  [(37, false), (38, true)], [(38, false), (39, true)], [(39, false), (40, true)],
  [(40, false), (41, true)], [(41, false), (42, true)], [(42, false), (43, true)],
  [(43, false), (44, true)], [(44, false), (45, true)], [(45, false), (46, true)],
  [(46, false), (47, true)], [(47, false), (48, true)], [(48, false), (49, true)],
  [(49, false), (50, true)], [(50, false), (51, true)], [(51, false), (52, true)],
  [(52, false), (53, true)], [(53, false), (54, true)], [(54, false), (55, true)],
  [(55, false), (56, true)], [(56, false), (57, true)], [(57, false), (58, true)],
  [(58, false), (59, true)], [(59, false), (60, true)], [(60, false), (61, true)],
  [(61, false), (62, true)], [(62, false), (63, true)], [(63, false), (64, true)],
  [(64, false), (65, true)], [(65, false), (66, true)], [(66, false), (67, true)],
  [(67, false), (68, true)], [(68, false), (69, true)], [(69, false), (70, true)],
  [(70, false), (71, true)], [(71, false), (72, true)], [(72, false), (73, true)],
  [(73, false), (74, true)], [(74, false), (75, true)], [(75, false), (76, true)],
  [(76, false), (77, true)], [(77, false), (78, true)], [(78, false), (79, true)],
  [(79, false), (80, true)], [(80, false), (81, true)], [(81, false), (82, true)],
  [(82, false), (83, true)], [(83, false), (84, true)], [(84, false), (85, true)],
  [(85, false), (86, true)], [(86, false), (87, true)], [(87, false), (88, true)],
  [(88, false), (89, true)], [(89, false), (90, true)], [(90, false), (91, true)],
  [(91, false), (92, true)], [(92, false), (93, true)], [(93, false), (94, true)],
  [(94, false), (95, true)], [(95, false), (96, true)], [(96, false), (97, true)],
  [(97, false), (98, true)], [(98, false), (99, true)], [(99, false), (100, true)], [(100, false)],
  [(1, true), (2, true), (2, false)], [(2, true), (3, true), (3, false)],
  [(3, true), (4, true), (4, false)], [(4, true), (5, true), (5, false)],
  [(5, true), (6, true), (6, false)], [(6, true), (7, true), (7, false)],
  [(7, true), (8, true), (8, false)], [(8, true), (9, true), (9, false)],
  [(9, true), (10, true), (10, false)], [(10, true), (11, true), (11, false)],
  [(11, true), (12, true), (12, false)], [(12, true), (13, true), (13, false)],
  [(13, true), (14, true), (14, false)], [(14, true), (15, true), (15, false)],
  [(15, true), (16, true), (16, false)], [(16, true), (17, true), (17, false)],
  [(17, true), (18, true), (18, false)], [(18, true), (19, true), (19, false)],
  [(19, true), (20, true), (20, false)], [(20, true), (21, true), (21, false)],
  [(21, true), (22, true), (22, false)], [(22, true), (23, true), (23, false)],
  [(23, true), (24, true), (24, false)], [(24, true), (25, true), (25, false)],
  [(25, true), (26, true), (26, false)], [(26, true), (27, true), (27, false)],
  [(27, true), (28, true), (28, false)], [(28, true), (29, true), (29, false)],
  [(29, true), (30, true), (30, false)], [(30, true), (31, true), (31, false)],
  [(31, true), (32, true), (32, false)], [(32, true), (33, true), (33, false)],
  [(33, true), (34, true), (34, false)], [(34, true), (35, true), (35, false)],
  [(35, true), (36, true), (36, false)], [(36, true), (37, true), (37, false)],
  [(37, true), (38, true), (38, false)], [(38, true), (39, true), (39, false)],
  [(39, true), (40, true), (40, false)], [(40, true), (41, true), (41, false)],
  [(41, true), (42, true), (42, false)], [(42, true), (43, true), (43, false)],
  [(43, true), (44, true), (44, false)], [(44, true), (45, true), (45, false)],
  [(45, true), (46, true), (46, false)], [(46, true), (47, true), (47, false)],
  [(47, true), (48, true), (48, false)], [(48, true), (49, true), (49, false)],
  [(49, true), (50, true), (50, false)], [(50, true), (51, true), (51, false)],
  [(51, true), (52, true), (52, false)], [(52, true), (53, true), (53, false)],
  [(53, true), (54, true), (54, false)], [(54, true), (55, true), (55, false)],
  [(55, true), (56, true), (56, false)], [(56, true), (57, true), (57, false)],
  [(57, true), (58, true), (58, false)], [(58, true), (59, true), (59, false)],
  [(59, true), (60, true), (60, false)], [(60, true), (61, true), (61, false)],
  [(61, true), (62, true), (62, false)], [(62, true), (63, true), (63, false)],
  [(63, true), (64, true), (64, false)], [(64, true), (65, true), (65, false)],
  [(65, true), (66, true), (66, false)], [(66, true), (67, true), (67, false)],
  [(67, true), (68, true), (68, false)], [(68, true), (69, true), (69, false)],
  [(69, true), (70, true), (70, false)], [(70, true), (71, true), (71, false)],
  [(71, true), (72, true), (72, false)], [(72, true), (73, true), (73, false)],
  [(73, true), (74, true), (74, false)], [(74, true), (75, true), (75, false)],
  [(75, true), (76, true), (76, false)], [(76, true), (77, true), (77, false)],
  [(77, true), (78, true), (78, false)], [(78, true), (79, true), (79, false)],
  [(79, true), (80, true), (80, false)], [(80, true), (81, true), (81, false)],
  [(81, true), (82, true), (82, false)], [(82, true), (83, true), (83, false)],
  [(83, true), (84, true), (84, false)], [(84, true), (85, true), (85, false)],
  [(85, true), (86, true), (86, false)], [(86, true), (87, true), (87, false)],
  [(87, true), (88, true), (88, false)], [(88, true), (89, true), (89, false)],
  [(89, true), (90, true), (90, false)], [(90, true), (91, true), (91, false)],
  [(91, true), (92, true), (92, false)], [(92, true), (93, true), (93, false)],
  [(93, true), (94, true), (94, false)], [(94, true), (95, true), (95, false)],
  [(95, true), (96, true), (96, false)], [(96, true), (97, true), (97, false)],
  [(97, true), (98, true), (98, false)], [(98, true), (99, true), (99, false)],
  [(99, true), (100, true), (100, false)]]

def proof200 : KayoLRAT.Proof := [
  ([(10, true)], [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]),
  ([(20, true)], [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 200]),
  ([(30, true)], [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 201]),
  ([(40, true)], [39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 202]),
  ([(50, true)], [49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 203]),
  ([(60, true)], [59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 204]),
  ([(70, true)], [69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 205]),
  ([(80, true)], [79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 206]),
  ([(90, true)], [89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 207]),
  ([], [208, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100])]

def badProof200 : KayoLRAT.Proof := [
  ([(10, true)], [9, 8, 7, 6, 5, 4, 3, 2, 1, 0]),
  ([(20, true)], [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 200]),
  ([(30, true)], [29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 201]),
  ([(40, true)], [38, 37, 36, 35, 34, 33, 32, 31, 30, 202]),
  ([(50, true)], [49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 203]),
  ([(60, true)], [59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 204]),
  ([(70, true)], [69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 205]),
  ([(80, true)], [79, 78, 77, 76, 75, 74, 73, 72, 71, 70, 206]),
  ([(90, true)], [89, 88, 87, 86, 85, 84, 83, 82, 81, 80, 207]),
  ([], [208, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100])]

theorem cnf200_length : cnf200.length = 200 := by decide +kernel

theorem cnf200_unsat : KayoLRAT.Unsat cnf200 :=
  KayoLRAT.sound (prf := proof200) (by decide +kernel)

theorem badProof200_rejected : KayoLRAT.checkProof cnf200 badProof200 = false := by decide +kernel

example :
    KayoLRAT.checkProof [[(0, true)], [(0, false)]] [([(0, true)], [0]), ([], [1, 2])] = true := by
  decide +kernel

example :
    KayoLRAT.checkProof [[(0, true)], [(0, false)]] [([(0, true)], [0]), ([], [1, 3])] = false := by
  decide +kernel

theorem satisfiable_rejected :
    KayoLRAT.checkProof [[(1, true)], [(1, true), (2, false)]] [([], [0, 1])] = false := by
  decide +kernel

def dupCnf : KayoLRAT.Cnf :=
  [[(1, true), (1, true)], [(1, false), (2, true)], [(1, false), (2, false)]]

theorem dup_literal_unit_propagates : KayoLRAT.checkProof dupCnf [([], [0, 1, 2])] = true := by
  decide +kernel

theorem dupCnf_unsat : KayoLRAT.Unsat dupCnf :=
  KayoLRAT.sound (prf := [([], [0, 1, 2])]) (by decide +kernel)

theorem dup_with_falsified_between :
    KayoLRAT.checkProof [[(1, true), (3, true), (1, true)], [(3, false)], [(1, false)]]
      [([], [1, 0, 2])] = true := by
  decide +kernel

theorem dup_does_not_mask_two_literals :
    KayoLRAT.checkProof [[(1, true), (2, true), (1, true)], [(1, false)]] [([], [0, 1])] = false := by
  decide +kernel

example : KayoLRAT.checkProof [[]] [] = false := by decide +kernel
example : KayoLRAT.checkProof [[]] [([], [])] = false := by decide +kernel
example : KayoLRAT.checkProof [[]] [([], [1, 0])] = false := by decide +kernel
example : KayoLRAT.checkProof [[]] [([], [0, 1])] = true := by decide +kernel
example : KayoLRAT.checkProof [[(0, true), (0, false)], []] [([], [0, 1])] = false := by
  decide +kernel

#guard KayoLRAT.checkProofFast cnf200 proof200
#guard !KayoLRAT.checkProofFast cnf200 badProof200
#guard KayoLRAT.checkProofFast dupCnf [([], [0, 1, 2])]
#guard KayoLRAT.checkProofFast [[(1, true), (3, true), (1, true)], [(3, false)], [(1, false)]]
  [([], [1, 0, 2])]
#guard !KayoLRAT.checkProofFast [[(1, true), (2, true), (1, true)], []] [([], [0, 1])]
#guard !KayoLRAT.checkProofFast [[(0, true), (0, false)], []] [([], [0, 1])]
#guard !KayoLRAT.checkProofFast [[(1, true)], [(1, true)]] [([], [0, 1])]
#guard !KayoLRAT.checkProofFast [[]] []
#guard !KayoLRAT.checkProofFast [[]] [([], [])]
#guard !KayoLRAT.checkProofFast [[]] [([], [2^100, 0])]
#guard KayoLRAT.checkProofFast [[]] [([], [0, 2^100])]
#guard KayoLRAT.checkProofFast [[(2^100, false)], [(2^100, true)]]
  [([(2^100, false), (2^100, false)], [0]), ([], [1, 2])]

#guard [128, 512, 1024, 4096].all fun n =>
  let ids := List.range n
  let db := ids.map (fun i => [(i, true)]) ++ [ids.map (fun i => (i, false))]
  KayoLRAT.checkProofFast db [([], List.range (n + 1))] &&
    !KayoLRAT.checkProofFast db [([], ids)]

end KayoPrelude.Tests.V2Smoke
