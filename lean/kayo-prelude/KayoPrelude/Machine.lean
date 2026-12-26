module

public import KayoPrelude.Effects
public import KayoPrelude.Collections

@[expose] public section
namespace KayoSpec

universe u v
variable {σ : Type u} {R : σ → σ → Prop} {a b c : σ} {I : σ → Prop}

inductive Star (R : σ → σ → Prop) : σ → σ → Prop where
  | refl {a : σ} : Star R a a
  | step {a b c : σ} : R a b → Star R b c → Star R a c

def Plus (R : σ → σ → Prop) (a b : σ) : Prop := ∃ c, R a c ∧ Star R c b

inductive StepsN (R : σ → σ → Prop) : Nat → σ → σ → Prop where
  | zero {a : σ} : StepsN R 0 a a
  | succ {n : Nat} {a b c : σ} : R a b → StepsN R n b c → StepsN R (n + 1) a c

def Terminal (R : σ → σ → Prop) (a : σ) : Prop := ∀ ⦃b⦄, ¬R a b

theorem Star.trans (ab : Star R a b) (bc : Star R b c) : Star R a c := by
  induction ab with
  | refl => exact bc
  | step h _ ih => exact .step h (ih bc)

theorem StepsN.star {n : Nat} (h : StepsN R n a b) : Star R a b := by
  induction h with
  | zero => exact .refl
  | succ h _ ih => exact .step h ih

theorem Star.exists_stepsN (h : Star R a b) : ∃ n, StepsN R n a b := by
  induction h with
  | refl => exact ⟨0, .zero⟩
  | step h _ ih =>
    obtain ⟨n, rest⟩ := ih
    exact ⟨n + 1, .succ h rest⟩

theorem Terminal.eq_of_star (ha : Terminal R a) (ab : Star R a b) : a = b := by
  cases ab with
  | refl => rfl
  | step h _ => exact False.elim (ha h)

def Preserved (R : σ → σ → Prop) (I : σ → Prop) : Prop :=
  ∀ ⦃a b⦄, R a b → I a → I b

theorem Star.preserved (ab : Star R a b) (inv : Preserved R I) (ha : I a) : I b := by
  induction ab with
  | refl => exact ha
  | step h _ ih => exact ih (inv h ha)

def Progress (R : σ → σ → Prop) (I Final : σ → Prop) : Prop :=
  ∀ ⦃a⦄, I a → Final a ∨ ∃ b, R a b

theorem Progress.final_of_terminal {Final : σ → Prop} (p : Progress R I Final)
    (inv : Preserved R I) (ha : I a) (ab : Star R a b) (hb : Terminal R b) : Final b := by
  rcases p (ab.preserved inv ha) with h | ⟨_, h⟩
  · exact h
  · exact False.elim (hb h)

def Deterministic (R : σ → σ → Prop) : Prop :=
  ∀ ⦃a b c⦄, R a b → R a c → b = c

def OverlapWitness (R : σ → σ → Prop) : Prop :=
  ∃ a b c, R a b ∧ R a c ∧ b ≠ c

def Commutes (R₁ R₂ : σ → σ → Prop) : Prop :=
  ∀ ⦃a b c⦄, R₁ a b → R₂ a c → ∃ d, (b = d ∨ R₂ b d) ∧ (c = d ∨ R₁ c d)

def Diamond (R : σ → σ → Prop) : Prop := Commutes R R

def Confluent (R : σ → σ → Prop) : Prop :=
  ∀ ⦃a b c⦄, Star R a b → Star R a c → ∃ d, Star R b d ∧ Star R c d

theorem Diamond.strip (dia : Diamond R) (ab : R a b) (ac : Star R a c) :
    ∃ d, Star R b d ∧ (c = d ∨ R c d) := by
  induction ac generalizing b with
  | refl => exact ⟨_, .refl, .inr ab⟩
  | step ax xc ih =>
    obtain ⟨d, bd, xd⟩ := dia ab ax
    have path : Star R b d := bd.elim (fun e => e ▸ .refl) (fun h => .step h .refl)
    rcases xd with rfl | h
    · exact ⟨_, path.trans xc, .inl rfl⟩
    · obtain ⟨_, de, ce⟩ := ih h
      exact ⟨_, path.trans de, ce⟩

theorem Diamond.confluent (dia : Diamond R) : Confluent R := by
  intro a b c ab ac
  induction ab generalizing c with
  | refl => exact ⟨_, ac, .refl⟩
  | step ax _ ih =>
    obtain ⟨_, xd, cd⟩ := dia.strip ax ac
    obtain ⟨e, be, de⟩ := ih xd
    rcases cd with rfl | h
    · exact ⟨e, be, de⟩
    · exact ⟨e, be, .step h de⟩

theorem Confluent.terminal_unique (conf : Confluent R) (ab : Star R a b) (ac : Star R a c)
    (hb : Terminal R b) (hc : Terminal R c) : b = c := by
  obtain ⟨_, bd, cd⟩ := conf ab ac
  exact (hb.eq_of_star bd).trans (hc.eq_of_star cd).symm

theorem Deterministic.terminal_unique (det : Deterministic R) (ab : Star R a b) (ac : Star R a c)
    (hb : Terminal R b) (hc : Terminal R c) : b = c := by
  have dia : Diamond R := fun _ _ _ h k => ⟨_, .inl (det h k), .inl rfl⟩
  exact dia.confluent.terminal_unique ab ac hb hc

def NonInterferent {ω : Type v} (R : σ → σ → Prop) (Obs : σ → ω) (EqPub : σ → σ → Prop) : Prop :=
  ∀ ⦃a b x y⦄, EqPub a b → Star R a x → Star R b y →
    Terminal R x → Terminal R y → Obs x = Obs y

structure StepNonInterferent {ω : Type v}
    (R : σ → σ → Prop) (Obs : σ → ω) (EqPub : σ → σ → Prop) : Prop where
  obs_eq : ∀ {a b}, EqPub a b → Obs a = Obs b
  forward : ∀ {a b a'}, EqPub a b → R a a' → ∃ b', R b b' ∧ EqPub a' b'
  backward : ∀ {a b b'}, EqPub a b → R b b' → ∃ a', R a a' ∧ EqPub a' b'

namespace StepNonInterferent
variable {ω : Type v} {Obs : σ → ω} {EqPub : σ → σ → Prop}

theorem of_forward
    (step : ∀ {a b x}, Obs a = Obs b → R a x → ∃ y, R b y ∧ Obs x = Obs y) :
    StepNonInterferent R Obs (fun a b => Obs a = Obs b) where
  obs_eq h := h
  forward := step
  backward h p := by
    obtain ⟨x, q, eq⟩ := step h.symm p
    exact ⟨x, q, eq.symm⟩

theorem terminal_iff (sim : StepNonInterferent R Obs EqPub) (ab : EqPub a b) :
    Terminal R a ↔ Terminal R b := by
  constructor
  · intro ha _ step
    obtain ⟨_, h, _⟩ := sim.backward ab step
    exact ha h
  · intro hb _ step
    obtain ⟨_, h, _⟩ := sim.forward ab step
    exact hb h

theorem stepsN (sim : StepNonInterferent R Obs EqPub) {n : Nat} {a' : σ}
    (ab : EqPub a b) (path : StepsN R n a a') : ∃ b', StepsN R n b b' ∧ EqPub a' b' := by
  induction path generalizing b with
  | zero => exact ⟨_, .zero, ab⟩
  | succ h _ ih =>
    obtain ⟨_, first, mid⟩ := sim.forward ab h
    obtain ⟨_, rest, last⟩ := ih mid
    exact ⟨_, .succ first rest, last⟩

theorem same_steps (sim : StepNonInterferent R Obs EqPub) (det : Deterministic R)
    {m n : Nat} {x y : σ} (ab : EqPub a b) (ax : StepsN R m a x) (tx : Terminal R x)
    (by' : StepsN R n b y) (ty : Terminal R y) : m = n ∧ EqPub x y ∧ Obs x = Obs y := by
  induction ax generalizing b n with
  | zero =>
    cases by' with
    | zero => exact ⟨rfl, ab, sim.obs_eq ab⟩
    | succ h _ => exact False.elim ((sim.terminal_iff ab).mp tx h)
  | succ h _ ih =>
    obtain ⟨_, first, mid⟩ := sim.forward ab h
    cases by' with
    | zero => exact False.elim (ty first)
    | succ k rest =>
      cases det first k
      obtain ⟨count, last⟩ := ih mid tx rest
      exact ⟨congrArg Nat.succ count, last⟩

theorem to_noninterferent (sim : StepNonInterferent R Obs EqPub) (det : Deterministic R) :
    NonInterferent R Obs EqPub := by
  intro a b x y ab ax by' tx ty
  obtain ⟨_, left⟩ := ax.exists_stepsN
  obtain ⟨_, right⟩ := by'.exists_stepsN
  exact (sim.same_steps det ab left tx right ty).2.2

end StepNonInterferent

section
variable {ev : Type v} {L : σ → ev → σ → Prop} {EqPub : σ → σ → Prop}

inductive EventSteps (L : σ → ev → σ → Prop) : σ → List ev → σ → Prop where
  | nil {a : σ} : EventSteps L a [] a
  | cons {a b c : σ} {e es} : L a e b → EventSteps L b es c → EventSteps L a (e :: es) c

structure StepEventNonInterferent (L : σ → ev → σ → Prop) (EqPub : σ → σ → Prop) : Prop where
  forward : ∀ {a b e a'}, EqPub a b → L a e a' → ∃ b', L b e b' ∧ EqPub a' b'
  backward : ∀ {a b e b'}, EqPub a b → L b e b' → ∃ a', L a e a' ∧ EqPub a' b'

theorem StepEventNonInterferent.same_trace (sim : StepEventNonInterferent L EqPub)
    (det : ∀ {s e t f u}, L s e t → L s f u → e = f ∧ t = u)
    {xs ys : List ev} {x y : σ} (ab : EqPub a b)
    (ax : EventSteps L a xs x) (tx : ∀ {e s}, ¬L x e s)
    (by' : EventSteps L b ys y) (ty : ∀ {e s}, ¬L y e s) : xs = ys ∧ EqPub x y := by
  induction ax generalizing b ys with
  | nil =>
    cases by' with
    | nil => exact ⟨rfl, ab⟩
    | cons k _ =>
      obtain ⟨_, h, _⟩ := sim.backward ab k
      exact False.elim (tx h)
  | cons h _ ih =>
    obtain ⟨_, first, mid⟩ := sim.forward ab h
    cases by' with
    | nil => exact False.elim (ty first)
    | cons k rest =>
      obtain ⟨rfl, rfl⟩ := det first k
      obtain ⟨rfl, last⟩ := ih mid tx rest
      exact ⟨rfl, last⟩

end

def TerminatesBy (R : σ → σ → Prop) (measure : σ → Nat) : Prop :=
  ∀ ⦃a b⦄, R a b → measure b < measure a

theorem TerminatesBy.wellFounded {m : σ → Nat} (h : TerminatesBy R m) :
    WellFounded (fun b a => R a b) :=
  Subrelation.wf (fun step => h step) (measure m).wf

/-- Outcome of a single labeled machine transition (success, refusal, or timeout). -/
inductive KayoStepOut (Cfg Ev : Type) where
  | ok (cfg : Cfg) (ev : Option Ev)
  | refused (code : String)
  | timeout
  deriving Repr, BEq

/-- A valid machine trace where every consecutive step is justified by a labeled `.ok` transition. -/
inductive KayoTrace {Rec Cfg Label Ev : Type}
    (toCfg : Rec → Cfg)
    (toEv : Rec → Option Ev)
    (step : Cfg → Label → KayoStepOut Cfg Ev → Prop) : List Rec → Prop where
  | single (r : Rec) : KayoTrace toCfg toEv step [r]
  | snoc {tr : List Rec} {prev next : Rec} {lbl : Label}
      (h_tr : KayoTrace toCfg toEv step tr)
      (h_last : kayoListLast tr = .ok prev)
      (h_step : step (toCfg prev) lbl (.ok (toCfg next) (toEv next))) :
      KayoTrace toCfg toEv step (tr ++ [next])

/-- A complete run starting from a valid initial record and following only valid labeled transitions. -/
def KayoRun {Rec Cfg Label Ev : Type}
    (isInit : Rec → Prop)
    (toCfg : Rec → Cfg)
    (toEv : Rec → Option Ev)
    (step : Cfg → Label → KayoStepOut Cfg Ev → Prop)
    (tr : List Rec) : Prop :=
  (∃ r0 rest, tr = r0 :: rest ∧ isInit r0) ∧ KayoTrace toCfg toEv step tr

theorem KayoRun.single {Rec Cfg Label Ev : Type}
    {isInit : Rec → Prop} {toCfg : Rec → Cfg} {toEv : Rec → Option Ev}
    {step : Cfg → Label → KayoStepOut Cfg Ev → Prop}
    {r0 : Rec} (h_init : isInit r0) :
    KayoRun isInit toCfg toEv step [r0] :=
  ⟨⟨r0, [], rfl, h_init⟩, .single r0⟩

theorem KayoRun.snoc {Rec Cfg Label Ev : Type}
    {isInit : Rec → Prop} {toCfg : Rec → Cfg} {toEv : Rec → Option Ev}
    {step : Cfg → Label → KayoStepOut Cfg Ev → Prop}
    {tr : List Rec} {prev next : Rec} {lbl : Label}
    (h_run : KayoRun isInit toCfg toEv step tr)
    (h_last : kayoListLast tr = .ok prev)
    (h_step : step (toCfg prev) lbl (.ok (toCfg next) (toEv next))) :
    KayoRun isInit toCfg toEv step (tr ++ [next]) := by
  rcases h_run with ⟨⟨r0, rest, rfl, h_init⟩, h_tr⟩
  exact ⟨⟨r0, rest ++ [next], rfl, h_init⟩, .snoc h_tr h_last h_step⟩

/-- Worker of `kayoRunLoop`: `last` is the current record and `acc` holds the earlier records,
newest first. The chronological trace is `acc.reverse ++ [last]`. -/
def kayoRunLoopFrom {Rec Cfg Ev : Type}
    (toCfg : Rec → Cfg)
    (mkRec : Cfg → Option Ev → Rec)
    (autoExec : Cfg → Outcome (Option (Cfg × Option Ev)))
    (handler : Cfg → Outcome (Option (Cfg × Option Ev)))
    : Nat → Rec → List Rec → Outcome (List Rec)
  | 0, _, _ => .timeout
  | n + 1, last, acc => do
    let cur := toCfg last
    match (← autoExec cur) with
    | Option.some (nxt, ev) =>
      kayoRunLoopFrom toCfg mkRec autoExec handler n (mkRec nxt ev) (last :: acc)
    | Option.none =>
      match (← handler cur) with
      | Option.some (nxt, ev) =>
        kayoRunLoopFrom toCfg mkRec autoExec handler n (mkRec nxt ev) (last :: acc)
      | Option.none => .ok (acc.reverse ++ [last])

def kayoRunLoopFromFast {Rec Cfg Ev : Type}
    (toCfg : Rec → Cfg)
    (mkRec : Cfg → Option Ev → Rec)
    (autoExec handler : Cfg → Outcome (Option (Cfg × Option Ev)))
    : Nat → Rec → List Rec → Outcome (List Rec)
  | 0, _, _ => .timeout
  | n + 1, last, acc =>
    let cur := toCfg last
    match autoExec cur with
    | .ok (some (nxt, ev)) =>
      kayoRunLoopFromFast toCfg mkRec autoExec handler n (mkRec nxt ev) (last :: acc)
    | .ok none =>
      match handler cur with
      | .ok (some (nxt, ev)) =>
        kayoRunLoopFromFast toCfg mkRec autoExec handler n (mkRec nxt ev) (last :: acc)
      | .ok none => .ok (acc.reverseAux [last])
      | .refused code => .refused code
      | .timeout => .timeout
    | .refused code => .refused code
    | .timeout => .timeout

@[csimp] theorem kayoRunLoopFrom_eq_fast : @kayoRunLoopFrom = @kayoRunLoopFromFast := by
  funext Rec Cfg Ev toCfg mkRec autoExec handler fuel last acc
  induction fuel generalizing last acc with
  | zero => rfl
  | succ n ih =>
    simp only [kayoRunLoopFrom, kayoRunLoopFromFast, Bind.bind]
    cases autoExec (toCfg last) with
    | refused code => rfl
    | timeout => rfl
    | ok next =>
      cases next with
      | some step => rcases step with ⟨cfg, ev⟩; exact ih _ _
      | none =>
        cases handler (toCfg last) with
        | refused code => rfl
        | timeout => rfl
        | ok next =>
          cases next with
          | some step => rcases step with ⟨cfg, ev⟩; exact ih _ _
          | none => simp [Outcome.bind, List.reverseAux_eq]

/-- Entry of `kayoRunLoopFrom` on a trace given newest first. An empty trace is refused. -/
def kayoRunLoopStart {Rec Cfg Ev : Type}
    (toCfg : Rec → Cfg)
    (mkRec : Cfg → Option Ev → Rec)
    (autoExec : Cfg → Outcome (Option (Cfg × Option Ev)))
    (handler : Cfg → Outcome (Option (Cfg × Option Ev)))
    (fuel : Nat) : List Rec → Outcome (List Rec)
  | [] => .refused "empty-trace"
  | last :: acc => kayoRunLoopFrom toCfg mkRec autoExec handler fuel last acc

/-- Fuel-bounded generic machine trace runner executing `autoExec` to quiescence and falling back to `handler`. -/
def kayoRunLoop {Rec Cfg Ev : Type}
    (toCfg : Rec → Cfg)
    (mkRec : Cfg → Option Ev → Rec)
    (autoExec : Cfg → Outcome (Option (Cfg × Option Ev)))
    (handler : Cfg → Outcome (Option (Cfg × Option Ev)))
    : Nat → List Rec → Outcome (List Rec)
  | 0, _ => .timeout
  | n + 1, tr => kayoRunLoopStart toCfg mkRec autoExec handler (n + 1) tr.reverse

theorem kayoRunLoop_zero {Rec Cfg Ev : Type}
    (toCfg : Rec → Cfg) (mkRec : Cfg → Option Ev → Rec)
    (autoExec handler : Cfg → Outcome (Option (Cfg × Option Ev))) (tr : List Rec) :
    kayoRunLoop toCfg mkRec autoExec handler 0 tr = .timeout := rfl

theorem kayoRunLoop_succ {Rec Cfg Ev : Type}
    (toCfg : Rec → Cfg) (mkRec : Cfg → Option Ev → Rec)
    (autoExec handler : Cfg → Outcome (Option (Cfg × Option Ev))) (n : Nat) (tr : List Rec) :
    kayoRunLoop toCfg mkRec autoExec handler (n + 1) tr =
      kayoRunLoopStart toCfg mkRec autoExec handler (n + 1) tr.reverse := rfl

theorem kayoRunLoopFrom_sound {Rec Cfg Label Ev : Type}
    {isInit : Rec → Prop} {toCfg : Rec → Cfg} {toEv : Rec → Option Ev}
    {mkRec : Cfg → Option Ev → Rec}
    (h_mkCfg : ∀ c ev, toCfg (mkRec c ev) = c)
    (h_mkEv : ∀ c ev, toEv (mkRec c ev) = ev)
    {step : Cfg → Label → KayoStepOut Cfg Ev → Prop}
    {autoExec : Cfg → Outcome (Option (Cfg × Option Ev))}
    (h_auto : ∀ c nxt ev, autoExec c = .ok (some (nxt, ev)) → ∃ lbl, step c lbl (.ok nxt ev))
    {handler : Cfg → Outcome (Option (Cfg × Option Ev))}
    (h_handler : ∀ c nxt ev, handler c = .ok (some (nxt, ev)) → ∃ lbl, step c lbl (.ok nxt ev))
    : ∀ n last acc out, KayoRun isInit toCfg toEv step (acc.reverse ++ [last]) →
      kayoRunLoopFrom toCfg mkRec autoExec handler n last acc = .ok out →
      KayoRun isInit toCfg toEv step out := by
  intro n
  induction n with
  | zero =>
    intro last acc out _ h
    simp [kayoRunLoopFrom] at h
  | succ n ih =>
    intro last acc out h_run h
    simp only [kayoRunLoopFrom] at h
    simp [Bind.bind, Outcome.bind] at h
    have h_last : kayoListLast (acc.reverse ++ [last]) = .ok last :=
      kayoListLast_append_singleton _ _
    cases h_a : autoExec (toCfg last) with
    | refused e => simp [h_a] at h
    | timeout => simp [h_a] at h
    | ok optA =>
      simp [h_a] at h
      cases optA with
      | some pair =>
        rcases pair with ⟨nxt, ev⟩
        obtain ⟨lbl, h_step⟩ := h_auto (toCfg last) nxt ev h_a
        have h_step' : step (toCfg last) lbl (.ok (toCfg (mkRec nxt ev)) (toEv (mkRec nxt ev))) := by
          rw [h_mkCfg, h_mkEv]
          exact h_step
        have h_next : KayoRun isInit toCfg toEv step ((last :: acc).reverse ++ [mkRec nxt ev]) := by
          rw [List.reverse_cons]
          exact h_run.snoc h_last h_step'
        exact ih _ _ _ h_next h
      | none =>
        cases h_h : handler (toCfg last) with
        | refused e => simp [h_h] at h
        | timeout => simp [h_h] at h
        | ok optH =>
          simp [h_h] at h
          cases optH with
          | some pair =>
            rcases pair with ⟨nxt, ev⟩
            obtain ⟨lbl, h_step⟩ := h_handler (toCfg last) nxt ev h_h
            have h_step' : step (toCfg last) lbl (.ok (toCfg (mkRec nxt ev)) (toEv (mkRec nxt ev))) := by
              rw [h_mkCfg, h_mkEv]
              exact h_step
            have h_next : KayoRun isInit toCfg toEv step ((last :: acc).reverse ++ [mkRec nxt ev]) := by
              rw [List.reverse_cons]
              exact h_run.snoc h_last h_step'
            exact ih _ _ _ h_next h
          | none =>
            cases h
            exact h_run

/-- Generic soundness theorem proving that `kayoRunLoop` extending a valid `KayoRun`
via `autoExec` or `handler` transitions only ever returns a valid `KayoRun`. -/
theorem kayoRunLoop_sound {Rec Cfg Label Ev : Type}
    {isInit : Rec → Prop} {toCfg : Rec → Cfg} {toEv : Rec → Option Ev}
    {mkRec : Cfg → Option Ev → Rec}
    (h_mkCfg : ∀ c ev, toCfg (mkRec c ev) = c)
    (h_mkEv : ∀ c ev, toEv (mkRec c ev) = ev)
    {step : Cfg → Label → KayoStepOut Cfg Ev → Prop}
    {autoExec : Cfg → Outcome (Option (Cfg × Option Ev))}
    (h_auto : ∀ c nxt ev, autoExec c = .ok (some (nxt, ev)) → ∃ lbl, step c lbl (.ok nxt ev))
    {handler : Cfg → Outcome (Option (Cfg × Option Ev))}
    (h_handler : ∀ c nxt ev, handler c = .ok (some (nxt, ev)) → ∃ lbl, step c lbl (.ok nxt ev))
    : ∀ n tr out, KayoRun isInit toCfg toEv step tr →
      kayoRunLoop toCfg mkRec autoExec handler n tr = .ok out →
      KayoRun isInit toCfg toEv step out := by
  intro n tr out h_run h
  cases n with
  | zero =>
    have h_timeout : Outcome.timeout = Outcome.ok out := h
    cases h_timeout
  | succ n =>
    have h_start : kayoRunLoopStart toCfg mkRec autoExec handler (n + 1) tr.reverse = .ok out := h
    cases h_rev : tr.reverse with
    | nil =>
      rw [h_rev] at h_start
      have h_refused : Outcome.refused "empty-trace" = Outcome.ok out := h_start
      cases h_refused
    | cons last acc =>
      rw [h_rev] at h_start
      have h_from : kayoRunLoopFrom toCfg mkRec autoExec handler (n + 1) last acc = .ok out :=
        h_start
      have h_tr : tr = acc.reverse ++ [last] := by
        rw [← List.reverse_reverse tr, h_rev, List.reverse_cons]
      rw [h_tr] at h_run
      exact kayoRunLoopFrom_sound h_mkCfg h_mkEv h_auto h_handler (n + 1) last acc out h_run h_from

end KayoSpec
