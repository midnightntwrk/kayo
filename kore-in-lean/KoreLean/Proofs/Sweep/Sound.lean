import KoreLean.Proofs.Sweep.Expand
import KoreLean.Proofs.WrittenEnumeration
import KoreLean.Proofs.Ground.Reach
import KoreLean.Proofs.Stationary

namespace KoreLean.Exec.Sweep

open Guards

variable {x : Request} {std : Standard} {host : Builtin.Host} {s : KSort}
  {w : Frame} {η : Valuation w.M} {rules : List Ranked} {f : Stepper}

/-- Ordinary sweeps give the exact one-step image. The two leaf checks
    give all reachable finals directly, independently of the ordering. -/
structure Laws (ctx : Context) (w : Frame) (s : KSort) (η : Valuation w.M) : Prop where
  pieces : Local ctx w s η
  normalize : Normalizes ctx w s η
  prune : Prunes ctx w s η
  trap : ∀ rules p, Schedule.Indexed w s rules → Checked w.sig [] s p →
    ctx.trapped s rules p = true → SoundRow w s η ⟨p, ⟨[], []⟩⟩
  common : ∀ rules p q, Schedule.Indexed w s rules → Checked w.sig [] s p →
    ctx.commonFinal s rules p = some q → SoundRow w s η ⟨p, ⟨[q], []⟩⟩
  peers : ∀ rules p, Schedule.Correct w s rules → Checked w.sig [] s p →
    ctx.peerCover rules p = true → SoundRow w s η ⟨p, ⟨[], (Context.peers rules p).map (·.row.rhs)⟩⟩
  splits : Splits ctx w s η

def ValidFor (std : Standard) (x : Request) (host : Builtin.Host) : Prop :=
  ∀ w : Frame, w.Realizes std x →
    ∀ s, x.signature.result? x.start = some s →
    ∀ η : Valuation w.M, η.Sorted w.sig KSort.var → Laws (Context.make x host) w s η

theorem scoped_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (out : x.signature.result? x.start = some s) (hη : η.Sorted w.sig KSort.var)
    (laws : Laws (Context.make x host) w s η)
    (scheduled : schedule x.signature s x.readings = .ok rules)
    {p : Pat} {e : Expansion} (ok : scopedStep (Context.make x host) s rules p = .ok e) :
    SoundRow w s η ⟨p,e⟩ := by
  obtain ⟨t, result, ty⟩ := valid.start_sort
  have eq := Option.some.inj (result.symm.trans out)
  subst t
  rw [← hw.2.1] at scheduled ty
  have plan := Schedule.correct hw.2.2.1 scheduled
  have enum : Enumeration (Context.make x host) w s η :=
    fun _ found => Context.enumerate_sound valid hw hη found
  unfold scopedStep at ok
  split at ok
  next scope =>
    have input : inScope x.signature s p = true := scope
    rw [← hw.2.1, inScope, Bool.and_eq_true, beq_iff_eq] at input
    have checked := Checked.of_patternOK input.1 input.2
    cases run : (Context.make x host).expandCovered s rules p with
    | error err => simp [run] at ok
    | ok raw =>
      simp only [run] at ok
      split at ok
      · cases ok
        unfold Context.expandCovered at run
        split at run
        next closed =>
          cases run
          exact laws.trap rules p (Schedule.indexed scheduled) checked (Bool.and_eq_true_iff.mp closed).2
        next =>
          split at run
          next comparable =>
            split at run
            next hit =>
              cases run
              exact laws.peers rules p (plan comparable) checked hit
            exact .inl (covered hw.2.2.2 hη ty laws.pieces laws.normalize laws.prune laws.splits enum
              (plan comparable) checked run)
          next =>
            split at run
            next q found =>
              cases run
              exact laws.common rules p q (Schedule.indexed scheduled) checked found
            · contradiction
      · contradiction
  · contradiction

theorem symbolic_sound (valid : P1.Answerable x) (laws : ValidFor std x host)
    (out : x.signature.result? x.start = some s) (ok : symbolic x host s = .ok f) :
    StepSound std x f := by
  unfold symbolic at ok
  split at ok
  · contradiction
  change (match schedule x.signature s x.readings with
    | .ok rows => Except.ok (scopedStep (Context.make x host) s rows)
    | .error err => .error err) = .ok f at ok
  cases scheduled : schedule x.signature s x.readings with
  | error err => rw [scheduled] at ok; contradiction
  | ok rows =>
    simp only [scheduled, Except.ok.injEq] at ok
    subst f
    intro w hw t result η hη a e ran
    have eq := Option.some.inj (result.symm.trans out)
    subst t
    exact scoped_sound valid hw out hη (laws w hw s out η hη) scheduled ran

/-- The actual dispatcher handles the empty, finite constructor and
    symbolic branches. Stationary and symbolic reduction use the same normalization laws. -/
theorem prepared (valid : P1.Answerable x) (laws : ValidFor std x host)
    (f : Stepper) (ok : prepare x host = .ok f) : StepSound std x f := by
  by_cases empty : x.signature.rules.isEmpty = true
  · simp only [prepare, empty, ite_true, Except.ok.injEq] at ok
    subst f
    exact stationary_sound valid (List.isEmpty_iff.mp empty)
      fun w hw s out η hη => (laws w hw s out η hη).normalize
  obtain ⟨s, out, _⟩ := valid.start_sort
  by_cases fast : Ground.supports x s = true
  · exact Ground.prepared_sound std host fast f ok
  · simp only [prepare, ite_eq_right empty, out, ite_eq_right fast] at ok
    exact symbolic_sound valid laws out ok

theorem finals {host : HostCompiler} (valid : P1.Answerable x) (laws : ValidFor std x (host x)) {fs : List Pat}
    (seen : Answers (evaluator host) x (.finals fs)) : Writable x fs ∧ P2 std x fs :=
  finals_sound (prepared valid laws) seen

end KoreLean.Exec.Sweep
