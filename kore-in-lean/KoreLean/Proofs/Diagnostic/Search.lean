import KoreLean.Proofs.Diagnostic.Tickets
import KoreLean.Proofs.Contribution.Trap
import KoreLean.Proofs.WrittenProfiles

namespace KoreLean.Exec.Diagnostic

/-- A consultation records the *test executed* at a live rule candidate.
    It does not require that the rule will have a semantic successor. -/
inductive Probe (ctx : Context) (src : Pat) (r : Schemas.Instance)
    (env : Bindings) (domain : Pat) : Point → Prop where
  | blocking :
      ctx.inhabited (ctx.applyBindings env r.blocker) ≠ true →
      Probe ctx src r env domain Point.blocking
  | cardinality (g : Pat) :
      ctx.blocker r.sort (ctx.applyBindings env r.blocker) = .ok g →
      isBot (ctx.both r.sort src (ctx.both r.sort domain g)) ≠ true →
      ctx.imageBound r.sort (ctx.applyBindings env r.rhs) ≠ true →
      ({ctx with readings := (Point.cardinality.key, "one-value") :: ctx.readings} : Context).atMostOne
        (ctx.applyBindings env r.rhs) = true →
      Probe ctx src r env domain Point.cardinality

def RuleQuery (ctx : Context) (src : Pat) (r : Schemas.Instance) (p : Point) : Prop :=
  (isBot src || ctx.apart (ctx.normalize r.lhs) (ctx.matchView (ctx.normalize r.lhs) src) ||
    ctx.apart (ctx.matchView (ctx.normalize r.lhs) src) (splitConditions (ctx.normalize r.lhs)).1 ||
    ctx.refutedGuard ctx.singleton (ctx.normalize r.lhs) ||
    ctx.excludesMeet r.sort (ctx.normalize r.lhs) (ctx.matchView (ctx.normalize r.lhs) src)) ≠ true ∧
    ∃ env domain, ctx.specialize r.sort (ctx.normalize r.lhs) (ctx.matchView (ctx.normalize r.lhs) src) = (env,domain) ∧
      isBot (ctx.both r.sort src (ctx.resolveGuard domain)) ≠ true ∧ Probe ctx src r env (ctx.resolveGuard domain) p

def GroundQuery (ctx : Context) (src : Pat) (r : Schemas.Instance) : Point → Prop :=
  let pair := ctx.comparisonView r.sort r.lhs src
  RuleQuery ctx pair.2 { r with lhs := pair.1 }

/-- The test was executed at this row, or at a row of its rule's family. -/
def FamilyQuery (ctx : Context) (src : Pat) (r : Schemas.Instance) (p : Point) : Prop :=
  GroundQuery ctx src (ctx.revise src r) p ∨
    ∃ rows, ctx.kin r = .ok rows ∧ ∃ m ∈ rows, GroundQuery ctx src (ctx.revise src m) p

variable {ctx : Context} {src g domain : Pat} {r : Schemas.Instance} {env : Bindings} {err : End}

theorem emit (gate : ctx.blocker r.sort (ctx.applyBindings env r.blocker) = .ok g)
    (stopped : ctx.emit r.sort src domain g (fun _ => ctx.applyBindings env r.rhs)
      (fun _ => r.rhs.subst KSort.var (fun x => env.lookup x)) = .error err) :
    Classified ctx.readings (Probe ctx src r env domain) err := by
  simp only [Context.emit] at stopped
  split at stopped
  · contradiction
  next live =>
    split at stopped
    · contradiction
    next many =>
      cases stopped
      simp only [Context.cardinalityGap]
      split
      next openTest =>
        have pair := Bool.and_eq_true_iff.mp openTest
        exact .query Point.cardinality cardinality_registered
          (.cardinality g gate live (fun yes => many (Bool.or_eq_true_iff.mpr (.inl yes))) pair.2)
          (Option.isNone_iff_eq_none.mp pair.1)
      · exact .ticket Registry.Issuable.unbuilt

theorem blocker
    (stopped : ctx.blocker r.sort (ctx.applyBindings env r.blocker) = .error err) :
    Classified ctx.readings (Probe ctx src r env domain) err := by
  unfold Context.blocker at stopped
  split at stopped
  · contradiction
  next consult =>
    cases pick : selected ctx.readings Point.blocking with
    | none =>
      simp only [pick, Except.error.injEq] at stopped
      subst err
      exact .query Point.blocking blocking_registered (.blocking consult) pick
    | some v =>
      simp only [pick] at stopped
      split at stopped
      · contradiction
      split at stopped
      · contradiction
      · cases stopped
        exact .ticket Registry.Issuable.reading

theorem attempt (stopped : ctx.attempt src r env domain = .error err) :
    Classified ctx.readings
      (fun p => isBot (ctx.both r.sort src domain) ≠ true ∧ Probe ctx src r env domain p) err := by
  simp only [Context.attempt] at stopped
  split at stopped
  · contradiction
  next live =>
    cases gate : ctx.blocker r.sort (ctx.applyBindings env r.blocker) with
    | error e =>
      simp only [gate, Except.error.injEq] at stopped
      subst err
      exact (blocker (src := src) (domain := domain) gate).map (fun _ event => ⟨live,event⟩)
    | ok g =>
      simp only [gate] at stopped
      exact (emit gate stopped).map (fun _ event => ⟨live,event⟩)

theorem contribution (stopped : ctx.contribution src r = .error err) :
    Classified ctx.readings (RuleQuery ctx src r) err := by
  simp only [Context.contribution] at stopped
  split at stopped
  · contradiction
  next live =>
    cases picked : ctx.specialize r.sort (ctx.normalize r.lhs) (ctx.matchView (ctx.normalize r.lhs) src) with
    | mk env domain =>
      rw [picked] at stopped
      have h : ctx.attempt src r env (ctx.resolveGuard domain) = .error err := stopped
      exact (attempt h).map (fun _ event => ⟨live,env,domain,picked,event⟩)

theorem contributeRow (stopped : ctx.contributeRow src r = .error err) :
    Classified ctx.readings (GroundQuery ctx src (ctx.revise src r)) err := by
  simp only [Context.contributeRow] at stopped
  split at stopped
  · unfold Context.groundRow at stopped
    unfold GroundQuery
    dsimp only at stopped
    split at stopped
    next eq => cases stopped; exact contribution eq
    · contradiction
  · split at stopped
    · contradiction
    · cases stopped
      exact .ticket Registry.Issuable.nonground

theorem contribute (stopped : ctx.contribute src r = .error err) :
    Classified ctx.readings (FamilyQuery ctx src r) err := by
  unfold Context.contribute at stopped
  split at stopped
  · exact (contributeRow stopped).map fun _ h => .inl h
  · cases family : ctx.kin r with
    | error e =>
      simp only [family, Except.error.injEq] at stopped
      subst err
      unfold Context.kin at family
      split at family
      · cases family
        exact .ticket Registry.Issuable.sortVar
      · dsimp only at family
        split at family
        · cases family
          exact .ticket Registry.Issuable.setVar
        · contradiction
    | ok rows =>
      simp only [family] at stopped
      cases run : rows.mapM (ctx.contributeRow src) with
      | ok parts => simp [run] at stopped
      | error e =>
        simp only [run, Except.error.injEq] at stopped
        subst err
        obtain ⟨m, hm, bad⟩ := mapM_error run
        exact (contributeRow bad).map fun _ h => .inr ⟨rows, family, m, hm, h⟩

end KoreLean.Exec.Diagnostic

namespace KoreLean.Exec.Diagnostic

/-- Every earlier consultation site in the schedule completed successfully.
    In particular a rule following a bottom source has no visit. -/
inductive Scan (ctx : Context) (s : KSort) : List Ranked → Sweep → Point → Prop where
  | here {i : Ranked} {q : Sweep} {rest p} :
      isBot q.source ≠ true → FamilyQuery ctx q.source i.row p → Scan ctx s (i :: rest) q p
  | later {i : Ranked} {q : Sweep} {rest p c} :
      isBot q.source ≠ true → ctx.contribute q.source i.row = .ok c →
      Scan ctx s rest ((q.add s c).advance s i.rank rest) p → Scan ctx s (i :: rest) q p

def Single (ctx : Context) (s : KSort) (rules : List Ranked) (a : Pat) (p : Point) : Prop :=
  rules.isEmpty ≠ true ∧ (!a.finalForm) ≠ true ∧
    ∃ q ∈ ctx.stateParts s (ctx.sourceForm a),
      Scan ctx s rules ⟨(splitConditions q).1, .bot s, []⟩ p

inductive Many (ctx : Context) (s : KSort) (rules : List Ranked) : List Pat → Point → Prop where
  | first {a xs p} : Single ctx s rules a p → Many ctx s rules (a :: xs) p
  | later {a xs p e} : ctx.expand s rules a = .ok e →
      Many ctx s rules xs p → Many ctx s rules (a :: xs) p

def RowQuery (ctx : Context) (s : KSort) (rules : List Ranked) (a : Pat) (p : Point) : Prop :=
  inScope ctx.sig s a = true ∧
    if isTop a && !rules.isEmpty then
      match ctx.enumerate? s with
      | none => Single ctx s rules a p
      | some ps => Many ctx s rules ps p
    else Single ctx s rules a p

variable {ctx : Context} {s : KSort} {rules : List Ranked} {q : Sweep}
  {a : Pat} {ps : List Pat} {err : End}

theorem sweep (stopped : ctx.sweep s rules q = .error err) :
    Classified ctx.readings (Scan ctx s rules q) err := by
  induction rules generalizing q with
  | nil => rw [Context.sweep] at stopped; contradiction
  | cons i rest ih =>
    rw [Context.sweep] at stopped
    split at stopped
    · contradiction
    next live =>
      cases tried : ctx.contribute q.source i.row with
      | error e =>
        simp only [tried, Except.error.injEq] at stopped
        subst err
        exact (contribute tried).map (fun _ h => .here live h)
      | ok c =>
        simp only [tried] at stopped
        exact (ih stopped).map (fun _ h => .later live tried h)

private theorem failing {α β ε : Type} {f : α → Except ε β} {xs : List α} {err : ε}
    (stopped : xs.mapM f = .error err) : ∃ x ∈ xs, f x = .error err := by
  induction xs with
  | nil => rw [List.mapM_nil] at stopped; contradiction
  | cons x xs ih =>
    rw [List.mapM_cons] at stopped
    cases first : f x with
    | error e =>
      rw [first] at stopped
      have eq : e = err := Except.error.inj stopped
      exact ⟨x, .head _, by rw [first, eq]⟩
    | ok out =>
      rw [first] at stopped
      cases tail : xs.mapM f with
      | ok more => rw [tail] at stopped; contradiction
      | error e =>
        rw [tail] at stopped
        have eq : e = err := Except.error.inj stopped
        obtain ⟨y, mem, failed⟩ := ih (tail.trans (congrArg Except.error eq))
        exact ⟨y, .tail _ mem, failed⟩

theorem single (stopped : ctx.expand s rules a = .error err) :
    Classified ctx.readings (Single ctx s rules a) err := by
  unfold Context.expand at stopped
  split at stopped
  · cases stopped
    exact .ticket Registry.Issuable.fixed
  next form =>
    split at stopped
    · unfold Context.rulelessFinals? at stopped
      split at stopped
      · cases stopped; exact .ticket Registry.Issuable.fixed
      · split at stopped
        · cases hnorm : ctx.normalizeChecked a with
          | none =>
            rw [hnorm] at stopped
            cases stopped
            exact .ticket Registry.Issuable.searchBound
          | some norm =>
            rw [hnorm] at stopped
            cases stopped
        · cases stopped
    next active =>
      have each : ∀ q ∈ ctx.stateParts s (ctx.sourceForm a),
          ctx.expandPart s rules q = .error err →
          Classified ctx.readings (Single ctx s rules a) err := by
        intro q mem failed
        unfold Context.expandPart at failed
        cases hit : ctx.expandBase s rules (splitConditions q).1 with
        | ok out => simp [hit] at failed
        | error e =>
          simp only [hit, Except.error.injEq] at failed
          subst err
          unfold Context.expandBase at hit
          exact (sweep hit).map fun _ h => ⟨active, form, q, mem, h⟩
      split at stopped
      next q one => exact each q (by rw [one]; exact .head _) stopped
      next =>
        cases ran : (ctx.stateParts s (ctx.sourceForm a)).mapM (ctx.expandPart s rules) with
        | ok results => simp [ran] at stopped
        | error e =>
          simp only [ran, Except.error.injEq] at stopped
          subst err
          obtain ⟨q, mem, failed⟩ := failing ran
          exact each q mem failed

theorem many (stopped : ps.mapM (ctx.expand s rules) = .error err) :
    Classified ctx.readings (Many ctx s rules ps) err := by
  induction ps with
  | nil => rw [List.mapM_nil] at stopped; contradiction
  | cons a rest ih =>
    rw [List.mapM_cons] at stopped
    cases firstRun : ctx.expand s rules a with
    | error e =>
      rw [firstRun] at stopped
      have eq : e = err := Except.error.inj stopped
      subst err
      exact (single firstRun).map (fun _ h => .first h)
    | ok out =>
      rw [firstRun] at stopped
      cases tail : rest.mapM (ctx.expand s rules) with
      | ok more => rw [tail] at stopped; contradiction
      | error e =>
        rw [tail] at stopped
        have eq : e = err := Except.error.inj stopped
        subst err
        exact (ih tail).map (fun _ h => .later firstRun h)

theorem covered (scope : inScope ctx.sig s a = true)
    (stopped : ctx.expandCovered s rules a = .error err) :
    Classified ctx.readings (RowQuery ctx s rules a) err := by
  unfold Context.expandCovered at stopped
  split at stopped
  · contradiction
  split at stopped
  case isFalse =>
    split at stopped
    · contradiction
    cases stopped
    exact .ticket Registry.Issuable.priority
  split at stopped
  · contradiction
  unfold Context.expandOrdinary at stopped
  split at stopped
  next top =>
    cases found : ctx.enumerate? s with
    | none =>
      simp only [found] at stopped
      apply (single stopped).map
      intro p h
      exact ⟨scope, by rw [ite_eq_left top, found]; exact h⟩
    | some ps =>
      simp only [found] at stopped
      cases runAll : ps.mapM (ctx.expand s rules) with
      | ok es => simp [runAll] at stopped
      | error e =>
        simp only [runAll, Except.error.injEq] at stopped
        subst err
        apply (many runAll).map
        intro p h
        exact ⟨scope, by rw [ite_eq_left top, found]; exact h⟩
  next other =>
    apply (single stopped).map
    intro p h
    exact ⟨scope, by rw [ite_eq_right other]; exact h⟩

theorem row (stopped : scopedStep ctx s rules a = .error err) :
    Classified ctx.readings (RowQuery ctx s rules a) err := by
  unfold scopedStep at stopped
  split at stopped
  next scope =>
    cases exp : ctx.expandCovered s rules a with
    | error e =>
      simp only [exp, Except.error.injEq] at stopped
      subst err
      exact covered scope exp
    | ok out =>
      simp only [exp] at stopped
      split at stopped
      · contradiction
      · cases stopped
        exact .ticket Registry.Issuable.scope
  · cases stopped
    exact .ticket Registry.Issuable.scope

end KoreLean.Exec.Diagnostic

namespace KoreLean.Exec.Diagnostic

/-- A prefix up to a worklist visit. The final row has not been evaluated.
    The witness includes absence from the visited bucket, so rediscovery
    cannot be used to justify an extra consultation. -/
inductive Visit (f : Stepper) : Work → Pat → Prop where
  | here {w : Work} {a ps} : w.todo = a :: ps →
      (w.seen.getD (fingerprint a) []).contains a ≠ true → Visit f w a
  | later {w w' a} : advance f w = .progress w' → Visit f w' a → Visit f w a

variable {f : Stepper} {w : Work} {err : End} {x : Request} {host : Builtin.Host}

theorem last {out : Except End Certificate} (path : Execution f w out)
    (eq : out = .error err) : ∃ a, Visit f w a ∧ f a = .error err := by
  induction path with
  | @halt w out halted =>
    rw [eq] at halted
    unfold advance at halted
    cases todo : w.todo with
    | nil => simp [todo] at halted
    | cons a ps =>
      simp only [todo] at halted
      split at halted
      · contradiction
      next fresh =>
        cases hit : f a with
        | ok e => simp [hit] at halted
        | error e =>
          simp only [hit, Tick.halt.injEq, Except.error.injEq] at halted
          subst e
          exact ⟨a, .here todo fresh, hit⟩
  | progress next _ ih =>
    obtain ⟨a, visit, stopped⟩ := ih eq
    exact ⟨a, .later next visit, stopped⟩

/-- No failure or returned answer appears in this relation. The evidence
    follows a worklist prefix, the actual expansion of a written cover
    and the priority sweep down to the point-specific test. -/
def Consulted (host : Builtin.Host) (x : Request) (p : Point) : Prop :=
  P1.Answerable x ∧ inconsistent? x.signature = none ∧
    ∃ s rules a, x.signature.result? x.start = some s ∧
      schedule x.signature s x.readings = .ok rules ∧
      prepare x host = .ok (scopedStep (Context.make x host) s rules) ∧
      Visit (scopedStep (Context.make x host) s rules) {todo := [x.start]} a ∧
      RowQuery (Context.make x host) s rules a p

theorem issue {rs : Readings} {rules : List Schemas.Instance} {P : Point → Prop}
    (h : Schedule.issue rs rules = some err) : Classified rs P err := by
  unfold Schedule.issue at h
  split at h
  · cases h
    exact .ticket Registry.Issuable.connective
  split at h
  · cases h
    exact .ticket Registry.Issuable.setVar
  contradiction

theorem schedule_error {rs : Readings} {sig : Signature} {s : KSort} {P : Point → Prop}
    (h : schedule sig s rs = .error err) : Classified rs P err := by
  unfold schedule at h
  cases built : Schemas.compile sig s with
  | none =>
    simp only [built, Except.error.injEq] at h
    subst err
    exact .ticket Registry.Issuable.sortVar
  | some rules =>
    cases e : Schedule.issue rs (rules.map (Schemas.settle rs)) with
    | none => simp [built, e] at h
    | some v =>
      simp only [built, e, Except.error.injEq] at h
      subst err
      exact issue e

/-- t307 bears on a request through the written rules alone. No
    step needs to consult the reading. -/
def Bearing (x : Request) (p : Point) : Prop :=
  p = Point.requires ∧ ∃ r ∈ x.signature.rules, x.signature.guard r.writtenLeft ≠ .absent

def Reached (host : Builtin.Host) (x : Request) (p : Point) : Prop :=
  Consulted host x p ∨ Bearing x p

theorem gate_error (h : gate x = some err) : Classified x.readings (Bearing x) err := by
  unfold gate at h
  dsimp only at h
  by_cases bears : (x.signature.predicateRequires.isNone &&
      (x.signature.rules.map fun r => x.signature.guard r.writtenLeft).any (· != .absent) &&
      !((selected x.readings Point.requires).isNone && inactiveGuards x)) = true
  · rw [ite_eq_left bears] at h
    have bears := (Bool.and_eq_true_iff.mp bears).1
    rw [Bool.and_eq_true, List.any_eq_true] at bears
    obtain ⟨_, guard, member, present⟩ := bears
    obtain ⟨r, known, rfl⟩ := List.mem_map.mp member
    by_cases absent : (selected x.readings Point.requires).isNone = true
    · rw [ite_eq_left absent] at h
      cases h
      exact .query Point.requires requires_registered
        ⟨rfl, r, known, by simpa using present⟩ (Option.isNone_iff_eq_none.mp absent)
    · rw [ite_eq_right absent] at h
      cases h
      exact .ticket Registry.Issuable.reading
  · rw [ite_eq_right bears] at h
    split at h
    · cases h
      exact .ticket Registry.Issuable.connective
    split at h
    · cases h
      exact .ticket Registry.Issuable.connective
    contradiction

theorem prepare_error (h : prepare x host = .error err) :
    Classified x.readings (Bearing x) err := by
  simp only [prepare] at h
  split at h
  · contradiction
  cases ty : x.signature.result? x.start with
  | none =>
    simp only [ty, Except.error.injEq] at h
    subst err
    exact .ticket Registry.Issuable.scope
  | some s =>
    simp only [ty] at h
    split at h
    · contradiction
    unfold symbolic at h
    split at h
    next e gated =>
      cases h
      exact gate_error gated
    change (match schedule x.signature s x.readings with
      | .ok rows => Except.ok (scopedStep (Context.make x host) s rows)
      | .error e => .error e) = .error err at h
    cases plan : schedule x.signature s x.readings with
    | ok rows => simp [plan] at h
    | error e =>
      simp only [plan, Except.error.injEq] at h
      subst err
      exact schedule_error plan

theorem path_error (valid : P1.Answerable x) (clear : inconsistent? x.signature = none)
    (prepared : prepare x host = .ok f) (path : Execution f {todo := [x.start]} (.error err)) :
    Classified x.readings (Consulted host x) err := by
  obtain ⟨a, visit, stopped⟩ := last path rfl
  have h := prepared
  by_cases empty : x.signature.rules.isEmpty = true
  · simp only [prepare, empty, ite_true, Except.ok.injEq] at h
    subst f
    unfold stationaryStep at stopped
    split at stopped
    · cases stopped; exact .ticket Registry.Issuable.fixed
    · split at stopped
      · unfold stationaryTerms? at stopped
        split at stopped
        · cases stopped; exact .ticket Registry.Issuable.fixed
        · split at stopped
          · cases hnorm : (Context.make x host).normalizeChecked x.start with
            | none =>
              rw [hnorm] at stopped
              cases stopped
              exact .ticket Registry.Issuable.searchBound
            | some norm =>
              rw [hnorm] at stopped
              cases stopped
          · cases stopped
      · cases stopped
  obtain ⟨s, ty, _⟩ := valid.start_sort
  by_cases fast : Ground.supports x s = true
  · simp only [prepare, ite_eq_right empty, ty, fast, ite_true, Except.ok.injEq] at h
    subst f
    unfold Ground.step at stopped
    split at stopped
    · contradiction
    · cases stopped
      exact .ticket Registry.Issuable.scope
  simp only [prepare, ite_eq_right empty, ty, ite_eq_right fast] at h
  unfold symbolic at h
  split at h
  · contradiction
  change (match schedule x.signature s x.readings with
    | .ok rows => Except.ok (scopedStep (Context.make x host) s rows)
    | .error e => .error e) = .ok f at h
  cases plan : schedule x.signature s x.readings with
  | error e => simp [plan] at h
  | ok rows =>
    simp only [plan, Except.ok.injEq] at h
    subst f
    exact (row stopped).map fun _ query =>
      ⟨valid, clear, s, rows, a, ty, plan, prepared, visit, query⟩

theorem classify (valid : P1.Answerable x) (clear : inconsistent? x.signature = none)
    (issued : Issued host x err) : Classified x.readings (Reached host x) err := by
  rcases issued with stopped | ⟨f, prepared, path | ⟨rfl, _⟩⟩
  · exact (prepare_error stopped).map fun _ => .inr
  · exact (path_error valid clear prepared path).map fun _ => .inl
  · exact .ticket Registry.Issuable.unbuilt

end KoreLean.Exec.Diagnostic
