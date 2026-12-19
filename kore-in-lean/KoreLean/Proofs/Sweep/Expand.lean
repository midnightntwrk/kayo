import KoreLean.Proofs.Sweep.Invariant
import KoreLean.Proofs.Sweep.Arrange

namespace KoreLean.Exec.Sweep

open Guards

structure Result (w : Frame) (s : KSort) (η : Valuation w.M) (p : Pat)
    (e : Expansion) : Prop where
  row : Exact w s η ⟨p,e⟩
  finals : ∀ a ∈ e.finals, Checked w.sig [] s a
  targets : ∀ a ∈ e.successors, Checked w.sig [] s a

variable {ctx : Context} {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat}
  {cs : Pieces} {todo : List Ranked} {q : Sweep} {e : Expansion}

theorem branches_denote {M : Model} {η : Valuation M} (a : Pat) (z : M.Val) :
    (∃ b ∈ branches a, M.denotes η b z) ↔ M.denotes η a z := by
  fun_induction branches a with
  | case1 => exact ⟨fun h => (nomatch h.choose_spec.1), False.elim⟩
  | case2 t l r left right =>
    have split : M.denotes η (.bin .disj t l r) z ↔ M.denotes η l z ∨ M.denotes η r z :=
      Iff.rfl
    rw [split, ← left, ← right]
    constructor
    · rintro ⟨b, mem, hb⟩
      exact (List.mem_append.mp mem).elim (fun h => .inl ⟨b, h, hb⟩) (fun h => .inr ⟨b, h, hb⟩)
    · rintro (⟨b, mem, hb⟩ | ⟨b, mem, hb⟩)
      · exact ⟨b, List.mem_append_left _ mem, hb⟩
      · exact ⟨b, List.mem_append_right _ mem, hb⟩
  | case3 a _ _ =>
    exact ⟨fun ⟨b, mem, hb⟩ => List.mem_singleton.mp mem ▸ hb,
      fun h => ⟨a, List.mem_singleton.mpr rfl, h⟩⟩

theorem branches_checked {sig : Signature} (a : Pat) (ok : Checked sig [] s a) :
    ∀ b ∈ branches a, Checked sig [] s b := by
  fun_induction branches a with
  | case1 => exact fun _ h => (nomatch h)
  | case2 t l r left right =>
    have eq : t = s := Option.some.inj ok.1
    subst t
    intro b mem
    exact (List.mem_append.mp mem).elim (left ok.binary.1 b) (right ok.binary.2 b)
  | case3 a _ _ =>
    intro b mem
    rw [List.mem_singleton.mp mem]
    exact ok

theorem Invariant.output (inv : Invariant w s η p cs todo q) (a : Pat) :
    a ∈ (q.finish s).successors ↔ ∃ r c, (r,c) ∈ cs ∧ a ∈ branches c.target := by
  change a ∈ q.targets.reverse.flatMap branches ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, mem, ha⟩
    rw [List.mem_reverse, inv.registers.targets, List.mem_map] at mem
    obtain ⟨⟨r,c⟩, h, rfl⟩ := mem
    exact ⟨r, c, h, ha⟩
  · rintro ⟨r, c, h, ha⟩
    refine ⟨c.target, ?_, ha⟩
    rw [List.mem_reverse, inv.registers.targets, List.mem_map]
    exact ⟨(r,c), h, rfl⟩

theorem Invariant.finish (inv : Invariant w s η p cs todo q)
    (hw : w.Lawful) (ty : w.sig.sortOK [] s = true) (acc : Accounts w s η p cs) :
    Result w s η p (q.finish s) := by
  refine ⟨acc.row hw ?_ ?_, ?_, ?_⟩
  · intro z
    change w.M.unionOf η [q.residual s] z ↔ _
    simpa only [Model.unionOf, List.mem_singleton, exists_eq_left] using inv.registers.residual z
  · intro y
    constructor
    · rintro ⟨a, ha, hy⟩
      obtain ⟨r, c, h, mem⟩ := (inv.output a).mp ha
      exact ⟨r, c, h, (branches_denote c.target y).mp ⟨a, mem, hy⟩⟩
    · rintro ⟨r, c, h, hy⟩
      obtain ⟨a, mem, ha⟩ := (branches_denote c.target y).mpr hy
      exact ⟨a, (inv.output _).mpr ⟨r, c, h, mem⟩, ha⟩
  · intro a ha
    have eq : a = q.residual s := List.mem_singleton.mp ha
    subst a
    exact residual_domain (q := q) ty inv.registers.src inv.registers.deny
  · intro a ha
    obtain ⟨r, c, h, mem⟩ := (inv.output a).mp ha
    exact branches_checked c.target (inv.history.piece r c h).target a mem

/-- Structural induction follows the actual priority sweep. There is no
    assumption that a completed row, or even a completed rank, is exact. -/
theorem run (hw : w.Lawful) (ty : w.sig.sortOK [] s = true)
    (sorts : SoundSort w.sig [] s w.M KSort.var η) (pieces : Local ctx w s η)
    (inv : Invariant w s η p cs todo q)
    (success : ctx.sweep s todo q = .ok e) : Result w s η p e := by
  induction todo generalizing cs q with
  | nil =>
    rw [Context.sweep] at success
    cases success
    exact inv.finish hw ty (inv.history.accounts (fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)))
  | cons i rest ih =>
    rw [Context.sweep] at success
    split at success
    next empty =>
      cases success
      exact inv.finish hw ty (inv.exhausted empty)
    next =>
      cases one : ctx.contribute q.source i.row with
      | error err =>
        rw [one] at success
        contradiction
      | ok c =>
        rw [one] at success
        obtain ⟨_, eligible⟩ := inv.history.source i List.mem_cons_self
        have piece := pieces p _ i.row c eligible inv.registers.src (inv.current _ _ rfl) one
        exact ih (inv.step ty sorts piece) success

theorem expandBase (hw : w.Lawful) (ty : w.sig.sortOK [] s = true)
    (sorts : SoundSort w.sig [] s w.M KSort.var η) (pieces : Local ctx w s η)
    (plan : Schedule.Correct w s todo) (base : Checked w.sig [] s p)
    (success : ctx.expandBase s todo p = .ok e) : Result w s η p e :=
  run hw ty sorts pieces (Invariant.start ty sorts plan base) success

end KoreLean.Exec.Sweep

namespace KoreLean.Exec.Sweep
open Guards

/-- Source normalization is used only after the scope, closure and
    writable-fragment checks. The local rule proof separately treats
    normalization of open patterns. -/
def Normalizes (ctx : Context) (w : Frame) (s : KSort) (η : Valuation w.M) : Prop :=
  ∀ p, Domain w.sig s p → p.finalForm = true →
    Domain w.sig s (ctx.normalize p) ∧
    SameRegion (w.M.denotes η p) (w.M.denotes η (ctx.normalize p))

def Enumeration (ctx : Context) (w : Frame) (s : KSort) (η : Valuation w.M) : Prop :=
  ∀ ps, ctx.enumerate? s = some ps →
    (∀ a ∈ ps, Checked w.sig [] s a) ∧ SameRegion (w.M.carrier s) (w.M.unionOf η ps)

/-- An output the executable drops denotes nothing. -/
def Prunes (ctx : Context) (w : Frame) (s : KSort) (η : Valuation w.M) : Prop :=
  ∀ p, ctx.void s p = true → ∀ z, ¬ w.M.denotes η p z

/-- The parts a source is read in denote the source between them. -/
def Splits (ctx : Context) (w : Frame) (s : KSort) (η : Valuation w.M) : Prop :=
  ∀ q, Checked w.sig [] s q → (∀ a ∈ ctx.stateParts s q, Checked w.sig [] s a) ∧
    SameRegion (w.M.denotes η q) (w.M.unionOf η (ctx.stateParts s q))

variable {ctx : Context} {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat}
  {rules : List Ranked} {e : Expansion}

theorem pruned (empty : Prunes ctx w s η) (h : Exact w s η ⟨p,e⟩) :
    Exact w s η ⟨p, ctx.prune s e⟩ := by
  have keep : ∀ (ps : List Pat) z,
      w.M.unionOf η (ps.filter fun q => !ctx.void s q) z ↔ w.M.unionOf η ps z := by
    intro ps z
    constructor
    · rintro ⟨q, hq, hz⟩
      exact ⟨q, (List.mem_filter.mp hq).1, hz⟩
    · rintro ⟨q, hq, hz⟩
      refine ⟨q, List.mem_filter.mpr ⟨hq, ?_⟩, hz⟩
      cases dead : ctx.void s q with
      | false => rfl
      | true => exact False.elim (empty q dead z hz)
  exact ⟨fun z => (keep e.finals z).trans (h.terminal z),
    fun y => (keep e.successors y).trans (h.image y)⟩

/-- Recover an ordered list of rows from the actual traversal of a cover.
    Empty and overlapping finite covers are allowed. -/
theorem collect {ps : List Pat} {es : List Expansion} {step : Stepper}
    (ok : ps.mapM step = .ok es) :
    ∃ rows : Certificate, rows.map Row.source = ps ∧ rows.map Row.result = es ∧
      ∀ r ∈ rows, step r.source = .ok r.result := by
  induction ps generalizing es with
  | nil =>
    have eq : [] = es := Except.ok.inj ok
    exact ⟨[], rfl, eq, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at ok
    cases hp : step p with
    | error err => rw [hp] at ok; contradiction
    | ok out =>
      rw [hp] at ok
      cases tail : ps.mapM step with
      | error err => rw [tail] at ok; contradiction
      | ok rest =>
        rw [tail] at ok
        have eq : out :: rest = es := Except.ok.inj ok
        obtain ⟨rows, src, tgt, ran⟩ := ih tail
        refine ⟨⟨p,out⟩ :: rows, congrArg (List.cons p) src,
          (congrArg (List.cons out) tgt).trans eq, ?_⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | old
        · exact hp
        · exact ran r old

theorem combine {ps : List Pat} {es : List Expansion} {step : Stepper}
    (ok : ps.mapM step = .ok es) (cover : SameRegion (w.M.denotes η p) (w.M.unionOf η ps))
    (sound : ∀ a ∈ ps, ∀ out, step a = .ok out → Exact w s η ⟨a,out⟩) :
    Exact w s η ⟨p,Context.combine es⟩ := by
  obtain ⟨rows, rfl, rfl, ran⟩ := collect ok
  have covers : ∀ z, w.M.denotes η p z ↔ ∃ r ∈ rows, w.M.denotes η r.source z := by
    intro z
    refine (cover z).trans ?_
    constructor
    · rintro ⟨a, ha, hz⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      exact ⟨r, hr, hz⟩
    · rintro ⟨r, hr, hz⟩
      exact ⟨r.source, List.mem_map.mpr ⟨r, hr, rfl⟩, hz⟩
  have exactRows : ∀ r ∈ rows, Exact w s η r := by
    intro r hr
    exact sound r.source (List.mem_map.mpr ⟨r, hr, rfl⟩) r.result (ran r hr)
  simpa only [Context.combine, List.flatMap_map, outputs] using
    (Exact.of_cover rows covers exactRows).dedup

theorem part (hw : w.Lawful) (hη : η.Sorted w.sig KSort.var)
    (ty : w.sig.sortOK [] s = true) (pieces : Local ctx w s η) (empty : Prunes ctx w s η)
    (plan : Schedule.Correct w s rules)
    (dom : Checked w.sig [] s p) (success : ctx.expandPart s rules p = .ok e) :
    Exact w s η ⟨p,e⟩ := by
  unfold Context.expandPart at success
  have sorts := soundSort_of_sorted (s := s) hw.text.sorted hη
  cases raw : ctx.expandBase s rules (splitConditions p).1 with
  | error err => simp only [raw] at success; contradiction
  | ok out =>
    simp only [raw, Except.ok.injEq] at success
    subst e
    have result := expandBase hw ty sorts pieces plan (split_spec _ dom).base raw
    exact arranged (verdicts (pruned empty
      (finish_exact hw.text.sorted hη dom (fun _ => Iff.rfl) result.row result.finals
        result.targets)))

theorem rulelessFinals_meaning (normalize : Normalizes ctx w s η)
    (scope : Checked w.sig [] s p) {qs : List Pat} (ok : ctx.rulelessFinals? s p = .ok qs)
    (z : w.M.Val) :
    w.M.unionOf η qs z ↔ w.M.denotes η p z := by
  unfold Context.rulelessFinals? at ok
  split at ok
  · cases ok
  next form =>
    have static : p.finalForm = true := by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using form
    split at ok
    next closed =>
      cases hnorm : ctx.normalizeChecked p with
      | none => rw [hnorm] at ok; cases ok
      | some norm =>
        rw [hnorm] at ok
        cases ok
        have eqNorm : ctx.normalize p = norm := by rw [Context.normalize, hnorm]; rfl
        have same := (normalize p ⟨scope, List.isEmpty_iff.mp closed⟩ static).2
        rw [eqNorm] at same
        split
        · exact (branches_denote _ z).trans (same z).symm
        · simp [Model.unionOf]
    · cases ok
      simp [Model.unionOf]

theorem expand (hw : w.Lawful) (hη : η.Sorted w.sig KSort.var)
    (ty : w.sig.sortOK [] s = true) (pieces : Local ctx w s η)
    (normalize : Normalizes ctx w s η) (empty : Prunes ctx w s η) (splits : Splits ctx w s η)
    (plan : Schedule.Correct w s rules)
    (scope : Checked w.sig [] s p) (success : ctx.expand s rules p = .ok e) :
    Exact w s η ⟨p,e⟩ := by
  unfold Context.expand at success
  split at success
  · contradiction
  next form =>
    split at success
    next none =>
      cases hrf : ctx.rulelessFinals? s p with
      | error _ => rw [hrf] at success; cases success
      | ok qs =>
        rw [hrf] at success
        cases success
        have final : Included (w.M.denotes η p) (w.Final s) := by
          intro z _ r applies
          obtain ⟨i, hi, _⟩ := plan.complete r z applies
          rw [List.isEmpty_iff.mp none] at hi
          exact List.not_mem_nil hi
        refine ⟨?_, (Exact.stationary hw final).image⟩
        intro z
        exact (rulelessFinals_meaning normalize scope hrf z).trans
          ⟨fun h => ⟨h, final z h⟩, And.left⟩
    next =>
      have static : p.finalForm = true := by
        simpa only [Bool.not_eq_true', Bool.not_eq_false] using form
      have normalized : Checked w.sig [] s (ctx.sourceForm p) ∧
          SameRegion (w.M.denotes η p) (w.M.denotes η (ctx.sourceForm p)) := by
        unfold Context.sourceForm
        split
        · exact ⟨scope, fun _ => Iff.rfl⟩
        next closed =>
          have free : p.freeVars = [] := by
            simpa only [Pat.closed, Bool.not_eq_true', Bool.not_eq_false,
              List.isEmpty_iff] using closed
          have normal := normalize _ ⟨scope, free⟩ static
          split
          · split
            · exact ⟨scope, fun _ => Iff.rfl⟩
            · exact ⟨normal.1.checked, normal.2⟩
          · exact ⟨normal.1.checked, normal.2⟩
      obtain ⟨dom, same⟩ := normalized
      obtain ⟨typed, parts⟩ := splits _ dom
      have cover : SameRegion (w.M.denotes η p)
          (w.M.unionOf η (ctx.stateParts s (ctx.sourceForm p))) :=
        fun z => (same z).trans (parts z)
      have many : ∀ results,
          (ctx.stateParts s (ctx.sourceForm p)).mapM (ctx.expandPart s rules) = .ok results →
          Exact w s η ⟨p, Context.combine results⟩ := fun results ran =>
        combine ran cover fun a ha out ok => part hw hη ty pieces empty plan (typed a ha) ok
      split at success
      next q one =>
        rw [one] at typed cover
        have row := part hw hη ty pieces empty plan (typed q (.head _)) success
        have src : ∀ z, w.M.denotes η p z ↔ w.M.denotes η q z := fun z =>
          (cover z).trans ⟨fun ⟨a, mem, hz⟩ => by rw [List.mem_singleton.mp mem] at hz; exact hz,
            fun hz => ⟨q, .head _, hz⟩⟩
        exact ⟨fun z => (row.terminal z).trans
            ⟨fun h => ⟨(src z).mpr h.1, h.2⟩, fun h => ⟨(src z).mp h.1, h.2⟩⟩,
          fun y => (row.image y).trans
            ⟨fun ⟨z, hz, st⟩ => ⟨z, (src z).mpr hz, st⟩, fun ⟨z, hz, st⟩ => ⟨z, (src z).mp hz, st⟩⟩⟩
      next =>
        cases ran : (ctx.stateParts s (ctx.sourceForm p)).mapM (ctx.expandPart s rules) with
        | error err => simp only [ran] at success; contradiction
        | ok results =>
          simp only [ran, Except.ok.injEq] at success
          subst e
          exact many results ran

theorem covered (hw : w.Lawful) (hη : η.Sorted w.sig KSort.var)
    (ty : w.sig.sortOK [] s = true) (pieces : Local ctx w s η)
    (normalize : Normalizes ctx w s η) (empty : Prunes ctx w s η) (splits : Splits ctx w s η)
    (enum : Enumeration ctx w s η)
    (plan : Schedule.Correct w s rules) (scope : Checked w.sig [] s p)
    (success : ctx.expandOrdinary s rules p = .ok e) :
    Exact w s η ⟨p,e⟩ := by
  unfold Context.expandOrdinary at success
  split at success
  next test =>
    cases found : ctx.enumerate? s with
    | none =>
      rw [found] at success
      exact expand hw hη ty pieces normalize empty splits plan scope success
    | some ps =>
      obtain ⟨checked, full⟩ := enum ps found
      rw [found] at success
      cases many : ps.mapM (ctx.expand s rules) with
      | error err => simp only [many] at success; contradiction
      | ok results =>
        simp only [many, Except.ok.injEq] at success
        subst e
        apply combine many
        · have top := (Bool.and_eq_true_iff.mp test).1
          have src : SortedAt w.sig w.M KSort.var η s p :=
            ⟨scope.1, soundSort_of_sorted hw.text.sorted hη p scope⟩
          intro z
          refine Iff.trans ?_ (full z)
          rw [← KSort.subst_id s]
          exact ⟨src.inside z, fun hz => top_full src top hz⟩
        · intro a ha out ran
          exact expand hw hη ty pieces normalize empty splits plan (checked a ha) ran
  next => exact expand hw hη ty pieces normalize empty splits plan scope success

end KoreLean.Exec.Sweep
