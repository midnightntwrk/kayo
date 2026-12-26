import KoreLean.Proofs.Sweep.Domain
import KoreLean.Interpreter.Step
import KoreLean.Proofs.Schedule

namespace KoreLean.Exec.Sweep
open Guards

variable {sig : Signature} {s : KSort} {q : Sweep} {M : Model} {η : Valuation M}

theorem residual_domain (ty : sig.sortOK [] s = true)
    (a : Checked sig [] s q.source) (b : Checked sig [] s q.blocked) :
    Checked sig [] s (q.residual s) :=
  Typed.both ty a (Typed.negated ty b)

theorem residual_iff (sorts : SoundSort sig [] s M KSort.var η)
    (a : Checked sig [] s q.source) (b : Checked sig [] s q.blocked) (z : M.Val) :
    M.denotes η (q.residual s) z ↔ M.denotes η q.source z ∧ ¬ M.denotes η q.blocked z := by
  have src := Typed.sorted a sorts
  have deny := Typed.sorted b sorts
  have child := Typed.child b sorts
  unfold residual Model.denotes
  rw [conjoin_iff src (sorted_neg deny child) z, neg_iff deny child z]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, src.inside z h.1, h.2⟩⟩

end KoreLean.Exec.Sweep

namespace KoreLean.Exec.Sweep

open Guards

/-- Evidence for a single successful contribution. The source region for
    its guard and image includes all peers at the same priority. -/
structure Piece (w : Frame) (s : KSort) (η : Valuation w.M) (p : Pat)
    (r : Rule) (c : Contribution) : Prop where
  blocks : Checked w.sig [] s c.blocks
  target : Checked w.sig [] s c.target
  guard : ∀ z, w.Remaining s (w.M.denotes η p) (w.priority r) z →
    (w.M.denotes η c.blocks z ↔ w.Applies s r z)
  image : SameRegion (w.M.denotes η c.target) (w.RuleImage s (w.M.denotes η p) r)
  unique : ∀ z σ ρ, w.M.denotes η p z → w.Enabled s r z → w.MatchAt s r σ ρ z →
    AtMostOne (w.M.denote σ ρ r.rhs)

/-- Rule-local obligation, independent of the traversal and the order
    chosen for equal priorities. -/
def Local (ctx : Context) (w : Frame) (s : KSort) (η : Valuation w.M) : Prop :=
  ∀ p source (r : Schemas.Instance) c, Schedule.Eligible w.sig s r → Checked w.sig [] s source →
    SameRegion (w.M.denotes η source) (w.Remaining s (w.M.denotes η p) (w.priority r.source)) →
    ctx.contribute source r = .ok c → Piece w s η p r.source c

/-- The semantic history is a ghost list. No list of matches, valuations
    or priority proofs is carried by the executable. -/
structure History (w : Frame) (s : KSort) (η : Valuation w.M) (p : Pat)
    (cs : Pieces) (todo : List Ranked) : Prop where
  piece : ∀ r c, (r,c) ∈ cs → Piece w s η p r c
  pending : ∀ r z, w.M.denotes η p z → w.Enabled s r z →
    (∃ c, (r,c) ∈ cs) ∨ ∃ i ∈ todo, i.rule = r
  before : ∀ r c, (r,c) ∈ cs → ∀ i ∈ todo, w.priority r ≤ w.priority i.rule
  source : ∀ i ∈ todo, i.rule ∈ w.sig.rules ∧ Schedule.Eligible w.sig s i.row
  ordered : todo.Pairwise (fun a b => a.rank ≤ b.rank)
  labels : ∃ k : Int, ∀ i ∈ todo, w.priority i.rule = i.rank + k

namespace History

variable {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat} {cs : Pieces}
  {todo : List Ranked} {i j : Ranked} {c : Contribution}

theorem start (plan : Schedule.Correct w s todo) : History w s η p [] todo :=
  ⟨fun _ _ h => False.elim (List.not_mem_nil h),
    fun r z _ h => .inr (plan.complete r z h.1),
    fun _ _ h => False.elim (List.not_mem_nil h),
    plan.source, plan.ordered, plan.labels⟩

theorem least (h : History w s η p cs (i :: todo)) (hj : j ∈ i :: todo) :
    w.priority i.rule ≤ w.priority j.rule := by
  obtain ⟨k, label⟩ := h.labels
  rw [label i List.mem_cons_self, label j hj]
  apply Int.add_le_add_right
  rcases List.mem_cons.mp hj with eq | member
  · subst j
    exact Int.le_refl _
  · exact (List.pairwise_cons.mp h.ordered).1 j member

theorem record (h : History w s η p cs (i :: todo)) (ok : Piece w s η p i.rule c) :
    History w s η p ((i.rule,c) :: cs) todo := by
  refine ⟨?_, ?_, ?_, fun j hj => h.source j (List.mem_cons_of_mem _ hj),
    (List.pairwise_cons.mp h.ordered).2, ?_⟩
  · intro r d hd
    rcases List.mem_cons.mp hd with eq | old
    · cases eq
      exact ok
    · exact h.piece r d old
  · intro r z hz enabled
    rcases h.pending r z hz enabled with ⟨d, hd⟩ | ⟨j, hj, eq⟩
    · exact .inl ⟨d, List.mem_cons_of_mem _ hd⟩
    · rcases List.mem_cons.mp hj with first | tail
      · subst j
        subst r
        exact .inl ⟨c, List.mem_cons_self⟩
      · exact .inr ⟨j, tail, eq⟩
  · intro r d hd j hj
    rcases List.mem_cons.mp hd with eq | old
    · cases eq
      exact h.least (List.mem_cons_of_mem _ hj)
    · exact h.before r d old j (List.mem_cons_of_mem _ hj)
  · obtain ⟨k, label⟩ := h.labels
    exact ⟨k, fun j hj => label j (List.mem_cons_of_mem _ hj)⟩

/-- At a change of priority the entire remaining region can be recovered
    from recorded blockers. Even a discarded match that applied outside
    its own remaining region cannot invalidate this equality. -/
theorem fresh (h : History w s η p cs (i :: todo))
    (past : ∀ r c, (r,c) ∈ cs → w.priority r < w.priority i.rule) (z : w.M.Val) :
    (w.M.denotes η p z ∧ ¬ Blocked w.M η cs z) ↔
      w.Remaining s (w.M.denotes η p) (w.priority i.rule) z := by
  constructor
  · rintro ⟨hz, clear⟩
    refine ⟨hz, ?_⟩
    intro r lt applies
    obtain ⟨t, en⟩ := applies.enabled
    rcases h.pending t z hz en with ⟨c, hc⟩ | ⟨j, hj, eq⟩
    · exact clear ⟨t, c, hc, ((h.piece t c hc).guard z ⟨hz, en.2⟩).mpr en.1⟩
    · subst t
      exact en.2 r (Int.lt_of_lt_of_le lt (h.least hj)) applies
  · rintro ⟨hz, clear⟩
    refine ⟨hz, ?_⟩
    rintro ⟨r, d, hd, block⟩
    have lt := past r d hd
    exact clear r lt (((h.piece r d hd).guard z
      ⟨hz, fun t ht => clear t (Int.lt_trans ht lt)⟩).mp block)

theorem accounts (h : History w s η p cs todo)
    (done : ∀ r z, w.M.denotes η p z → w.Enabled s r z → ∀ i ∈ todo, i.rule ≠ r) :
    Accounts w s η p cs := by
  have coverage : ∀ r z, w.M.denotes η p z → w.Enabled s r z → ∃ c, (r,c) ∈ cs := by
    intro r z hz en
    rcases h.pending r z hz en with old | ⟨i, hi, eq⟩
    · exact old
    · exact False.elim (done r z hz en i hi eq)
  refine ⟨coverage, fun r c hc => (h.piece r c hc).guard,
    fun r c hc => (h.piece r c hc).image, ?_⟩
  intro r z σ ρ hz en matchAt
  obtain ⟨c, hc⟩ := coverage r z hz en
  exact (h.piece r c hc).unique z σ ρ hz en matchAt

end History
end KoreLean.Exec.Sweep

namespace KoreLean.Exec.Sweep

open Guards

/-- Value of the three executable registers after processing a prefix.
    The residual accounts for *all* processed rules. The blocked register
    itself records only the peers encountered at the current rank. -/
structure Registers (w : Frame) (s : KSort) (η : Valuation w.M) (p : Pat)
    (cs : Pieces) (q : Sweep) : Prop where
  src : Checked w.sig [] s q.source
  deny : Checked w.sig [] s q.blocked
  residual : ∀ z, w.M.denotes η (q.residual s) z ↔ w.M.denotes η p z ∧ ¬ Blocked w.M η cs z
  targets : q.targets = cs.map (fun pair => pair.2.target)

structure Invariant (w : Frame) (s : KSort) (η : Valuation w.M) (p : Pat)
    (cs : Pieces) (todo : List Ranked) (q : Sweep) : Prop where
  history : History w s η p cs todo
  registers : Registers w s η p cs q
  current : ∀ i rest, todo = i :: rest →
    SameRegion (w.M.denotes η q.source) (w.Remaining s (w.M.denotes η p) (w.priority i.rule))

variable {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat} {cs : Pieces}
  {todo : List Ranked} {i : Ranked} {q : Sweep} {c : Contribution}

theorem blocked_cons {r : Rule} (z : w.M.Val) :
    Blocked w.M η ((r,c) :: cs) z ↔ Blocked w.M η cs z ∨ w.M.denotes η c.blocks z := by
  constructor
  · rintro ⟨t, d, hd, hb⟩
    rcases List.mem_cons.mp hd with eq | old
    · cases eq
      exact .inr hb
    · exact .inl ⟨t, d, old, hb⟩
  · rintro (⟨t, d, hd, hb⟩ | hb)
    · exact ⟨t, d, List.mem_cons_of_mem _ hd, hb⟩
    · exact ⟨r, c, List.mem_cons_self, hb⟩

theorem Registers.reset {base : Pat} {out : List Pat}
    (ty : w.sig.sortOK [] s = true) (sorts : SoundSort w.sig [] s w.M KSort.var η)
    (dom : Checked w.sig [] s base)
    (region : ∀ z, w.M.denotes η base z ↔ w.M.denotes η p z ∧ ¬ Blocked w.M η cs z)
    (targets : out = cs.map (fun pair => pair.2.target)) :
    Registers w s η p cs ⟨base, .bot s, out⟩ := by
  refine ⟨dom, Typed.bot ty, ?_, targets⟩
  intro z
  rw [residual_iff (q := ⟨base, .bot s, out⟩) sorts dom (Typed.bot ty) z]
  exact ⟨fun h => (region z).mp h.1, fun h => ⟨(region z).mpr h, fun hbot => hbot⟩⟩

theorem Registers.add {r : Rule}
    (ty : w.sig.sortOK [] s = true) (sorts : SoundSort w.sig [] s w.M KSort.var η)
    (reg : Registers w s η p cs q) (ok : Piece w s η p r c) :
    Registers w s η p ((r,c) :: cs) (q.add s c) := by
  have either := Typed.either ty reg.deny ok.blocks
  refine ⟨reg.src, either, ?_, congrArg (List.cons c.target) reg.targets⟩
  intro z
  have union : w.M.denotes η (disjoin s q.blocked c.blocks) z ↔
      w.M.denotes η q.blocked z ∨ w.M.denotes η c.blocks z :=
    disjoin_iff (Typed.sorted reg.deny sorts) (Typed.sorted ok.blocks sorts) z
  have prev := reg.residual z
  rw [residual_iff (q := q) sorts reg.src reg.deny z] at prev
  rw [residual_iff (q := q.add s c) sorts reg.src either z, blocked_cons]
  change w.M.denotes η q.source z ∧ ¬ w.M.denotes η (disjoin s q.blocked c.blocks) z ↔ _
  rw [union]
  constructor
  · rintro ⟨hz, neither⟩
    have h := prev.mp ⟨hz, fun b => neither (.inl b)⟩
    exact ⟨h.1, fun side => side.elim h.2 (fun b => neither (.inr b))⟩
  · rintro ⟨hz, neither⟩
    have h := prev.mpr ⟨hz, fun b => neither (.inl b)⟩
    exact ⟨h.1, fun side => side.elim h.2 (fun b => neither (.inr b))⟩

namespace Invariant

theorem start (ty : w.sig.sortOK [] s = true)
    (sorts : SoundSort w.sig [] s w.M KSort.var η)
    (plan : Schedule.Correct w s todo) (dom : Checked w.sig [] s p) :
    Invariant w s η p [] todo ⟨p, .bot s, []⟩ := by
  have initial : ∀ z, w.M.denotes η p z ↔ w.M.denotes η p z ∧ ¬ Blocked w.M η [] z := by
    intro z
    refine ⟨fun hz => ⟨hz, ?_⟩, And.left⟩
    rintro ⟨_, _, h, _⟩
    exact List.not_mem_nil h
  refine ⟨History.start plan, Registers.reset ty sorts dom initial rfl, ?_⟩
  rintro i rest rfl z
  have history : History w s η p [] (i :: rest) := History.start plan
  exact (initial z).trans (history.fresh (fun _ _ h => False.elim (List.not_mem_nil h)) z)

theorem step (ty : w.sig.sortOK [] s = true) (sorts : SoundSort w.sig [] s w.M KSort.var η)
    (inv : Invariant w s η p cs (i :: todo) q) (ok : Piece w s η p i.rule c) :
    Invariant w s η p ((i.rule,c) :: cs) todo ((q.add s c).advance s i.rank todo) := by
  have history := inv.history.record ok
  have reg := inv.registers.add ty sorts ok
  cases todo with
  | nil => exact ⟨history, reg, fun _ _ h => nomatch h⟩
  | cons j rest =>
    rw [advance]
    obtain ⟨k, labels⟩ := inv.history.labels
    have a := labels i List.mem_cons_self
    have b := labels j (List.mem_cons_of_mem _ List.mem_cons_self)
    split
    next tie =>
      have eq : w.priority j.rule = w.priority i.rule := by rw [a, b, tie]
      refine ⟨history, reg, ?_⟩
      rintro t tail h
      cases h
      rw [eq]
      exact inv.current i _ rfl
    next diff =>
      have lt : w.priority i.rule < w.priority j.rule := by
        have le := (List.pairwise_cons.mp inv.history.ordered).1 j List.mem_cons_self
        rw [a, b]
        exact Int.add_lt_add_right ((Int.lt_or_eq_of_le le).resolve_right diff) k
      have earlier : ∀ r d, (r,d) ∈ (i.rule,c) :: cs → w.priority r < w.priority j.rule := by
        intro r d hd
        rcases List.mem_cons.mp hd with eq | old
        · cases eq
          exact lt
        · exact Int.lt_of_le_of_lt (inv.history.before r d old i List.mem_cons_self) lt
      refine ⟨history, Registers.reset ty sorts (residual_domain (q := q.add s c) ty reg.src reg.deny)
        reg.residual reg.targets, ?_⟩
      intro t tail h z
      cases h
      exact (reg.residual z).trans (history.fresh earlier z)

theorem exhausted (inv : Invariant w s η p cs (i :: todo) q) (empty : isBot q.source = true) :
    Accounts w s η p cs := by
  apply inv.history.accounts
  intro r z hz en j hj eq
  subst r
  have le := inv.history.least hj
  have here := (inv.current i todo rfl z).mpr
    ⟨hz, fun r hr => en.2 r (Int.lt_of_lt_of_le hr le)⟩
  exact bot_empty empty z here

end Invariant
end KoreLean.Exec.Sweep
