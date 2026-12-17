import KoreLean.Proofs.Priority
import KoreLean.Proofs.Ground.Values

namespace KoreLean.Exec.Ground

structure Accepted (x : Request) (s : KSort) (r : Rule) : Prop where
  params : r.params = []
  sort : r.ty = s
  priority : (priority? r.attrs).isSome = true
  lhs : tree x.signature s r.lhs = true
  rhs : tree x.signature s r.rhs = true ∨ (emptyResult r = true ∧ knownEmpty x.readings = true)

structure Ready (x : Request) (s : KSort) : Prop where
  sort : x.signature.result? x.start = some s
  ground : s.ground = true
  rules : x.signature.rules ≠ []
  clear : unopposed x.signature = true
  count : (Point.cardinality.key, "one-value") ∈ x.readings
  start : tree x.signature s x.start = true
  checked : ∀ r ∈ x.signature.rules, Accepted x s r
  writes : Writable x (pool x)

variable {x : Request} {s : KSort} {r : Rule} {p : Pat} {cs : List Rule}

theorem ready (h : supports x s = true) : Ready x s := by
  unfold supports at h
  obtain ⟨sort, ground, rules, clear, count, start, checked, writes⟩ := of_decide_eq_true h
  refine ⟨sort, ground, rules, clear, count, start, ?_, (writable_iff _ _).mp writes⟩
  intro a ha
  have ok := List.all_eq_true.mp checked a ha
  unfold supportedRule at ok
  obtain ⟨params, ty, priority, lhs, rhs⟩ := of_decide_eq_true ok
  exact ⟨params, ty, priority, lhs, rhs⟩

theorem Ready.basis (h : Ready x s) {std : Standard} {w : Frame} (hw : w.Realizes std x) :
    Basis x.signature w := by
  have sorted := hw.2.2.2.text.sorted
  have laws := hw.2.2.2.text.attributes
  rw [hw.2.1] at sorted laws
  exact ⟨sorted, laws, h.clear, hw.2.2.1 _ _ h.count⟩

theorem Accepted.target (h : Accepted x s r) (live : emptyResult r = false) :
    tree x.signature s r.rhs = true := by
  rcases h.rhs with ht | ⟨he, _⟩
  · exact ht
  · rw [live] at he
    contradiction

theorem Accepted.rank_eq (h : Accepted x s r) (w : Frame) : rank r = w.priority r := by
  have known := h.priority
  cases he : priority? r.attrs with
  | none => simp [he] at known
  | some n => simp only [rank, Frame.priority, he, Priority.fixed w.choice r.attrs he, Option.getD_some]

theorem pool_iff :
    p ∈ pool x ↔ p = x.start ∨
      ∃ a ∈ x.signature.rules, emptyResult a = false ∧ a.rhs = p := by
  simp only [pool, List.mem_cons, List.mem_eraseDups, List.mem_map, List.mem_filter,
    Bool.not_eq_true', and_assoc]

theorem Ready.source (h : Ready x s) (hp : p ∈ pool x) : tree x.signature s p = true := by
  rcases pool_iff.mp hp with init | ⟨a, ha, live, rfl⟩
  · rw [init]
    exact h.start
  · exact (h.checked a ha).target live

theorem candidate_iff {rs : Readings} {rules : List Rule} :
    r ∈ candidates rs rules p ↔
      r ∈ rules ∧ r.lhs = p ∧ (emptyResult r = false ∨ blocksEmpty rs = true) := by
  simp only [candidates, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]

/-- The minimum cut is computed once per source. All peers survive it. -/
theorem winner_iff :
    r ∈ winners cs ↔ r ∈ cs ∧ ∀ a ∈ cs, rank r ≤ rank a := by
  simp only [winners, List.mem_filter, beq_iff_eq, List.min?_eq_some_iff]
  constructor
  · rintro ⟨hr, _, least⟩
    exact ⟨hr, fun a ha => least _ (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩
  · rintro ⟨hr, least⟩
    refine ⟨hr, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    intro n hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    exact least a ha

theorem target_iff :
    p ∈ targets cs ↔ ∃ a ∈ winners cs, emptyResult a = false ∧ a.rhs = p := by
  simp only [targets, List.mem_eraseDups, List.mem_map, List.mem_filter,
    Bool.not_eq_true', and_assoc]

theorem targets_closed (x : Request) (p : Pat) :
    ∀ q ∈ (expand x.readings x.signature.rules p).successors, q ∈ pool x := by
  intro q hq
  obtain ⟨a, ha, live, eq⟩ := target_iff.mp hq
  have hc := (winner_iff.mp ha).1
  exact pool_iff.mpr (.inr ⟨a, (candidate_iff.mp hc).1, live, eq⟩)

theorem step_ok (hp : p ∈ pool x) :
    step x p = .ok (expand x.readings x.signature.rules p) := by
  simp [step, hp]

theorem step_result {e : Expansion} (ok : step x p = .ok e) :
    p ∈ pool x ∧ expand x.readings x.signature.rules p = e := by
  by_cases hp : p ∈ pool x
  · rw [step_ok hp] at ok
    exact ⟨hp, Except.ok.inj ok⟩
  · simp [step, hp] at ok

end KoreLean.Exec.Ground
