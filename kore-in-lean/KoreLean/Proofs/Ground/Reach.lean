import KoreLean.Proofs.Ground.Exact
import KoreLean.Proofs.Answers
import KoreLean.Theory.Plain
import KoreLean.Proofs.Search
import KoreLean.GroundRules
import KoreLean.Proofs.Graph
import KoreLean.Proofs.OutputSet
import KoreLean.Proofs.Diamond

/-! For every accepted ground system, soundness of any observed finals
    follows from the text and its readings. No matcher, plugin, graph
    invariant or StepSound hypothesis is left to the caller. -/

namespace KoreLean.Exec.Ground

variable {x : Request} {s : KSort} {fs : List Pat}

theorem Ready.prepare_eq (h : Ready x s) (ok : supports x s = true) (host : Builtin.Host) :
    prepare x host = .ok (step x) := by
  have ne : ¬ x.signature.rules.isEmpty = true := fun eq => h.rules (List.isEmpty_iff.mp eq)
  simp only [prepare, ite_eq_right ne, h.sort, ok, ite_true]

theorem prepared_sound (std : Standard) (host : Builtin.Host) (ok : supports x s = true) :
    ∀ f, prepare x host = .ok f → StepSound std x f := by
  intro f hf
  have h := ready ok
  rw [h.prepare_eq ok host] at hf
  have eq := Except.ok.inj hf
  subst f
  exact h.step_sound std

theorem answer_sound (std : Standard) {host : Exec.HostCompiler} (ok : supports x s = true)
    (observed : Answers (evaluator host) x (.finals fs)) :
    Writable x fs ∧ P2 std x fs :=
  finals_sound (prepared_sound std (host x) ok) observed

theorem replay_sound (std : Standard) {host : Exec.HostCompiler} {rows : Certificate}
    (ok : supports x s = true)
    (checked : verify host x ⟨.finals fs, .graph rows⟩ = true) :
    P2 std x fs :=
  verified_finals (prepared_sound std (host x) ok) checked

theorem text_sound (std : Standard) {text root initial : String} {rs : Readings}
    {budget : Nat} {report : Report}
    (parsed : Parser.request text root initial rs = .ok x)
    (ok : supports x s = true)
    (ran : runText text root initial rs budget = .ok (some report))
    (answer : report.answer = .finals fs) :
    P1.Answerable x ∧ Writable x fs ∧ P2 std x fs := by
  unfold runText at ran
  rw [parsed] at ran
  have runEq : run defaultCompiler x budget = some report := Except.ok.inj ran
  have observed : Answers evaluate x (.finals fs) :=
    ⟨budget, Option.map_eq_some_iff.mpr ⟨report, runEq, answer⟩⟩
  have valid : P1.refusal x = none := by
    cases hv : P1.refusal x with
    | none => rfl
    | some reason =>
      simp only [run, hv, Option.some.injEq] at runEq
      subst report
      cases answer
  exact ⟨(P1.refusal_none _).mp valid, answer_sound std (host := defaultCompiler) ok observed⟩

end KoreLean.Exec.Ground

namespace KoreLean.Exec.Ground

variable {x : Request} {s : KSort} {rows : Certificate}

/-- Unopposed signatures contain only plain rewrite axioms. The same
    check that licenses separation excludes the empty-axiom check.
    This is not a proof that all the remaining conventions have a model. -/
theorem no_bottom {sig : Signature} (h : unopposed sig = true) :
    inconsistent? sig = none := by
  unfold inconsistent?
  cases he : sig.axioms.find? (bottomCheck sig) with
  | none => rfl
  | some f =>
    have found := List.find?_some he
    have silent := unopposed_no_assertion h (List.mem_of_find?_eq_some he)
    simp [bottomCheck, silent] at found

theorem finite_domain (x : Request) :
    ∀ p ∈ pool x, ∃ e, step x p = .ok e ∧ ∀ q ∈ e.successors, q ∈ pool x :=
  fun p hp => ⟨_, step_ok hp, targets_closed x p⟩

theorem source_only {p q : Pat}
    (mem : q ∈ (expand x.readings x.signature.rules p).finals) : q = p := by
  change q ∈ (if (candidates x.readings x.signature.rules p).isEmpty then [p] else []) at mem
  split at mem
  · exact List.mem_singleton.mp mem
  · exact False.elim (List.not_mem_nil mem)

/-- The shape check covers every possible output, not just the first
    traversal of the graph. This also holds for an arbitrary accepted replay. -/
theorem Ready.outputs_writable (h : Ready x s) (checked : check (step x) x.start rows = true) :
    Writable x (outputs rows) := by
  intro q hq
  obtain ⟨r, hr, terminal⟩ := List.mem_flatMap.mp hq
  simp only [check, Bool.and_eq_true, List.all_eq_true] at checked
  have replay := (checked.2 r hr).1
  obtain ⟨hp, eq⟩ := step_result (replayRow_ok replay)
  change q ∈ r.result.finals at terminal
  rw [← eq] at terminal
  rw [source_only (x := x) (p := r.source) terminal]
  exact h.writes r.source hp

theorem run_of_search {host : Exec.HostCompiler} {n : Nat}
    (valid : P1.Answerable x) (ok : supports x s = true)
    (searched : explore (step x) x.start n = some (.ok rows)) :
    run host x n = some ⟨.finals (outputs rows), .graph rows⟩ := by
  have h := ready ok
  have executed : Execution (step x) {todo := [x.start]} (.ok rows) :=
    search_iff.mp ⟨n, searched⟩
  have replay := search_replays (step x) x.start rows executed
  have writes := (writable_iff _ _).mpr (h.outputs_writable replay)
  simp only [run, (P1.refusal_none x).mpr valid, runValid, no_bottom h.clear,
    refute?_unopposed h.clear,
    h.prepare_eq ok (host x), searched, Option.map, summarize, writes, ite_true]

end KoreLean.Exec.Ground

/-! Finite completion for the integrated evaluator. P1 and fragment
    recognition are input checks. No correctness hypothesis on the
    evaluator, a plugin or a compiler is needed. -/

namespace KoreLean.Exec.Ground

variable {x : Request} {s : KSort} {rows : Certificate}

theorem budget_eq (ok : supports x s = true) : budget? x = some (budget x) := by
  simp only [budget?, (ready ok).sort, ok, ite_true]

/-- Reachability of every recorded node from every element of the start.
    Both the initial singleton and target inhabitation follow from the text. -/
theorem Ready.reaches (h : Ready x s) (std : Standard)
    (checked : check (step x) x.start rows = true)
    {p : Pat} (seen : records rows p = true) : P4 std x p := by
  apply (checked_reach (h.step_sound std) checked seen).onePath
  intro w hw ρ _
  unfold records at seen
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp seen)
  simp only [check, Bool.and_eq_true, List.all_eq_true] at checked
  have mem := (step_result (replayRow_ok (checked.2 r hr).1)).1
  have b := h.basis hw
  obtain ⟨v, _, target⟩ := value b _ _ (h.source mem)
  obtain ⟨u, _, initial⟩ := value b _ _ h.start
  exact ⟨⟨v, (target KSort.var ρ v).mpr rfl⟩, fun a c ha hc =>
    ((initial KSort.var ρ a).mp ha).trans ((initial KSort.var ρ c).mp hc).symm⟩

/-- The report is ordinary graph evidence, usable by the common checker. -/
def report (rows : Certificate) : Report := ⟨.finals (outputs rows), .graph rows⟩

structure Certified (std : Standard) (host : Exec.HostCompiler) (x : Request)
    (rows : Certificate) : Prop where
  replay : verify host x (report rows) = true
  checked : check (step x) x.start rows = true
  writes : Writable x (outputs rows)
  finals : P2 std x (outputs rows)
  reach : ∀ p, records rows p = true → P4 std x p

theorem run_exists (host : Exec.HostCompiler)
    (valid : P1.Answerable x) (ok : supports x s = true) :
    ∃ rows, run host x (budget x) = some (report rows) ∧
      check (step x) x.start rows = true := by
  have start : x.start ∈ pool x := .head _
  obtain ⟨rows, searched, _⟩ := finite_search start (finite_domain x)
  exact ⟨rows, run_of_search valid ok searched, search_replays (step x) x.start rows
    (search_iff.mp ⟨budget x, searched⟩)⟩

theorem run_complete (std : Standard) (host : Exec.HostCompiler)
    (valid : P1.Answerable x) (ok : supports x s = true) :
    ∃ rows, (∀ n, budget x ≤ n → run host x n = some (report rows)) ∧
      Certified std host x rows := by
  obtain ⟨rows, ran, checked⟩ := run_exists host valid ok
  obtain ⟨_, _, writes, replay⟩ := graph_of_finals (fs := outputs rows) ran rfl
  refine ⟨rows, ?_, replay, checked, writes, replay_sound std ok replay,
    fun _ seen => (ready ok).reaches std checked seen⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact run_stable host x (budget x) k _ ran

/-- Once the request parses and both input checks pass, the computed
    budget suffices. In particular no successful-run premise is needed. -/
theorem text_complete (std : Standard) {text root initial : String} {rs : Readings}
    (parsed : Parser.request text root initial rs = .ok x)
    (valid : P1.Answerable x) (ok : supports x s = true) :
    budget? x = some (budget x) ∧ ∃ rows,
      runText text root initial rs (budget x) = .ok (some (report rows)) ∧
      Certified std defaultCompiler x rows := by
  obtain ⟨rows, runs, cert⟩ := run_complete std defaultCompiler valid ok
  refine ⟨budget_eq ok, rows, ?_, cert⟩
  unfold runText
  rw [parsed]
  change (Except.ok (run defaultCompiler x (budget x)) : Except String (Option Report)) = _
  rw [runs _ (Nat.le_refl _)]

end KoreLean.Exec.Ground

/-! The result set can be compared directly with independent finite
    ground reductions. The proof needs no inhabited-model assumption. -/

namespace KoreLean.Exec.Ground

variable {x : Request} {s : KSort} {p q : Pat} {r : Rule} {rows : Certificate}

theorem live_iff : emptyResult r = false ↔ r.rhs ≠ Pat.bot r.ty :=
  Bool.eq_false_iff.trans (not_congr empty_iff)

theorem applies_iff :
    r ∈ candidates x.readings x.signature.rules p ↔ GroundRules.Applies x p r := by
  simp only [candidate_iff, live_iff, blocksEmpty, List.contains_iff_mem, GroundRules.Applies]

theorem Accepted.priority_eq (hr : Accepted x s r) :
    priority? r.attrs = some (rank r) := by
  have h := hr.priority
  cases he : priority? r.attrs with
  | none => simp [he] at h
  | some n => simp [rank, he]

theorem Ready.enabled_iff (h : Ready x s) :
    r ∈ winners (candidates x.readings x.signature.rules p) ↔ GroundRules.Enabled x p r := by
  rw [winner_iff]
  constructor
  · rintro ⟨hr, least⟩
    have applies := applies_iff.mp hr
    refine ⟨applies, rank r, (h.checked r applies.1).priority_eq, ?_⟩
    intro a ha m hm
    have eq := Option.some.inj ((h.checked a ha.1).priority_eq.symm.trans hm)
    rw [← eq]
    exact least a (applies_iff.mpr ha)
  · rintro ⟨hr, n, hn, least⟩
    refine ⟨applies_iff.mpr hr, ?_⟩
    intro a ha
    have applies := applies_iff.mp ha
    have eq := Option.some.inj ((h.checked r hr.1).priority_eq.symm.trans hn)
    rw [eq]
    exact least a applies _ (h.checked a applies.1).priority_eq

theorem Ready.edge_iff (h : Ready x s) :
    q ∈ targets (candidates x.readings x.signature.rules p) ↔ GroundRules.Edge x p q := by
  simp only [target_iff, h.enabled_iff, live_iff, GroundRules.Edge]

theorem Ready.edges (h : Ready x s) (ok : check (step x) x.start rows = true) :
    ∀ row ∈ rows, ∀ q, q ∈ row.result.successors ↔ GroundRules.Edge x row.source q := by
  intro row hr target
  have eq := (step_result (replayed ok row hr)).2
  rw [← eq]
  exact h.edge_iff

theorem terminal_iff :
    candidates x.readings x.signature.rules p = [] ↔ GroundRules.Terminal x p := by
  rw [List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun _ => not_congr applies_iff

theorem row_finals (ok : check (step x) x.start rows = true) (row : Row) (hr : row ∈ rows) :
    q ∈ row.result.finals ↔ q = row.source ∧ GroundRules.Terminal x row.source := by
  rw [← (step_result (replayed ok row hr)).2, ← terminal_iff]
  by_cases empty : candidates x.readings x.signature.rules row.source = []
  · simp [expand, empty]
  · have ne : ¬ (candidates x.readings x.signature.rules row.source).isEmpty = true :=
      fun h => empty (List.isEmpty_iff.mp h)
    simp [expand, ne, empty]

theorem Ready.derives (h : Ready x s) (ok : check (step x) x.start rows = true) :
    GroundRules.Derives x (outputs rows) := by
  intro target
  rw [← records_iff_path ok (h.edges ok), records_iff]
  constructor
  · intro mem
    obtain ⟨row, hr, final⟩ := List.mem_flatMap.mp mem
    obtain ⟨rfl, ht⟩ := (row_finals (q := target) ok row hr).mp final
    exact ⟨⟨row, hr, rfl⟩, ht⟩
  · rintro ⟨⟨row, hr, rfl⟩, ht⟩
    exact List.mem_flatMap.mpr ⟨row, hr, (row_finals ok row hr).mpr ⟨rfl, ht⟩⟩

theorem Certified.derives {std : Standard} {host : Exec.HostCompiler}
    (cert : Certified std host x rows) (ok : supports x s = true) :
    GroundRules.Derives x (outputs rows) :=
  (ready ok).derives cert.checked

/-- Every observable answer has the meaning required by T3 on this
    fragment. The finite run also rules out diagnostic answers. -/
theorem holds (k : Catalogue) {host : Exec.HostCompiler} {a : End}
    (valid : P1.Answerable x) (ok : supports x s = true)
    (observed : Answers (evaluator host) x a) : k.Holds x a := by
  obtain ⟨rs, runs, cert⟩ := run_complete k.standard host valid ok
  have answer : Answers (evaluator host) x (.finals (outputs rs)) :=
    ⟨budget x, Option.map_eq_some_iff.mpr ⟨report rs, runs _ (Nat.le_refl _), rfl⟩⟩
  rw [answer_unique observed answer]
  exact ⟨cert.writes, cert.finals⟩

/-- T4's set comparison for the explicit whole-pattern ground judgment.
    Agreement with an external catalogue's derivation is a separate issue. -/
theorem realizes_derivation (host : Exec.HostCompiler) {fs : List Pat}
    (valid : P1.Answerable x) (ok : supports x s = true)
    (derived : GroundRules.Derives x fs) :
    ∃ gs, Answers (evaluator host) x (.finals gs) ∧ SameSet gs fs := by
  obtain ⟨rs, ran, checked⟩ := run_exists host valid ok
  exact ⟨outputs rs, ⟨budget x, Option.map_eq_some_iff.mpr
    ⟨report rs, ran, rfl⟩⟩, ((ready ok).derives checked).unique derived⟩

theorem derivation_sound (std : Standard) {fs : List Pat}
    (valid : P1.Answerable x) (ok : supports x s = true)
    (derived : GroundRules.Derives x fs) : Writable x fs ∧ P2 std x fs := by
  obtain ⟨rows, _, cert⟩ := run_complete std defaultCompiler valid ok
  have same := derived.unique (cert.derives ok)
  exact ⟨fun t ht => cert.writes t ((same t).mp ht), cert.finals.of_same_set same⟩

end KoreLean.Exec.Ground

namespace KoreLean.Exec.Ground

variable {std : Standard} {x : Request} {s : KSort} {q : Pat} {rows : Certificate}
  {w : Frame} {ρ : Valuation w.M}

/-- A single realizing frame and path suffice to force discovery.
    Separation converts coverage of a value into coverage of its syntax. -/
theorem Ready.record_of_path (h : Ready x s) (ok : check (step x) x.start rows = true)
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    (target : tree x.signature s q = true) {a b : w.M.Val}
    (start : w.M.denotes ρ x.start a) (path : Path (w.M.step s) a b)
    (finish : w.M.denotes ρ q b) : records rows q = true := by
  have ran := replayed ok
  have exactRows : ∀ r ∈ rows, Exact w s ρ r :=
    fun r hr => by
      obtain ⟨mem, eq⟩ := step_result (ran r hr)
      cases r
      simp only at eq
      subst_vars
      exact h.row hw sorted mem
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_map] at ok
  obtain ⟨_, ⟨r, hr, rfl⟩, hz⟩ := cover_path exactRows
    (fun row hrow => (ok.2 row hrow).2) path x.start ok.1.2 start
  have source := h.source (step_result (ran r hr)).1
  exact records_iff.mpr ⟨r, hr, overlap (h.basis hw) s _ _ source target b hz finish⟩

/-- In the absence of a model the universal P4 statement is vacuous.
    Given P3, replay decides it for any checked constructor tree, whether
    or not that tree occurs as the right side of a rule. -/
theorem Ready.records_iff_p4 (h : Ready x s) (ok : check (step x) x.start rows = true)
    (existsModel : P3 std x) (target : tree x.signature s q = true) :
    records rows q = true ↔ P4 std x q := by
  refine ⟨h.reaches std ok, ?_⟩
  intro claim
  obtain ⟨M, c, u, extendsChoice, lawful⟩ := existsModel
  let v : Frame := ⟨std, x.signature, c, M, u⟩
  have hv : v.Realizes std x := ⟨rfl, rfl, extendsChoice, lawful⟩
  obtain ⟨a, _, initial⟩ := value (h.basis hv) s x.start h.start
  obtain ⟨η, sorted⟩ := valuation_exists hv.2.2.2.text.sorted KSort.var a
  have atStart := (initial KSort.var η a).mpr rfl
  obtain ⟨b, path, atEnd⟩ := claim v hv s h.sort η sorted a atStart
  exact h.record_of_path ok hv sorted target atStart path atEnd

/-- A finite graph membership check decides inclusion in a KORE μ pattern.
    A ground target ignores every valuation, so any set variable at this
    sort is fresh enough. -/
theorem Ready.records_iff_diamond (h : Ready x s) (ok : check (step x) x.start rows = true)
    (existsModel : P3 std x) (target : tree x.signature s q = true)
    (v : Var) (setVar : v.isSet = true) (ty : v.ty = s) :
    records rows q = true ↔
      ∀ f : Frame, f.Realizes std x → ∀ η : Valuation f.M, η.Sorted f.sig KSort.var →
        Included (f.M.denotes η x.start) (f.M.denotes η (Pat.diamond v q)) := by
  have eq : v.ty.subst KSort.var = s := (KSort.subst_id v.ty).trans ty
  have out : x.signature.result? x.start = some (v.ty.subst KSort.var) := by
    rw [eq, h.sort]
  refine (h.records_iff_p4 ok existsModel target).trans
    (P4.iff_diamond setVar out ?_ ?_)
  · intro f hf η _ region
    obtain ⟨b, _, single⟩ := value (h.basis hf) _ _ target
    funext y
    exact propext ((single KSort.var (η.putSet v region) y).trans
      (single KSort.var η y).symm)
  · intro f hf η _ a ha
    obtain ⟨b, hb, single⟩ := value (h.basis hf) _ _ h.start
    rw [eq, (single KSort.var η a).mp ha]
    exact hb

end KoreLean.Exec.Ground
