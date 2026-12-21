import KoreLean.Proofs.OutputSet
import KoreLean.Proofs.Backend
import KoreLean.Proofs.Source
import KoreLean.Bridge.Execution

namespace KoreLean.Backend

open Exec

variable {b : Backend} {x : Request} {std : Standard} {fs : List Pat}
  {rows : Certificate} {target : Pat}

/-- Replay is sufficient. The producer need not be the Lean search. -/
structure ValidGraph (b : Backend) (x : Request) (fs : List Pat) (rows : Certificate) : Prop where
  input : P1.Answerable x
  writes : Writable x fs
  outputs : fs = Exec.outputs rows
  checked : ∃ step, prepare x (b.host x) = .ok step ∧ check step x.start rows = true

theorem ValidGraph.semantic (g : ValidGraph b x fs rows)
    (sound : ∀ step, prepare x (b.host x) = .ok step → StepSound std x step) :
    SemanticGraph std x fs rows := by
  obtain ⟨step, prepared, ok⟩ := g.checked
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_map] at ok
  refine ⟨g.input, g.writes, g.outputs, ok.1.1, ok.1.2, fun r hr => (ok.2 r hr).2, ?_⟩
  intro w hw s hs ρ sorted r hr
  exact sound step prepared w hw s hs ρ sorted r.source r.result (replayRow_ok (ok.2 r hr).1)

theorem validGraph (ok : verify b.host x ⟨.finals fs, .graph rows⟩ = true) :
    ValidGraph b x fs rows := by
  cases v : P1.refusal x with
  | some id => simp [verify, v] at ok
  | none =>
    cases p : prepare x (b.host x) with
    | error e => simp [verify, v, p] at ok
    | ok f =>
      simp only [verify, v, p, Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨(P1.refusal_none _).mp v, (writable_iff _ _).mp ok.1, ok.2.2, f, p, ok.2.1⟩

theorem Sound.graph (h : b.Sound) (laws : b.Supports std)
    (ok : verify b.host x ⟨.finals fs, .graph rows⟩ = true) :
    P1.Spec.Admissible x ∧ Writable x fs ∧ P2 std x fs := by
  have g := validGraph ok
  exact ⟨(P1.Spec.answerable_iff _).mp g.input, g.writes,
    (g.semantic (h.prepared laws g.input)).p2⟩

theorem Sound.reached (h : b.Sound) (laws : b.Supports std)
    (ok : verify b.host x ⟨.finals fs, .graph rows⟩ = true)
    (seen : records rows target = true) : Reached std x target := by
  have g := validGraph ok
  obtain ⟨f, hp, hc⟩ := g.checked
  exact checked_reach (h.prepared laws g.input f hp) hc seen

/-- Discharge the extra inhabitation and start uniqueness requirements
    of P4 by the very same whole-text checks used for specialization. -/
theorem Sound.onePath (h : b.Sound) (laws : b.Supports std)
    (ok : verify b.host x ⟨.finals fs, .graph rows⟩ = true)
    (seen : records rows target = true)
    (nodes : target.every (P1.nodeOK x.signature []) = true)
    (live : (Context.make x (b.host x)).inhabited target = true)
    (one : (Context.make x (b.host x)).atMostOne x.start = true) : P4 std x target := by
  have valid := (validGraph ok).input
  apply (h.reached laws ok seen).onePath
  intro w hw ρ hρ
  have basis := h.basis laws valid w hw
  have start := valid.start_checked
  simp only [P1.patternOK, Bool.and_eq_true] at start
  rw [hw.2.1] at hρ
  exact ⟨basis.inhabited ρ hρ _ nodes live, (basis.one ρ hρ).one x.start start.1.2 one⟩

theorem Sound.finals (h : b.Sound) (laws : b.Supports std)
    (seen : Answers b.evaluate x (.finals fs)) :
    P1.Spec.Admissible x ∧ Writable x fs ∧ P2 std x fs := by
  obtain ⟨n, hn⟩ := seen
  change (run b.host x n).map Report.answer = some (.finals fs) at hn
  obtain ⟨report, hit, answer⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨cert, eq, _, verified⟩ := graph_of_finals hit answer
  rw [eq] at verified
  exact h.graph laws verified

/-- An independent derivation may enumerate finals in another order or
    repeat a pattern. Both writability and exactness survive this change. -/
theorem Sound.finals_of_same_set {gs : List Pat} (h : b.Sound) (laws : b.Supports std)
    (seen : Answers b.evaluate x (.finals gs)) (same : SameSet gs fs) :
    Writable x fs ∧ P2 std x fs := by
  obtain ⟨_, writes, model⟩ := h.finals laws seen
  exact ⟨fun p hp => writes p ((same p).mpr hp),
    model.of_same_set (fun p => (same p).symm)⟩

/-- A successful observation from characters entails a unique normalized
    request with P1, the written side conditions and a replayable proof
    of the full set equality in every realizing frame. -/
theorem Sound.source (h : b.Sound) (laws : b.Supports std)
    {text root start : String} {rs : Readings} {budget : Nat} {report : Report}
    (ran : b.runSource text root start rs budget = .ok (some report))
    (answer : report.answer = .finals fs) :
    ∃ y cert, Parser.SourceRequest text root start rs y ∧ Parser.Surface.Checked text start y ∧
      report = ⟨.finals fs, .graph cert⟩ ∧ b.verifySource text root start rs report = true ∧
      P1.Spec.Admissible y ∧ Writable y fs ∧ P2 std y fs := by
  unfold Backend.runSource runSourceWith at ran
  cases parsed : Parser.surfaceRequest text root start rs with
  | error msg => simp [parsed] at ran
  | ok res =>
    cases res with
    | unsupported msg => simp [parsed] at ran
    | refused id =>
      simp only [parsed, Except.ok.injEq, Option.some.injEq] at ran
      subst report
      cases answer
    | accepted y =>
      obtain ⟨grammar, valid, written⟩ := Parser.surfaceRequest_source parsed
      simp only [parsed, Except.ok.injEq] at ran
      have hit : run b.host y budget = some report := by
        rw [run, (P1.refusal_none _).mpr valid]
        exact ran
      obtain ⟨cert, eq, _, verified⟩ := graph_of_finals hit answer
      refine ⟨y, cert, grammar, written, eq, ?_, ?_⟩
      · rw [Backend.verifySource, verifySourceWith, parsed]
        exact verified
      · rw [eq] at verified
        exact h.graph laws verified

end KoreLean.Backend

namespace KoreLean.Bridge.Presentation

theorem safe_outputs_of_run {α : Type} {d : Presentation α} {std : Standard} {b : Backend}
    {x : Request} {a : α} {fs : List Pat} {w : Frame} {ρ : Valuation w.M}
    {I : α → Prop} {safe : Region w.M.Val}
    (h : b.Sound) (laws : b.Supports std) (run : Answers b.evaluate x (.finals fs))
    (start : x.start = d.encode a) (typed : x.signature.result? x.start = some d.ty)
    (hw : w.Realizes std x) (hρ : ρ.Sorted w.sig KSort.var)
    (cover : d.Covers w ρ) (pres : Preserved d.step I) (init : I a)
    (read : ∀ c y, d.Represents w ρ c y → I c → safe y) :
    Included (w.M.unionOf ρ fs) safe :=
  safe_outputs start typed (h.finals laws run).2.2 hw hρ cover pres init read

end KoreLean.Bridge.Presentation
