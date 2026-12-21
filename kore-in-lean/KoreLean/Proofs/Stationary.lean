import KoreLean.Proofs.Obligations
import KoreLean.Proofs.Local
import KoreLean.Proofs.Sweep.Expand
import KoreLean.Proofs.Answers

namespace KoreLean.Exec

open Guards

private theorem union_cons (M : Model) (ρ : Valuation M) (p : Pat) (ps : List Pat) (z : M.Val) :
    M.unionOf ρ (p :: ps) z ↔ M.denotes ρ p z ∨ M.unionOf ρ ps z := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases List.mem_cons.mp hq with rfl | mem
    · exact .inl h
    · exact .inr ⟨q, mem, h⟩
  · rintro (h | ⟨q, mem, h⟩)
    · exact ⟨p, .head _, h⟩
    · exact ⟨q, .tail _ mem, h⟩

theorem collectFinals_iff (M : Model) (ρ : Valuation M) (p : Pat) (ps : List Pat) (z : M.Val) :
    M.unionOf ρ (collectFinals p ps) z ↔ M.denotes ρ p z ∨ M.unionOf ρ ps z := by
  cases p with
  | bot s =>
    change M.unionOf ρ ps z ↔ False ∨ M.unionOf ρ ps z
    simp
  | bin op s a b =>
    cases op with
    | disj =>
      rw [collectFinals, collectFinals_iff M ρ a, collectFinals_iff M ρ b]
      exact (or_assoc (a := M.denotes ρ a z) (b := M.denotes ρ b z)
        (c := M.unionOf ρ ps z)).symm
    | _ => exact union_cons M ρ _ ps z
  | _ => exact union_cons M ρ _ ps z
termination_by structural p

variable {x : Request} {host : Builtin.Host} {std : Standard}

private theorem stationary_meaning {w : Frame} {s : KSort} {ρ : Valuation w.M}
    (valid : P1.Answerable x) (hw : w.Realizes std x)
    (out : x.signature.result? x.start = some s)
    (normal : Sweep.Normalizes (Context.make x host) w s ρ)
    {qs : List Pat} (hok : stationaryTerms? x host = .ok qs) (z : w.M.Val) :
    w.M.unionOf ρ qs z ↔ w.M.denotes ρ x.start z := by
  unfold stationaryTerms? at hok
  split at hok
  · cases hok
  next form =>
    have static : x.start.finalForm = true := by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using form
    split at hok
    next run =>
      simp only [Bool.and_eq_true] at run
      have free : x.start.freeVars = [] := List.isEmpty_iff.mp run.1
      have ok := valid.start_checked
      rw [← hw.2.1] at out ok
      cases hnorm : (Context.make x host).normalizeChecked x.start with
      | none => rw [hnorm] at hok; cases hok
      | some norm =>
        rw [hnorm] at hok
        cases hok
        have eqNorm : (Context.make x host).normalize x.start = norm := by
          rw [Context.normalize, hnorm]; rfl
        have same := (normal _ ⟨Checked.of_patternOK out ok, free⟩ static).2
        rw [eqNorm] at same
        split
        · rw [collectFinals_iff, same z]
          simp [Model.unionOf]
        · simp [Model.unionOf]
    · cases hok
      simp [Model.unionOf]

theorem stationary_sound (valid : P1.Answerable x) (hn : x.signature.rules = [])
    (normal : ∀ w : Frame, w.Realizes std x → ∀ s, x.signature.result? x.start = some s →
      ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
        Sweep.Normalizes (Context.make x host) w s ρ) :
    StepSound std x (stationaryStep x host) := by
  intro w hw s out ρ sorted p e he
  have empty : w.sig.rules = [] := by rw [hw.2.1, hn]
  have final (q : Pat) : Included (w.M.denotes ρ q) (w.Final s) :=
    fun z _ => Frame.no_rules_final empty s z
  left
  unfold stationaryStep at he
  split at he
  · cases he
  split at he
  next eq =>
    have same : p = x.start := eq_of_beq eq
    subst p
    cases hst : stationaryTerms? x host with
    | error _ => rw [hst] at he; cases he
    | ok qs =>
      rw [hst] at he
      cases he
      refine ⟨?_, (Exact.stationary hw.2.2.2 (final x.start)).image⟩
      intro z
      exact (stationary_meaning valid hw out (normal w hw s out ρ sorted) hst z).trans
        ⟨fun h => ⟨h, final x.start z h⟩, And.left⟩
  · cases he
    exact Exact.stationary hw.2.2.2 (final p)

def stationaryRow (x : Request) (host : Builtin.Host) : Row :=
  ⟨x.start, ⟨stationaryTerms x host, []⟩⟩

theorem stationary_search (x : Request) (host : Builtin.Host)
    (hf : x.start.finalForm = true) {qs : List Pat} (hst : stationaryTerms? x host = .ok qs) :
    explore (stationaryStep x host) x.start 2 = some (.ok [⟨x.start, ⟨qs, []⟩⟩]) := by
  let w : Work := {todo := [x.start]}
  let next := w.record x.start [] ⟨qs, []⟩
  have tick : advance (stationaryStep x host) w = .progress next := by
    simp [advance, w, stationaryStep, hf, hst, Except.map, next, Work.record]
  change search (stationaryStep x host) w 2 = _
  rw [search, tick] <;> rfl

theorem stationary_writable (host : Builtin.Host) (hv : P1.Answerable x)
    (hf : x.start.finalForm = true) {qs : List Pat} (hst : stationaryTerms? x host = .ok qs) :
    writable x qs = true := by
  have raw : writable x [x.start] = true := by
    apply (writable_iff _ _).mpr
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨hf, hv.start_checked, rfl⟩
  unfold stationaryTerms? at hst
  simp only [hf, Bool.not_true, Bool.false_eq_true, ite_false] at hst
  split at hst
  · cases hnorm : (Context.make x host).normalizeChecked x.start with
    | none => rw [hnorm] at hst; cases hst
    | some norm =>
      rw [hnorm] at hst
      cases hst
      split
      · assumption
      · exact raw
  · cases hst
    exact raw

theorem stationary_outputs (x : Request) (host : Builtin.Host) :
    outputs [stationaryRow x host] = stationaryTerms x host := by
  simp [outputs, stationaryRow]

/-- The answer and its replay have a uniform two-tick search budget even
    when equations leave residuals. This is independent of the extra cost
    of local reduction, which the search budget does not count. -/
theorem stationary_run (host : Exec.HostCompiler) (hv : P1.Answerable x)
    (hc : inconsistent? x.signature = none) (hr : refute? host x = none)
    (hn : x.signature.rules = [])
    (hf : x.start.finalForm = true) {qs : List Pat} (hst : stationaryTerms? x (host x) = .ok qs) :
    let r : Report := ⟨.finals qs, .graph [⟨x.start, ⟨qs, []⟩⟩]⟩
    run host x 2 = some r ∧ verify host x r = true := by
  let r : Report := ⟨.finals qs, .graph [⟨x.start, ⟨qs, []⟩⟩]⟩
  have prep : prepare x (host x) = .ok (stationaryStep x (host x)) := by simp [prepare, hn]
  have result : run host x 2 = some r := by
    simp only [run, (P1.refusal_none x).mpr hv, runValid, hc, hr, prep,
      stationary_search x (host x) hf hst, Option.map, summarize, outputs, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, stationary_writable (host x) hv hf hst, ite_true, r]
  obtain ⟨_, _, _, replay⟩ := graph_of_finals (fs := qs) result rfl
  exact ⟨result, replay⟩

theorem stationary_realizable (host : Exec.HostCompiler) (hv : P1.Answerable x)
    (hc : inconsistent? x.signature = none) (hr : refute? host x = none)
    (hn : x.signature.rules = [])
    (hf : x.start.finalForm = true) {qs : List Pat} (hst : stationaryTerms? x (host x) = .ok qs) :
    Realizable host x qs := by
  refine ⟨hv, hc, hr, stationaryStep x (host x), [⟨x.start, ⟨qs, []⟩⟩], by simp [prepare, hn],
    search_iff.mp ⟨2, stationary_search x (host x) hf hst⟩, ?_, ?_⟩
  · simpa [outputs] using stationary_writable (host x) hv hf hst
  · simp [outputs]; exact fun _ => Iff.rfl

theorem stationary_answer (host : Exec.HostCompiler) (hv : P1.Answerable x)
    (hc : inconsistent? x.signature = none) (hr : refute? host x = none)
    (hn : x.signature.rules = [])
    (hf : x.start.finalForm = true) {qs : List Pat} (hst : stationaryTerms? x (host x) = .ok qs) :
    Answers (evaluator host) x (.finals qs) := by
  refine ⟨2, ?_⟩
  rw [evaluator, (stationary_run host hv hc hr hn hf hst).1] <;> rfl

end KoreLean.Exec
