import KoreLean.Interpreter
import KoreLean.Proofs.Certificate

namespace KoreLean.Exec

variable {host : Exec.HostCompiler} {x : Request}

theorem diagnostic_ne_refusal (e : End) (id : String) :
    (diagnostic e).answer ≠ .refused id := by
  cases e <;> simp [diagnostic]

theorem valid_ne_refusal (host : Exec.HostCompiler) (x : Request) (n : Nat) (id : String) :
    (runValid host x n).map Report.answer ≠ some (.refused id) := by
  intro h
  unfold runValid at h
  cases hinc : inconsistent? x.signature with
  | some f => simp [hinc] at h
  | none =>
    cases hf : refute? host x with
    | some found => simp [hinc, hf] at h
    | none =>
      cases hp : prepare x (host x) with
      | error e => simp [hinc, hf, hp, diagnostic_ne_refusal] at h
      | ok step =>
        rw [hinc] at h
        simp only [hf, hp] at h
        obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨res, _, rfl⟩ := Option.map_eq_some_iff.mp hr
        cases res with
        | error e => exact diagnostic_ne_refusal e id he
        | ok rows =>
          cases writes : writable x (outputs rows) <;>
            simp [summarize, writes, outputGap, diagnostic] at he

theorem refused_iff {id : String} :
    Answers (evaluator host) x (.refused id) ↔ P1.refusal x = some id := by
  constructor
  · rintro ⟨n, h⟩
    unfold evaluator run at h
    cases hf : P1.refusal x with
    | some other =>
      simp [hf] at h
      exact congrArg some h
    | none =>
      rw [hf] at h
      exact False.elim (valid_ne_refusal host x n id h)
  · intro h
    exact ⟨0, by simp [evaluator, run, h]⟩

theorem refuses_invalid (host : Exec.HostCompiler) (x : Request) :
    (∃ id, Answers (evaluator host) x (.refused id)) ↔ ¬ P1.Answerable x := by
  rw [← P1.refusal_none]
  simp only [refused_iff]
  cases P1.refusal x <;> simp

/-- Explicit bridge to the catalogue. The evaluator cannot manufacture an id. -/
theorem t1 (k : Catalogue) (host : Exec.HostCompiler)
    (agree : ∀ x, k.valid x ↔ P1.Answerable x)
    (reasons : ∀ x id, P1.refusal x = some id → k.reason x id) :
    Obligations.T1 k (evaluator host) := by
  intro x
  exact ⟨(refuses_invalid host x).trans (not_congr (agree x).symm),
    fun id h => reasons x id (refused_iff.mp h)⟩

def Stable {α : Type} (f : Nat → Option α) : Prop :=
  ∀ n k a, f n = some a → f (n + k) = some a

theorem Stable.map {α β : Type} {f : Nat → Option α} (h : Stable f) (g : α → β) :
    Stable (fun n => (f n).map g) := by
  intro n k b hb
  obtain ⟨a, ha, hga⟩ := Option.map_eq_some_iff.mp hb
  exact Option.map_eq_some_iff.mpr ⟨a, h n k a ha, hga⟩

theorem search_stable (step : Stepper) (w : Work) : Stable (search step w) := by
  intro n k a
  induction n generalizing w with
  | zero => simp [search]
  | succ n ih =>
    simp only [Nat.succ_add, search]
    cases advance step w with
    | halt _ => exact fun h => h
    | progress next => exact ih next

/-- The worklist semantics has no budget. Each constructor records one
    transition, including a visit which skips an already expanded source. -/
inductive Execution (step : Stepper) : Work → Except End Certificate → Prop where
  | halt {w a} : advance step w = .halt a → Execution step w a
  | progress {w next a} : advance step w = .progress next →
      Execution step next a → Execution step w a

theorem search_iff {step : Stepper} {w : Work} {a : Except End Certificate} :
    (∃ n, search step w n = some a) ↔ Execution step w a := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing w with
    | zero => simp [search] at hn
    | succ n ih =>
      cases ht : advance step w with
      | halt answer =>
        simp only [search, ht, Option.some.injEq] at hn
        subst answer
        exact .halt ht
      | progress next =>
        exact .progress ht (ih (w := next) (by simpa only [search, ht] using hn))
  · intro he
    induction he with
    | halt h => exact ⟨1, by simp only [search, h]⟩
    | progress h _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, by simp only [search, h, hn]⟩

theorem runValid_stable (host : Exec.HostCompiler) (x : Request) : Stable (runValid host x) := by
  unfold Stable
  intro n k a
  unfold runValid
  cases inconsistent? x.signature with
  | some _ => exact fun h => h
  | none =>
    cases refute? host x with
    | some _ => exact fun h => h
    | none =>
      cases prepare x (host x) with
      | error _ => exact fun h => h
      | ok step =>
        exact (search_stable step {todo := [x.start]}).map (summarize x) n k a

theorem run_stable (host : Exec.HostCompiler) (x : Request) : Stable (run host x) := by
  intro n k a
  unfold run
  cases P1.refusal x with
  | some _ => exact fun h => h
  | none => exact runValid_stable host x n k a

theorem evaluator_stable (host : Exec.HostCompiler) (x : Request) : Stable (evaluator host x) :=
  (run_stable host x).map Report.answer

theorem t2 (host : Exec.HostCompiler) : Obligations.T2 (evaluator host) := by
  intro x
  by_cases h : ∃ n a, evaluator host x n = some a
  · obtain ⟨n, a, ha⟩ := h
    right
    refine ⟨n, a, ?_⟩
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact evaluator_stable host x n k a ha
  · left
    intro n
    cases he : evaluator host x n with
    | none => rfl
    | some a => exact False.elim (h ⟨n, a, he⟩)

theorem answer_unique {a b : End} (ha : Answers (evaluator host) x a)
    (hb : Answers (evaluator host) x b) : a = b := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  have left := evaluator_stable host x n m a hn
  have right := evaluator_stable host x m n b hm
  rw [Nat.add_comm] at right
  exact Option.some.inj (left.symm.trans right)

end KoreLean.Exec

namespace KoreLean.Exec

def StepSound (std : Standard) (x : Request) (step : Stepper) : Prop :=
  ∀ w : Frame, w.Realizes std x →
  ∀ s, x.signature.result? x.start = some s →
  ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
  ∀ p e, step p = .ok e → SoundRow w s ρ ⟨p,e⟩

theorem replayRow_ok {step : Stepper} {r : Row} (h : replayRow step r = true) :
    step r.source = .ok r.result := by
  cases r with
  | mk p out =>
    cases out with
    | mk fs succs =>
      change step p = .ok (Expansion.mk fs succs)
      cases he : step p with
      | error err => simp [replayRow, he] at h
      | ok e =>
        simp only [replayRow, he, Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hf, hs⟩ := h
        subst fs
        subst succs
        rfl

theorem verified_finals {std : Standard} {host : Exec.HostCompiler} {x : Request}
    {fs : List Pat} {rows : Certificate}
    (sound : ∀ step, prepare x (host x) = .ok step → StepSound std x step)
    (ok : verify host x ⟨.finals fs, .graph rows⟩ = true) : P2 std x fs := by
  cases hv : P1.refusal x with
  | some id => simp [verify, hv] at ok
  | none =>
    cases hp : prepare x (host x) with
    | error e => simp [verify, hv, hp] at ok
    | ok step =>
      simp only [verify, hv, hp, Bool.and_eq_true, beq_iff_eq] at ok
      rw [ok.2.2]
      exact check_sound ok.2.1 fun w hw s hs ρ hρ r hr =>
        sound step hp w hw s hs ρ hρ r.source r.result (replayRow_ok hr)

/-- Existential evidence for every denoted element of a discovered pattern.
    A separate one-path claim for every starting element requires additional
    information when the start denotes more than one element. -/
def Reached (std : Standard) (x : Request) (target : Pat) : Prop :=
  ∀ w : Frame, w.Realizes std x →
  ∀ s, x.signature.result? x.start = some s →
  ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
  FromRoot w s ρ x.start target

def records (rows : Certificate) (target : Pat) : Bool :=
  (rows.map Row.source).contains target

theorem checked_reach {std : Standard} {x : Request} {step : Stepper}
    {rows : Certificate} {target : Pat} (sound : StepSound std x step)
    (ok : check step x.start rows = true) (ht : records rows target = true) :
    Reached std x target := by
  intro w hw s hs ρ hρ
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  unfold records at ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp ht)
  have exactRows : ∀ row ∈ rows, SoundRow w s ρ row := fun row hrow =>
    sound w hw s hs ρ hρ row.source row.result (replayRow_ok (ok.2 row hrow).1)
  have initial : ∀ p ∈ [x.start], FromRoot w s ρ x.start p := by
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact fun z hz => ⟨z, hz, .refl z⟩
  exact sources_reachable rows exactRows _ initial ok.1.1 r hr

theorem Reached.onePath {std : Standard} {x : Request} {target : Pat}
    (reach : Reached std x target)
    (values : ∀ w : Frame, w.Realizes std x →
      ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var →
      Inhabits (w.M.denotes ρ target) ∧
      ∀ a b, w.M.denotes ρ x.start a → w.M.denotes ρ x.start b → a = b) :
    P4 std x target := by
  intro w hw s hs ρ hρ a ha
  obtain ⟨⟨b, hb⟩, unique⟩ := values w hw ρ hρ
  obtain ⟨c, hc, path⟩ := reach w hw s hs ρ hρ b hb
  have e := unique c a hc ha
  exact ⟨b, e ▸ path, hb⟩

end KoreLean.Exec

namespace KoreLean.Exec

def Located (w : Work) (p : Pat) : Prop := p ∈ w.todo ∨ Covered w.log p

/-- The certificate is stored in reverse order. The history condition is
    phrased with an arbitrary continuation to make extension a local proof. -/
structure Invariant (step : Stepper) (root : Pat) (w : Work) (known : List Pat) : Prop where
  history : ∀ tail, discovered known tail = true →
    discovered [root] (w.log.reverse ++ tail) = true
  pending : ∀ p ∈ w.todo, p ∈ known
  cache : ∀ key, ∀ p ∈ w.seen.getD key [], Covered w.log p
  initial : Located w root
  rows : ∀ r ∈ w.log, replayRow step r = true ∧
    ∀ p ∈ r.result.successors, Located w p

namespace Invariant

variable {step : Stepper} {root : Pat} {w : Work} {known : List Pat}

theorem start (step : Stepper) (root : Pat) :
    Invariant step root {todo := [root]} [root] := by
  constructor
  · exact fun _ h => h
  · exact fun _ h => h
  · intro key p hp
    change p ∈ (∅ : Std.HashMap UInt64 (List Pat)).getD key [] at hp
    rw [Std.HashMap.getD_empty] at hp
    exact False.elim (List.not_mem_nil hp)
  · exact .inl (.head _)
  · intro r hr
    exact False.elim (List.not_mem_nil hr)

theorem skipSeen (inv : Invariant step root w known) {p : Pat} {ps : List Pat}
    (todo : w.todo = p :: ps) (hit : Covered w.log p) :
    Invariant step root {w with todo := ps} known := by
  have keep : ∀ q, Located w q → Located {w with todo := ps} q := by
    rintro q (hq | hq)
    · rw [todo, List.mem_cons] at hq
      cases hq with
      | inl he => subst q; exact .inr hit
      | inr ht => exact .inl ht
    · exact .inr hq
  refine ⟨inv.history, ?_, inv.cache, keep _ inv.initial, ?_⟩
  · intro q hq
    exact inv.pending q (by rw [todo]; exact .tail _ hq)
  · intro r hr
    have h := inv.rows r hr
    exact ⟨h.1, fun q hq => keep q (h.2 q hq)⟩

theorem record (inv : Invariant step root w known) {p : Pat} {ps : List Pat} {e : Expansion}
    (todo : w.todo = p :: ps) (ran : step p = .ok e) :
    Invariant step root (w.record p ps e) (e.successors ++ known) := by
  let row := Row.mk p e
  have now : Covered (row :: w.log) p := ⟨row, .head _, rfl⟩
  have old : ∀ q, Covered w.log q → Covered (row :: w.log) q := by
    rintro q ⟨r, hr, eq⟩
    exact ⟨r, .tail _ hr, eq⟩
  have keep : ∀ q, Located w q → Located (w.record p ps e) q := by
    rintro q (hq | hq)
    · rw [todo, List.mem_cons] at hq
      cases hq with
      | inl he => subst q; exact .inr now
      | inr ht => exact .inl (List.mem_append_right _ ht)
    · exact .inr (old _ hq)
  constructor
  · intro tail ht
    change discovered [root] ((row :: w.log).reverse ++ tail) = true
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    apply inv.history
    rw [discovered, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨inv.pending p (by rw [todo]; exact .head _), ht⟩
  · intro q hq
    change q ∈ e.successors ++ ps at hq
    cases List.mem_append.mp hq with
    | inl h => exact List.mem_append_left _ h
    | inr h => exact List.mem_append_right _ (inv.pending q (by rw [todo]; exact .tail _ h))
  · intro key q hq
    simp only [Work.record, Std.HashMap.getD_insert] at hq
    by_cases he : (fingerprint p == key) = true
    · rw [ite_eq_left he, List.mem_cons] at hq
      cases hq with
      | inl h => subst q; exact now
      | inr h => exact old q (inv.cache _ q h)
    · rw [ite_eq_right he] at hq
      exact old q (inv.cache _ q hq)
  · exact keep _ inv.initial
  · intro r hr
    change r ∈ row :: w.log at hr
    cases List.mem_cons.mp hr with
    | inl he =>
      subst r
      exact ⟨by simp [row, replayRow, ran], fun _ h => .inl (List.mem_append_left _ h)⟩
    | inr h =>
      have hr' := inv.rows r h
      exact ⟨hr'.1, fun q hq => keep _ (hr'.2 q hq)⟩

theorem finished (inv : Invariant step root w known) (done : w.todo = []) :
    check step root w.log.reverse = true := by
  have covered : ∀ p, Located w p → Covered w.log.reverse p := by
    rintro p (hp | ⟨r, hr, he⟩)
    · rw [done] at hp
      exact False.elim (List.not_mem_nil hp)
    · exact ⟨r, List.mem_reverse.mpr hr, he⟩
  have disc := inv.history [] rfl
  rw [List.append_nil] at disc
  simp only [check, Bool.and_eq_true, List.contains_iff_mem, List.mem_map, List.all_eq_true]
  refine ⟨⟨disc, covered root inv.initial⟩, ?_⟩
  intro r hr
  have h := inv.rows r (List.mem_reverse.mp hr)
  exact ⟨h.1, fun p hp => covered p (h.2 p hp)⟩

theorem progress (inv : Invariant step root w known) {next : Work}
    (ht : advance step w = .progress next) : ∃ ks, Invariant step root next ks := by
  cases todo : w.todo with
  | nil => simp [advance, todo] at ht
  | cons p ps =>
    by_cases hit : (w.seen.getD (fingerprint p) []).contains p = true
    · simp only [advance, todo, ite_eq_left hit, Tick.progress.injEq] at ht
      subst next
      exact ⟨known, inv.skipSeen todo (inv.cache _ _ (List.contains_iff_mem.mp hit))⟩
    · cases ran : step p with
      | error e => simp only [advance, todo, ite_eq_right hit, ran, reduceCtorEq] at ht
      | ok e =>
        simp only [advance, todo, ite_eq_right hit, ran, Tick.progress.injEq] at ht
        subst next
        exact ⟨_, inv.record todo ran⟩

theorem halt (inv : Invariant step root w known) {rows : Certificate}
    (ht : advance step w = .halt (.ok rows)) : check step root rows = true := by
  cases todo : w.todo with
  | nil =>
    simp [advance, todo] at ht
    subst rows
    exact inv.finished todo
  | cons p ps =>
    by_cases hit : (w.seen.getD (fingerprint p) []).contains p = true
    · simp only [advance, todo, ite_eq_left hit, reduceCtorEq] at ht
    · cases ran : step p <;> simp only [advance, todo, ite_eq_right hit, ran, reduceCtorEq, Tick.halt.injEq] at ht

end Invariant

theorem execution_replays {step : Stepper} {w : Work} {result : Except End Certificate}
    (run : Execution step w result) (root : Pat) (known : List Pat)
    (inv : Invariant step root w known) :
    ∀ rows, result = .ok rows → check step root rows = true := by
  induction run generalizing known with
  | halt ht =>
    rintro rows rfl
    exact inv.halt ht
  | progress ht _ ih =>
    obtain ⟨ks, next⟩ := inv.progress ht
    exact ih ks next

theorem search_replays (step : Stepper) (root : Pat) (rows : Certificate)
    (run : Execution step {todo := [root]} (.ok rows)) : check step root rows = true :=
  execution_replays run root [root] (Invariant.start step root) rows rfl

end KoreLean.Exec

namespace KoreLean.Exec

variable {host : Exec.HostCompiler} {x : Request} {fs : List Pat}

theorem diagnostic_ne_finals (e : End) (ps : List Pat) :
    (diagnostic e).answer ≠ .finals ps := by
  cases e <;> simp [diagnostic]

/-- A finals observation always has a concrete graph. Preserve the exact
    report and budget so a caller can replay it without rerunning search. -/
theorem graph_of_finals {n : Nat} {r : Report}
    (ran : run host x n = some r) (answer : r.answer = .finals fs) :
    ∃ rows, r = ⟨.finals fs, .graph rows⟩ ∧ Writable x fs ∧ verify host x r = true := by
  unfold run at ran
  cases hv : P1.refusal x with
  | some id =>
    simp only [hv, Option.some.injEq] at ran
    subst r
    cases answer
  | none =>
    simp only [hv, runValid] at ran
    cases hc : inconsistent? x.signature with
    | some f =>
      simp only [hc, Option.some.injEq] at ran
      subst r
      cases answer
    | none =>
      cases hr : refute? host x with
      | some found =>
        simp only [hc, hr, Option.some.injEq] at ran
        subst r
        cases answer
      | none =>
        cases hp : prepare x (host x) with
        | error e =>
          simp only [hc, hr, hp, Option.some.injEq] at ran
          subst r
          exact False.elim (diagnostic_ne_finals e fs answer)
        | ok step =>
          simp only [hc, hr, hp] at ran
          obtain ⟨out, searched, rfl⟩ := Option.map_eq_some_iff.mp ran
          cases out with
          | error e => exact False.elim (diagnostic_ne_finals e fs answer)
          | ok rows =>
            cases writes : writable x (outputs rows) with
            | false =>
              simp [summarize, writes, outputGap, diagnostic] at answer
            | true =>
              simp only [summarize, writes, ite_true, End.finals.injEq] at answer
              subst fs
              have execution : Execution step {todo := [x.start]} (.ok rows) :=
                search_iff.mp ⟨n, searched⟩
              have replay := search_replays step x.start rows execution
              refine ⟨rows, ?_, (writable_iff _ _).mp writes, ?_⟩
              · simp [summarize, writes]
              · simp [summarize, writes, verify, hv, hp, replay]

/-- A consumer of a successful finals run needs no assumptions about the
    catalogue of diagnostic identifiers, or the termination of other runs. -/
theorem finals_sound {std : Standard}
    (sound : ∀ step, prepare x (host x) = .ok step → StepSound std x step)
    (h : Answers (evaluator host) x (.finals fs)) : Writable x fs ∧ P2 std x fs := by
  obtain ⟨n, hn⟩ := h
  unfold evaluator at hn
  obtain ⟨r, ran, answer⟩ := Option.map_eq_some_iff.mp hn
  obtain ⟨rows, eq, writes, verified⟩ := graph_of_finals ran answer
  rw [eq] at verified
  exact ⟨writes, verified_finals sound verified⟩

/-- A checked inconsistency only needs the detected contradiction. The
    catalogue's attribution of the diagnostic is a separate question. -/
theorem verified_no_model {std : Standard} {ids : Reasons} {f : Formula}
    (ok : verify host x ⟨.noModel ids, .contradiction f⟩ = true) : ¬ P3 std x := by
  cases hv : P1.refusal x with
  | some id => simp [verify, hv] at ok
  | none =>
    cases hc : inconsistent? x.signature with
    | none => simp [verify, hv, hc] at ok
    | some g => exact inconsistent_sound hc

end KoreLean.Exec
