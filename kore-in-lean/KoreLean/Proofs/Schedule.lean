import KoreLean.Interpreter.Schedule
import KoreLean.Proofs.Priority
import KoreLean.Proofs.SortIdentity

namespace KoreLean.Exec.Schedule

variable {rs : Readings} {w : Frame} {s : KSort} {rows : List Ranked}

theorem sorted (xs : List Ranked) :
    (xs.mergeSort before).Pairwise (fun a b => a.rank ≤ b.rank) := by
  have trans : ∀ a b c, before a b → before b c → before a c := by
    simp only [before, decide_eq_true_eq]
    exact fun _ _ _ => Int.le_trans
  have total : ∀ a b, (before a b || before b a) = true := by
    simp only [before, Bool.or_eq_true, decide_eq_true_eq]
    exact fun a b => Int.le_total a.rank b.rank
  have h := List.pairwise_mergeSort trans total xs
  change (xs.mergeSort before).Pairwise (fun a b => before a b = true) at h
  simpa only [before, decide_eq_true_eq] using h

structure Eligible (sig : Signature) (s : KSort) (r : Schemas.Instance) : Prop where
  built : ∃ xs i, Schemas.compile sig s = some xs ∧ i ∈ xs ∧ Schemas.Fills i r
  sort : r.sort = s
  static : r.lhs.finalForm = true ∧ r.rhs.finalForm = true
  variables : ∀ v ∈ r.freeVars, v.isSet ≠ true

theorem issue_clear {xs : List Schemas.Instance} (ok : issue rs xs = none) :
    (∀ r ∈ xs, r.lhs.finalForm = true ∧ r.rhs.finalForm = true) ∧
    (∀ r ∈ xs, ∀ v ∈ r.freeVars, v.isSet ≠ true) := by
  unfold issue at ok
  split at ok
  · contradiction
  next bad =>
    split at ok
    · contradiction
    next set =>
      refine ⟨?_, ?_⟩
      · have checks := List.any_eq_false.mp (Bool.eq_false_iff.mpr bad)
        intro r hr
        simpa only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] using checks r hr
      · have checks := List.any_eq_false.mp (Bool.eq_false_iff.mpr set)
        exact fun r hr => List.any_eq_false.mp (Bool.eq_false_iff.mpr (checks r hr))

theorem number_eq (extendsChoice : ExtendsReadings w.choice rs) {r : Schemas.Instance}
    (known : (number rs r.source).isSome = true) : (rank rs r).rank = w.priority r.source := by
  cases he : number rs r.source with
  | none => simp [he] at known
  | some n =>
    have eq := (Priority.of_extends extendsChoice).resolve_same .rewrite r.source.attrs he
    simp only [rank, he, Frame.priority, eq, Option.getD_some]

/-- The executable and semantic labels can differ by a common translation.
    In a one-rule family, a shift suffices even for a completely unstated
    priority. Every strict comparison and every tie is preserved. -/
theorem offset (extendsChoice : ExtendsReadings w.choice rs) {xs : List Schemas.Instance}
    (ranks : xs.length ≤ 1 ∨ ∀ r ∈ xs, (number rs r.source).isSome = true) :
    ∃ k : Int, ∀ i ∈ (xs.map (rank rs)).mergeSort before,
      w.priority i.rule = i.rank + k := by
  simp only [List.mem_mergeSort, List.forall_mem_map]
  rcases ranks with small | known
  · cases xs with
    | nil => exact ⟨0, by simp⟩
    | cons a rest =>
      cases rest with
      | nil =>
        refine ⟨w.priority a.source - (rank rs a).rank, ?_⟩
        intro r hr
        have same := List.mem_singleton.mp hr
        subst r
        change w.priority a.source = (rank rs a).rank + _
        omega
      | cons b bs => simp at small
  · exact ⟨0, fun r hr => by rw [Int.add_zero, number_eq (r := r) extendsChoice (known r hr)] <;> rfl⟩

structure Indexed (w : Frame) (s : KSort) (rows : List Ranked) : Prop where
  source : ∀ i ∈ rows, i.rule ∈ w.sig.rules ∧ Eligible w.sig s i.row
  complete : ∀ r z, w.Applies s r z → ∃ i ∈ rows, i.rule = r

structure Correct (w : Frame) (s : KSort) (rows : List Ranked) : Prop extends Indexed w s rows where
  ordered : rows.Pairwise (fun a b => a.rank ≤ b.rank)
  labels : ∃ k : Int, ∀ i ∈ rows, w.priority i.rule = i.rank + k

theorem indexed
    (ok : schedule w.sig s rs = .ok rows) : Indexed w s rows := by
  unfold schedule at ok
  cases built : Schemas.compile w.sig s with
  | none => simp [built] at ok
  | some xs =>
    cases check : issue rs (xs.map (Schemas.settle rs)) with
    | some e => simp [built, check] at ok
    | none =>
      simp only [built, check, Except.ok.injEq] at ok
      subst rows
      obtain ⟨static, vars⟩ := issue_clear check
      refine ⟨?_, ?_⟩
      · intro i hi
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hi)
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
        have fills := Schemas.settle_fills rs b
        obtain ⟨source, ty, _⟩ := Schemas.compiled_row built hb
        refine ⟨?_, ⟨xs, b, built, hb, fills⟩, fills.sort.trans ty, static _ hr, vars _ hr⟩
        change (Schemas.settle rs b).source ∈ w.sig.rules
        rw [fills.source]
        exact source
      · rintro r z ⟨σ, η, ⟨mem, valid, ty, _, _⟩, _⟩
        have found := Schemas.compiled_mem built mem valid ty
        exact ⟨rank rs (Schemas.settle rs (Schemas.materialize s r)),
          List.mem_mergeSort.mpr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, found, rfl⟩, rfl⟩),
          (Schemas.settle_fills rs _).source⟩

theorem correct (extendsChoice : ExtendsReadings w.choice rs)
    (ok : schedule w.sig s rs = .ok rows) (ranks : comparable rs rows = true) :
    Correct w s rows := by
  have data := indexed ok
  unfold schedule at ok
  split at ok
  · contradiction
  next xs _ =>
    simp only at ok
    split at ok
    · contradiction
    next =>
      cases ok
      refine ⟨data, sorted _, offset extendsChoice ?_⟩
      simpa only [comparable, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.length_mergeSort, List.length_map, List.mem_mergeSort, List.forall_mem_map,
        Ranked.rule, rank] using ranks

end KoreLean.Exec.Schedule
