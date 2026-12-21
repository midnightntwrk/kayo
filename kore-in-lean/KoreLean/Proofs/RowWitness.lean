import KoreLean.Interpreter.RowWitness
import KoreLean.Proofs.Local
import KoreLean.Proofs.Ground.Exact
import KoreLean.Proofs.OutputSet
import KoreLean.Proofs.ValiditySpec

namespace KoreLean.Exec

variable {x : Request} {std : Standard} {w : Frame} {s : KSort} {ρ : Valuation w.M}

def SoundRows (w : Frame) (s : KSort) (ρ : Valuation w.M) (rows : Certificate) : Prop :=
  ∀ r ∈ rows, SoundRow w s ρ r

theorem sameMembers_iff {xs ys : List Pat} :
    sameMembers xs ys = true ↔ ∀ p, p ∈ xs ↔ p ∈ ys :=
  Agreement.setEq_iff

theorem sameMembers_union {xs ys : List Pat} (h : sameMembers xs ys = true)
    (M : Model) (η : Valuation M) : SameRegion (M.unionOf η xs) (M.unionOf η ys) :=
  Model.same_union η (sameMembers_iff.mp h)

theorem selectRows_sound {prior rows : Certificate} {ids : List Nat}
    (good : SoundRows w s ρ prior) (selected : selectRows prior ids = some rows) :
    SoundRows w s ρ rows := by
  unfold selectRows at selected
  induction ids generalizing rows with
  | nil =>
    have eq : [] = rows := Option.some.inj selected
    simp [SoundRows, ← eq]
  | cons i ids ih =>
    rw [List.mapM_cons] at selected
    obtain ⟨r, found, rest⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨rs, tail, result⟩ := Option.bind_eq_some_iff.mp rest
    have eq : r :: rs = rows := Option.some.inj result
    subst rows
    intro q hq
    rcases List.mem_cons.mp hq with rfl | mem
    · exact good _ (List.mem_of_getElem? found)
    · exact ih tail q mem

theorem graphShape_iff {root : Pat} {rows : Certificate} :
    graphShape root rows = true ↔
      discovered [root] rows = true ∧ Covered rows root ∧ SuccessorClosed rows := by
  simp only [graphShape, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_map, SuccessorClosed, Covered, and_assoc]

theorem checkGroundRow_sound (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    {r : Row} {rank : Option Int} (ok : checkGroundRow x s r rank = true) :
    Exact w s ρ r := by
  simp only [checkGroundRow, checkCandidates, Bool.and_eq_true, List.contains_iff_mem,
    beq_iff_eq] at ok
  obtain ⟨⟨supported, mem⟩, ⟨rfl, finals⟩, succs⟩ := ok
  have canonical := (Ground.ready supported).row hw sorted mem
  constructor
  · intro z
    exact (sameMembers_union finals w.M ρ z).trans (canonical.terminal z)
  · intro y
    refine Iff.trans (Model.same_union ρ ?_ y) (canonical.image y)
    intro p
    exact (sameMembers_iff.mp succs p).trans List.mem_eraseDups.symm

theorem checkStationaryRow_sound (hw : w.Realizes std x) {r : Row}
    (ok : checkStationaryRow x r = true) : Exact w s ρ r := by
  obtain ⟨p, fs, ss⟩ := r
  simp only [checkStationaryRow, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at ok
  obtain ⟨⟨noRules, rfl⟩, rfl⟩ := ok
  have empty : w.sig.rules = [] := by rw [hw.2.1, noRules]
  exact Exact.stationary hw.2.2.2 (fun z _ => Frame.no_rules_final empty s z)

theorem checkDischargedRow_sound {prior : Certificate} {r : Row} {ids : List Nat}
    (good : SoundRows w s ρ prior) (ok : checkDischargedRow prior r ids = true) :
    SoundRow w s ρ r := by
  unfold checkDischargedRow at ok
  cases chosen : selectRows prior ids with
  | none => simp [chosen] at ok
  | some sub =>
    simp only [chosen, Bool.and_eq_true, List.isEmpty_iff] at ok
    obtain ⟨⟨empty, shape⟩, finals⟩ := ok
    obtain ⟨disc, covered, closed⟩ := graphShape_iff.mp shape
    have subExact := graph_exact_of_discovered (selectRows_sound good chosen) disc covered closed
    exact .inr ⟨empty, fun z => (sameMembers_union finals w.M ρ z).trans (subExact z)⟩

theorem checkLocal_sound (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    {prior : Certificate} {entry : RowWitness} (good : SoundRows w s ρ prior)
    (ok : checkLocal x s prior entry = true) : SoundRow w s ρ entry.row := by
  obtain ⟨r, reason⟩ := entry
  cases reason with
  | ground rank => exact .inl (checkGroundRow_sound hw sorted (rank := rank) ok)
  | stationary => exact .inl (checkStationaryRow_sound hw ok)
  | discharged ids => exact checkDischargedRow_sound good (ids := ids) ok

theorem checkRowWitness_sound (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    {prior : Certificate} {entry : RowWitness} (good : SoundRows w s ρ prior)
    (ok : checkRowWitness x s prior entry = true) : SoundRow w s ρ entry.row :=
  checkLocal_sound hw sorted good ok

theorem checkStore_sound (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    {prior checked : Certificate} {entries : List RowWitness}
    (good : SoundRows w s ρ prior) (ok : checkStore x s prior entries = some checked) :
    SoundRows w s ρ checked := by
  unfold checkStore at ok
  induction entries generalizing prior with
  | nil =>
    rw [← Option.some.inj ok]
    exact good
  | cons entry rest ih =>
    rw [checkStoreWith] at ok
    split at ok
    next accepted =>
      refine ih ?_ ok
      intro r hr
      rcases List.mem_cons.mp hr with rfl | mem
      · exact checkLocal_sound hw sorted good accepted
      · exact good r mem
    next => contradiction

variable {c : WitnessGraph} {rows : Certificate}

theorem checkWitnessGraph_rows (std : Standard) (ok : checkWitnessGraph x c = some rows) :
    Writable x (outputs rows) ∧ graphShape x.start rows = true ∧
    ∀ w : Frame, w.Realizes std x →
    ∀ s, x.signature.result? x.start = some s →
    ∀ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var → SoundRows w s ρ rows := by
  unfold checkWitnessGraph at ok
  obtain ⟨t, sort, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨checked, store, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨selected, picked, result⟩ := Option.bind_eq_some_iff.mp rest
  split at result
  next guards =>
    obtain rfl := Option.some.inj result
    obtain ⟨shape, writes⟩ := Bool.and_eq_true_iff.mp guards
    refine ⟨(writable_iff _ _).mp writes, shape, ?_⟩
    intro w hw s hs ρ sorted
    obtain rfl := Option.some.inj (sort.symm.trans hs)
    have empty : SoundRows w t ρ [] := by simp [SoundRows]
    exact selectRows_sound (checkStore_sound hw sorted empty store) picked
  next => contradiction

theorem checkWitnessGraph_sound (ok : checkWitnessGraph x c = some rows) :
    Writable x (outputs rows) ∧ P2 std x (outputs rows) := by
  obtain ⟨writes, shape, localOK⟩ := checkWitnessGraph_rows std ok
  obtain ⟨disc, covered, closed⟩ := graphShape_iff.mp shape
  exact ⟨writes, fun w hw s hs ρ sorted =>
    graph_exact_of_discovered (localOK w hw s hs ρ sorted) disc covered closed⟩

theorem checkWitnessGraph_semantic (valid : P1.Answerable x)
    (ok : checkWitnessGraph x c = some rows) : SemanticGraph std x (outputs rows) rows := by
  obtain ⟨writes, shape, localOK⟩ := checkWitnessGraph_rows std ok
  obtain ⟨disc, covered, closed⟩ := graphShape_iff.mp shape
  exact ⟨valid, writes, rfl, disc, covered, closed, localOK⟩

theorem checked_witness (valid : P1.Answerable x) (ok : checkWitnessGraph x c = some rows) :
    P1.Spec.Admissible x ∧ Writable x (outputs rows) ∧ P2 std x (outputs rows) :=
  ⟨(P1.Spec.answerable_iff x).mp valid, checkWitnessGraph_sound ok⟩

end KoreLean.Exec
