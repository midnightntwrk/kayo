import KoreLean.Proofs.Parser.Refusal

namespace KoreLean.Parser.Surface

namespace PartialSort

/-- A comparison succeeds if the annotation is already known and equal
    or if no sort was determined by the written syntax. -/
def Compatible (x : PartialSort) (s : KSort) : Prop := x = .unknown ∨ x = .known s

theorem fits_iff (x : PartialSort) (s : KSort) : x.fits s = true ↔ Compatible x s := by
  cases x <;> simp [Compatible, fits]

theorem pair_iff (a b s : KSort) (x y : PartialSort) :
    (pair a b s x y).possible = true ↔ Compatible x a ∧ Compatible y b := by
  rw [← fits_iff, ← fits_iff, ← Bool.and_eq_true]
  unfold pair require
  cases (x.fits a && y.fits b) <;> rfl

theorem singleton (left : Bool) (a b s : KSort) (x : PartialSort) :
    associative left [a,b] s [x] = x := by
  cases left <;> rfl

theorem binary (left : Bool) (a b s : KSort) (x y : PartialSort) :
    associative left [a,b] s [x,y] = pair a b s x y := by
  cases left <;> rfl

theorem triple (a b s : KSort) (x y z : PartialSort) :
    associative true [a,b] s [x,y,z] = pair a b s (pair a b s x y) z ∧
    associative false [a,b] s [x,y,z] = pair a b s x (pair a b s y z) :=
  ⟨rfl, rfl⟩

/-- No choice of sort or unit is made at a nonbinary head. Even a
    zero-operand use stays unknown unless another condition fails. -/
theorem nonbinary (left : Bool) {ts : List KSort} (arity : ts.length ≠ 2)
    (s : KSort) (xs : List PartialSort) :
    associative left ts s xs = if xs.all possible then .unknown else .invalid := by
  cases ts with
  | nil => rfl
  | cons a tail =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | nil => exact False.elim (arity rfl)
      | cons _ _ => rfl

theorem nonbinary_iff (left : Bool) {ts : List KSort} (arity : ts.length ≠ 2)
    (s : KSort) (xs : List PartialSort) :
    associative left ts s xs = .unknown ↔ ∀ x ∈ xs, x.possible = true := by
  rw [nonbinary left arity, ← List.all_eq_true]
  cases xs.all possible <;> simp

end PartialSort

theorem checkDefinition_silent_head {d : Definition} (ok : checkDefinition d = some silent) :
    ∃ u ∈ uses d, binary u.sig u.chain = false := by
  obtain ⟨missing, passed⟩ := (checkDefinition_silent_iff d).mp ok
  have failed := Bool.eq_false_iff.mpr (fun good => missing ((supported_all d).mp good))
  obtain ⟨u, mem, bad⟩ := List.all_eq_false.mp failed
  simp only [P1.Passes, definitionChecks, List.forall_mem_cons] at passed
  obtain ⟨_, _, _, _, _, folds, instances, _⟩ := passed
  refine ⟨u, mem, Bool.eq_false_iff.mpr fun bin => bad ((supported_iff u).mpr ?_)⟩
  exact (validChain_iff _ _ _).mpr ⟨bin, List.all_eq_true.mp folds u mem,
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp instances).1 u mem⟩

theorem checkStart_silent_iff (sig : Signature) (p : Pat) :
    checkStart sig p = some silent ↔
    (∀ c ∈ chains p, hasFold sig c = true ∧ instanceOK sig [] c = true) ∧
    (∃ c ∈ chains p, binary sig c = false) ∧ PartialSort.startOK sig p = true := by
  have heads : (chains p).all (fun c => hasFold sig c && instanceOK sig [] c) = true ↔
      ∀ c ∈ chains p, hasFold sig c = true ∧ instanceOK sig [] c = true := by
    simp only [List.all_eq_true, Bool.and_eq_true]
  have unknown : (chains p).all (binary sig) = false ↔
      ∃ c ∈ chains p, binary sig c = false := by
    simp only [List.all_eq_false, Bool.not_eq_true]
  rw [← heads, ← unknown]
  simp only [checkStart]
  cases (chains p).all (fun c => hasFold sig c && instanceOK sig [] c) <;>
    cases (chains p).all (binary sig) <;> cases PartialSort.startOK sig p <;> simp [silent]

end KoreLean.Parser.Surface
