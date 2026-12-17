import KoreLean.Proofs.Mixed.Representations
import KoreLean.Proofs.Boolean.Operations

namespace KoreLean.MixedModel

open Builtin

variable {sig : Signature} {other : Other} {R : Steps}

private theorem graph_iff {b : Bool} {P : Bool → Prop} (graph : ∀ v, b = v ↔ P v) (z : Int) :
    bit b = z ↔ ∃ v, P v ∧ bit v = z := by
  constructor
  · exact fun eq => ⟨b,(graph b).mp rfl,eq⟩
  · rintro ⟨v,p,eq⟩
    rw [(graph v).mpr p]
    exact eq

private theorem reflects (p : Prop) [Decidable p] (v : Bool) :
    decide p = v ↔ (v = true ↔ p) := by
  by_cases h : p <;> cases v <;> simp [h]

private theorem predicate (a : Declarations sig) (op : BinarySpec integers integers booleans)
    (test : Int → Int → Bool) (value : ∀ x y, evaluate op.key [x,y] = bit (test x y))
    (graph : ∀ x y v, test x y = v ↔ op.graph x y v) : op.Law sig (algebra other sig R) := by
  intro d f decl attr s t _ first second result left right out x y z
  rw [int_canonical first left,int_canonical second right,bool_canonical result out]
  change call other sig f.head [x,y] = z ↔ ∃ v : Bool, op.graph x y v ∧ bit v = z
  rw [declared a decl attr (value x y) (bit_sorted result _)]
  exact graph_iff (graph x y) z

theorem comparisons (a : Declarations sig) :
    ∀ op ∈ intPredicates, op.Law sig (algebra other sig R) := by
  intro op mem
  simp only [intPredicates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact predicate a _ (fun x y => decide (x = y)) (fun _ _ => rfl) (fun x y => reflects (x = y))
  · exact predicate a _ (fun x y => decide (x ≠ y)) (fun _ _ => rfl) (fun x y => reflects (x ≠ y))
  · exact predicate a _ (fun x y => decide (x < y)) (fun _ _ => rfl) (fun x y => reflects (x < y))
  · exact predicate a _ (fun x y => decide (x ≤ y)) (fun _ _ => rfl) (fun x y => reflects (x ≤ y))
  · exact predicate a _ (fun x y => decide (x > y)) (fun _ _ => rfl) (fun x y => reflects (x > y))
  · exact predicate a _ (fun x y => decide (x ≥ y)) (fun _ _ => rfl) (fun x y => reflects (x ≥ y))

private theorem boolean_value (op : BinarySpec booleans booleans booleans)
    (mem : op ∈ boolOperations) (x y : Bool) : evaluate op.key [bit x,bit y] =
      bit (BooleanModel.evaluate (some op.key) [x,y]) := by
  simp only [boolOperations,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases x <;> cases y <;> rfl

theorem logical (a : Declarations sig) :
    ∀ op ∈ boolOperations, op.Law sig (algebra other sig R) := by
  intro op mem d f decl attr s t _ first second result left right out x y z
  rw [bool_canonical first left,bool_canonical second right,bool_canonical result out]
  change call other sig f.head [bit x,bit y] = z ↔ ∃ v : Bool, op.graph x y v ∧ bit v = z
  rw [declared a decl attr (boolean_value op mem x y) (bit_sorted result _)]
  exact graph_iff (BooleanModel.Declarations.binaryGraph op mem x y) z

end KoreLean.MixedModel
