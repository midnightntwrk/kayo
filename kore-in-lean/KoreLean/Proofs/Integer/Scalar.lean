import KoreLean.Proofs.Integer.Algebra
import KoreLean.Builtins.Equality

namespace KoreLean.IntegerModel

open Builtin

variable {sig : Signature} {R : Steps} {other : Other}

private theorem binary (a : Declarations sig) (op : BinarySpec integers integers integers)
    (graph : ∀ x y z : Int, evaluate op.key [x,y] = z ↔ op.graph x y z) :
    op.Law sig (algebra other sig R) := by
  intro d f decl attr s t _ _ _ _ left right out x y z
  rw [canonical left,canonical right,canonical out]
  change call other sig f.head [x,y] = z ↔ ∃ v : Int, op.graph x y v ∧ v = z
  rw [call,a.key decl attr]
  refine (graph x y z).trans ?_
  exact ⟨fun h => ⟨z,h,rfl⟩, fun ⟨_,h,e⟩ => e ▸ h⟩

theorem ring (a : Declarations sig) :
    ∀ op ∈ intArithmetic, op.Law sig (algebra other sig R) := by
  intro op mem
  simp only [intArithmetic,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  all_goals
    apply binary a
    intro x y z
    exact eq_comm

private theorem excluded (a : Declarations sig) {b d e : Domain} (op : BinarySpec b d e)
    (otherKey : op.key ∉ Primitive.Kind.integer.keys) : op.Law sig (algebra other sig R) :=
  fun _ _ decl attr => False.elim (otherKey (a.listed decl attr))

private theorem noOutput (a : Declarations sig) {b d e : Domain} (op : BinarySpec b d e)
    (missing : e.hook ≠ integers.hook) : op.Law sig (algebra other sig R) :=
  fun _ _ _ _ _ _ _ _ _ out => False.elim (a.absent out (by simp [Primitive.Kind.marks,missing]))

theorem scalar (a : Declarations sig) : ScalarLaws sig (algebra other sig R) where
  index := a.index
  ints := ints
  bools := a.noDomain _ booleans (by decide)
  texts := a.noDomain _ strings (by decide)
  arithmetic := ring a
  division := fun op => excluded a op.spec (by cases op <;> decide)
  comparisons := fun op _ => noOutput a op (by decide)
  logical := fun op _ => noOutput a op (by decide)
  concat := noOutput a concatSpec (by decide)
  textEq := noOutput a stringEq (by decide)
  negate := fun _ _ _ _ _ out => False.elim (a.absent out (by decide))

theorem equality (a : Declarations sig) : Equality.Operations sig (algebra other sig R) where
  equality := fun _ _ _ _ out => False.elim (a.absent out (by decide))
  branch := fun _ _ _ _ guardSort => False.elim (a.absent guardSort (by decide))

end KoreLean.IntegerModel
