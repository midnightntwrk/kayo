import KoreLean.Proofs.Mixed.Comparisons

namespace KoreLean.MixedModel

open Builtin

variable {sig : Signature} {R : Steps} {other : Other}

private theorem binary (a : Declarations sig) (op : BinarySpec integers integers integers)
    (graph : ∀ x y z : Int, evaluate op.key [x,y] = z ↔ op.graph x y z) :
    op.Law sig (algebra other sig R) := by
  intro d f decl attr s t _ first second result left right out x y z
  rw [int_canonical first left,int_canonical second right,int_canonical result out]
  change call other sig f.head [x,y] = z ↔ ∃ v : Int, op.graph x y v ∧ v = z
  have law : call other sig f.head [x,y] = evaluate op.key [x,y] :=
    declared a decl attr rfl (int_sorted result _)
  rw [law]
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
    (otherKey : op.key ∉ Primitive.Kind.mixed.keys) : op.Law sig (algebra other sig R) :=
  fun _ _ decl attr => False.elim (otherKey (a.listed decl attr))

theorem scalar (a : Declarations sig) : ScalarLaws sig (algebra other sig R) where
  index := a.index
  ints := ints
  bools := bools
  texts := a.noDomain _ strings (by decide)
  arithmetic := ring a
  division := fun op => excluded a op.spec (by cases op <;> decide)
  comparisons := comparisons a
  logical := logical a
  concat := excluded a concatSpec (by decide)
  textEq := excluded a stringEq (by decide)
  negate := by
    intro d f decl attr _ domain rep b z
    have value : evaluate "BOOL.not" [bit b] = bit (!b) := by cases b <;> rfl
    rw [bool_canonical domain rep]
    change call other sig f.head [bit b] = z ↔ bit (!b) = z
    rw [declared a decl attr value (bit_sorted domain _)]

theorem equality (a : Declarations sig) : Equality.Operations sig (algebra other sig R) where
  equality := by
    intro negated h s source domain rep x y _ _ same test z
    let u : Int := x
    let v : Int := y
    have truth : same = (u == v) :=
      Bool.eq_iff_iff.mpr (test.trans (beq_iff_eq (a := u) (b := v)).symm)
    have value : evaluate (Equality.name negated) [u,v] =
        bit (Equality.answer negated (u == v)) := by cases negated <;> rfl
    rw [bool_canonical domain rep,truth]
    change call other sig h [u,v] = z ↔ bit (Equality.answer negated (u == v)) = z
    rw [named a source value (bit_sorted domain _)]
  branch := by
    intro h t s source domain rep b x y tx ty z
    have value : evaluate "KEQUAL.ite" [bit b,x,y] = (if b then x else y) := by
      cases b <;> rfl
    have sortedBranch : carrier sig s (if b then x else y) := by
      cases b
      · exact ty
      · exact tx
    rw [bool_canonical domain rep]
    change call other sig h [bit b,x,y] = z ↔ (if b then x else y) = z
    rw [named a source value sortedBranch] <;> rfl

end KoreLean.MixedModel
