import KoreLean.Proofs.Boolean.Algebra
import KoreLean.Builtins.Arithmetic
import KoreLean.Builtins.Equality

namespace KoreLean.BooleanModel.Declarations

open Builtin

variable {sig : Signature} {R : Steps} {c : Choice} {D : Dispatch}

private theorem binary (a : Declarations sig) (op : BinarySpec booleans booleans booleans)
    (graph : ∀ x y z : Bool, evaluate (some op.key) [x,y] = z ↔ op.graph x y z) :
    op.Law sig (algebraWith D sig R) := by
  intro d f decl attr s t _ _ _ _ left right out x y z
  rw [canonicalWith left,canonicalWith right,canonicalWith out]
  change D.call f.head (keyOf sig f.head) [x,y] = z ↔ ∃ v : Bool, op.graph x y v ∧ v = z
  rw [a.key decl attr,D.hooked]
  refine (graph x y z).trans ?_
  exact ⟨fun h => ⟨z,h,rfl⟩, fun ⟨_,h,e⟩ => e ▸ h⟩

theorem binaryGraph (op : BinarySpec booleans booleans booleans) (mem : op ∈ boolOperations) :
    ∀ x y z : Bool, evaluate (some op.key) [x,y] = z ↔ op.graph x y z := by
  simp only [boolOperations,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro x y z
    dsimp (config := { failIfUnchanged := false }) only [andSpec]
    cases x <;> cases y <;> cases z <;> decide

theorem logical (a : Declarations sig) :
    ∀ op ∈ boolOperations, op.Law sig (algebraWith D sig R) :=
  fun op mem => a.binary op (binaryGraph op mem)

private theorem inactive (a : Declarations sig) {b d e : Domain} (op : BinarySpec b d e)
    (other : b.hook ≠ booleans.hook) : op.Law sig (algebraWith D sig R) :=
  fun _ _ _ _ _ _ _ src => False.elim (a.absent src other)

theorem scalar (a : Declarations sig) : ScalarLaws sig (algebraWith D sig R) where
  index := a.index
  ints := a.noDomain _ integers (by decide)
  bools := boolsWith
  texts := a.noDomain _ strings (by decide)
  arithmetic := fun op _ => a.inactive op (by decide)
  division := fun op => a.inactive op.spec (by decide)
  comparisons := fun op _ => a.inactive op (by decide)
  logical := a.logical
  concat := a.inactive concatSpec (by decide)
  textEq := a.inactive stringEq (by decide)
  negate := by
    intro d f decl attr _ _ rep x z
    rw [canonicalWith rep]
    change D.call f.head (keyOf sig f.head) [x] = z ↔ (!x) = z
    rw [a.key decl attr,D.hooked] <;> rfl

/-- KEQUAL.eq and KEQUAL.ne use identity in the model. The two branch
    inputs to KEQUAL.ite have the same carrier as its result at every
    instance, including instances without a Boolean result hook. -/
theorem equality (a : Declarations sig) : Equality.Operations sig (algebraWith D sig R) where
  equality := by
    intro negated h s named _ rep x y _ _ same test z
    let xb : Bool := x
    let yb : Bool := y
    have truth : same = (xb == yb) :=
      Bool.eq_iff_iff.mpr (test.trans (beq_iff_eq (a := xb) (b := yb)).symm)
    rw [canonicalWith rep,truth]
    change D.call h (keyOf sig h) [x,y] = z ↔ Equality.answer negated (xb == yb) = z
    rw [a.named named,D.hooked]
    cases negated <;> rfl
  branch := by
    intro h t s named _ rep b x y _ _ z
    rw [canonicalWith rep]
    change D.call h (keyOf sig h) [b,x,y] = z ↔ (if b then x else y) = z
    rw [a.named named,D.hooked] <;> rfl

theorem rule (a : Declarations sig) {p : Literal.Profile} {d : Domain}
    (op : Text.Rule p d) (other : d.hook ≠ booleans.hook) :
    op.Law sig c (algebraWith D sig R) :=
  fun _ _ _ _ out => False.elim (a.absent out other)

private theorem total (a : Declarations sig) (op : Arithmetic.Total Arithmetic.twoBools booleans)
    (graph : ∀ u : Arithmetic.twoBools.Args, evaluate (some op.key) [u.1,u.2.1] = op.val u) :
    op.rule.Law sig c (algebraWith D sig R) := by
  intro h ts t named _ out u xs args result ok z
  obtain ⟨s,ss,left,ys,_,_,ex,v,vs,right,zs,_,_,ey,_,ez⟩ := args
  change result = some (op.val u) at ok
  rw [ex,ey,ez,canonicalWith left,canonicalWith right,canonicalWith out,ok]
  change D.call h (keyOf sig h) [u.1,u.2.1] = z ↔
    ∃ y : Bool, some (op.val u) = some y ∧ y = z
  rw [a.named named,D.hooked]
  change evaluate (some op.key) [u.1,u.2.1] = z ↔
    ∃ y : Bool, some (op.val u) = some y ∧ y = z
  rw [graph u]
  constructor
  · exact fun eq => ⟨_,rfl,eq⟩
  · rintro ⟨y,eq,hz⟩
    exact (Option.some.inj eq).trans hz

theorem arithmetic (a : Declarations sig) : Arithmetic.Laws sig c (algebraWith D sig R) where
  index := a.index
  ints := a.noDomain _ integers (by decide)
  bools := boolsWith
  andThen := a.total Arithmetic.andThenOp (fun _ => rfl)
  orElse := a.total Arithmetic.orElseOp (fun _ => rfl)
  minimum := a.rule Arithmetic.minOp.rule (by decide)
  maximum := a.rule Arithmetic.maxOp.rule (by decide)
  absolute := a.rule Arithmetic.absOp.rule (by decide)
  complement := a.rule Arithmetic.invert (by decide)
  bits := fun op => a.rule op.rule (by decide)
  shifts := fun op => a.rule op.rule (by decide)
  slices := fun op => a.rule op.rule (by decide)
  logarithm := a.rule Arithmetic.logRule (by decide)
  pow := a.rule Arithmetic.power (by decide)
  powMod := a.rule Arithmetic.powerMod (by decide)

end KoreLean.BooleanModel.Declarations
