import KoreLean.Builtins.Interface
import KoreLean.Builtins.ScalarProof.Call
import KoreLean.Proofs.Sorting

/-! t405 (2), (3) at operands no literal names. The hook states a sum
    and a product at every pair of integers, so either order of the two
    operands is the same set of integers. One order is kept. -/

namespace KoreLean.Builtin.Commuted

def literal : Pat → Bool
  | .dv _ _ => true
  | _ => false

def run (sig : Signature) (c : Call) : Result :=
  match c.args, c.op.args with
  | [p,q], [s,_] =>
    if c.op.args = [s,s] ∧ domainName? sig s = some integers.hook ∧
        domainName? sig c.op.result = some integers.hook ∧
        p.every (P1.nodeOK sig []) = true ∧ q.every (P1.nodeOK sig []) = true ∧
        literal p = true ∧ literal q = false ∧ (c.key = "INT.add" ∨ c.key = "INT.mul") then
      .value (.app c.op.head [q,p])
    else .unknown
  | _, _ => .unknown

variable {sig : Signature} {M : Model} {ρ : Valuation M}

theorem binary_iff (h : Head) (p q : Pat) (z : M.Val) :
    M.denotes ρ (.app h [p,q]) z ↔
      ∃ u v, M.denotes ρ p u ∧ M.denotes ρ q v ∧ M.rel h [u,v] z := by
  rw [Model.denotes, Model.app_binary, Head.subst_id]
  exact Iff.rfl

theorem turn {spec : BinarySpec integers integers integers} {h : Head} {s t : KSort}
    {ri : Representation integers M s} {ro : Representation integers M t}
    (law : spec.Realized M h ri ri ro) (comm : ∀ x y v, spec.graph x y v → spec.graph y x v)
    {p q : Pat} (hp : ∀ u, M.denotes ρ p u → M.carrier s u)
    (hq : ∀ u, M.denotes ρ q u → M.carrier s u) (z : M.Val)
    (hz : M.denotes ρ (.app h [p,q]) z) : M.denotes ρ (.app h [q,p]) z := by
  obtain ⟨u, v, hu, hv, rel⟩ := (binary_iff h p q z).mp hz
  obtain ⟨i, rfl⟩ := (ri.carrier u).mp (hp u hu)
  obtain ⟨j, rfl⟩ := (ri.carrier v).mp (hq v hv)
  obtain ⟨w, graph, rfl⟩ := (law i j z).mp rel
  exact (binary_iff h q p _).mpr ⟨_, _, hv, hu, (law j i _).mpr ⟨w, comm i j w graph, rfl⟩⟩

theorem symmetric {key : String} (test : key = "INT.add" ∨ key = "INT.mul") :
    ∃ op ∈ intArithmetic, op.key = key ∧ ∀ x y v, op.graph x y v → op.graph y x v := by
  rcases test with rfl | rfl
  · exact ⟨_, .head _, rfl, fun x y v sum => sum.trans (Int.add_comm x y)⟩
  · exact ⟨_, .tail _ (.tail _ (.head _)), rfl, fun x y v product =>
      product.trans (Int.mul_comm x y)⟩

theorem run_sound {c : Call} (laws : ScalarLaws sig M) (sorted : M.Sorted sig)
    (typed : ρ.Sorted sig KSort.var) (checked : CheckedCall sig c) :
    CorrectResult M ρ c (run sig c) := by
  unfold run
  split
  next p q s _ args _ =>
    split
    next guards =>
      obtain ⟨types, domain, out, left, right, _, _, test⟩ := guards
      have profile := checked.profile
      have valid := checked.operands
      rw [args, types] at profile
      rw [types] at valid
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at profile
      obtain ⟨ri⟩ := laws.ints s (List.all_eq_true.mp valid s (.head _)) domain
      obtain ⟨ro⟩ := laws.ints _ checked.output out
      obtain ⟨op, mem, key, comm⟩ := symmetric test
      obtain ⟨decl, present, attr⟩ := checked.symbol
      rw [← key] at attr
      have law := laws.arithmetic op mem decl _ present attr s s types domain domain out ri ri ro
      have hp := fun u => sorted.of_every p s left profile.1 ρ typed u
      have hq := fun u => sorted.of_every q s right profile.2 ρ typed u
      intro z
      rw [args]
      exact ⟨turn law comm hp hq z, turn law comm hq hp z⟩
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Commuted

namespace KoreLean.Builtin

def commutedPlugin : Plugin := ⟨fun sig _ M => ScalarLaws sig M, fun sig _ => Commuted.run sig⟩

theorem commutedPlugin_sound : commutedPlugin.Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  exact Commuted.run_sound spec sorted typed (CheckedCall.of_call spec.index ok)

end KoreLean.Builtin
