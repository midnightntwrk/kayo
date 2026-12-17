import KoreLean.Builtins.Equality.Singleton

/-! t405 (2) at an operand no literal names. A term of one element is
    one integer in every model, so an integer predicate applied to it
    twice has the value it has on the diagonal. -/

namespace KoreLean.Builtin.Reflexive

open Collections (Value)

def diagonal : String → Option Bool
  | "INT.eq" => some true
  | "INT.le" => some true
  | "INT.ge" => some true
  | "INT.ne" => some false
  | "INT.lt" => some false
  | "INT.gt" => some false
  | _ => none

theorem diagonal_spec {key : String} {b : Bool} (ok : diagonal key = some b) :
    ∃ op ∈ intPredicates, op.key = key ∧ ∀ (i : Int) (w : Bool), op.graph i i w ↔ w = b := by
  unfold diagonal at ok
  split at ok
  · cases ok
    exact ⟨_, .head _, rfl, fun i w => by cases w <;> simp⟩
  · cases ok
    exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), rfl,
      fun i w => by cases w <;> simp⟩
  · cases ok
    exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), rfl,
      fun i w => by cases w <;> simp⟩
  · cases ok
    exact ⟨_, .tail _ (.head _), rfl, fun i w => by cases w <;> simp⟩
  · cases ok
    exact ⟨_, .tail _ (.tail _ (.head _)), rfl,
      fun i w => by cases w <;> simp [Int.lt_irrefl]⟩
  · cases ok
    exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), rfl,
      fun i w => by cases w <;> simp [Int.lt_irrefl]⟩
  · contradiction

def run (u : Equality.Runtime) (c : Call) : Result :=
  match c.args, c.op.args with
  | [p,q], [s,_] =>
    if p = q ∧ c.op.args = [s,s] ∧ domainName? u.sig s = some integers.hook ∧
        domainName? u.sig c.op.result = some booleans.hook ∧ u.accept s p = true then
      match diagonal c.key with
      | some b => .value (.dv c.op.result (toString b))
      | none => .unknown
    else .unknown
  | _, _ => .unknown

theorem run_sound {u : Equality.Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
    {c : Call} (b : Equality.Basis u choice M ρ) (checked : CheckedCall u.sig c) :
    CorrectResult M ρ c (run u c) := by
  unfold run
  split
  next p q s _ args _ =>
    split
    next guards =>
      obtain ⟨same, types, domain, out, accepted⟩ := guards
      subst same
      split
      next value found =>
        obtain ⟨op, mem, key, unique⟩ := diagonal_spec found
        have valid := checked.operands
        rw [types] at valid
        obtain ⟨ri⟩ := b.laws.scalar.ints s (List.all_eq_true.mp valid s (.head _)) domain
        obtain ⟨ro⟩ := b.laws.scalar.bools _ checked.output out
        obtain ⟨x, member, one⟩ := b.accepted accepted
        obtain ⟨i, rfl⟩ := (ri.carrier x).mp member
        obtain ⟨decl, present, attr⟩ := checked.symbol
        rw [← key] at attr
        have law := b.laws.scalar.comparisons op mem decl _ present attr s s types domain domain
          out ri ri ro
        intro z
        rw [args]
        exact (one.binary one _ z).trans ((BinarySpec.value_iff law (unique i) z).trans
          ((Scalar.Spells.printBool value).denotes ro ρ z).symm)
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def plugin (cache : Equality.Cache) : Plugin :=
  ⟨Equality.Laws cache, fun sig rs c => run ⟨sig,rs,cache⟩ c⟩

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Equality.Laws cache sig choice M at spec
  exact run_sound ⟨ext,spec,sorted,typed⟩ (CheckedCall.of_call spec.scalar.index ok)

end KoreLean.Builtin.Reflexive
