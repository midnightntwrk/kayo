import KoreLean.Builtins.Collections.More.Framework

namespace KoreLean.Builtin.Collections.Order

open More (Library withRole withRole_correct input input_correct)

def onEmpty : Point := ⟨"collection-order-and-choice","kk:t206-collection-order-choice"⟩

inductive Selection where
  | map | set

namespace Selection

def key : Selection → String
  | .map => "MAP.choice"
  | .set => "SET.choice"

def kind : Selection → Kind
  | .map => .map
  | .set => .set

/-- The choice can depend on the whole collection. A nonempty map
    yields a key, not a value. -/
structure Laws (op : Selection) (sig : Signature) (choice : Choice) (M : Model) : Prop where
  present : ∀ r (g : Library sig M op.kind r) h, Named sig h [r.sort] item op.key →
    ∀ xs, Usable M op.kind xs → xs ≠ [] →
      ∃ x ∈ xs.map Prod.fst, ∀ z, M.rel h [g.pack xs] z ↔ x = z
  empty : ∀ r (g : Library sig M op.kind r) h, Named sig h [r.sort] item op.key →
    choice onEmpty.key = "empty-no-value" → ∀ z, ¬ M.rel h [g.pack []] z

def run (op : Selection) (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s], [p] =>
    if c.op.result = item then
      withRole u op.kind s fun r =>
      input u op.kind r p fun xs =>
        match xs with
        | [] => if (onEmpty.key,"empty-no-value") ∈ u.rs then .undefined else .unknown
        | [e] => .value e.1
        | _ => .singleton (.app c.op.head c.args)
    else .unknown
  | _, _ => .unknown

theorem run_correct {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
    (op : Selection) (b : Basis u choice M ρ c) (laws : op.Laws u.sig choice M)
    (keyEq : c.key = op.key) : CorrectResult M ρ c (op.run u c) := by
  unfold run
  split
  next s p types args =>
    split
    next out =>
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply input_correct b g
      intro xs ready valid val
      have named := named_for b.checked types out keyEq
      cases xs with
      | nil =>
        simp only
        split
        next active =>
          rintro ⟨z,hz⟩
          rw [args] at hz
          exact laws.empty _ g _ named (b.selected _ _ active) z ((val.unary _ z).mp hz)
        next => exact True.intro
      | cons e xs =>
        cases xs with
        | nil =>
          have full : liftRows b.atoms.value [e] ≠ [] := by simp [liftRows]
          obtain ⟨x,mem,graph⟩ := laws.present _ g _ named _ valid full
          have eq : x = b.atoms.value e.1 := List.mem_singleton.mp mem
          rw [eq] at graph
          intro z
          rw [args]
          exact (val.unary _ z).trans ((graph z).trans
            (b.atoms.exactValue _ (ready e (.head _)).1 z).symm)
        | cons a tail =>
          obtain ⟨x, _, graph⟩ := laws.present _ g _ named _ valid (by simp [liftRows])
          refine ⟨fun _ => Iff.rfl, x, ?_⟩
          intro z
          rw [args]
          exact (val.unary _ z).trans ((graph z).trans eq_comm)
    next => exact True.intro
  next => exact True.intro

end Selection
end KoreLean.Builtin.Collections.Order
