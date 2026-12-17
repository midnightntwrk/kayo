import KoreLean.Builtins.Collections.More.Framework
import Init.Data.List.Perm

namespace KoreLean.Builtin.Collections.Order

open More (Library withRole withRole_correct input input_correct emit emit_correct)

inductive Listing where
  | keys | values | members

namespace Listing

def key : Listing → String
  | .keys => "MAP.keys_list"
  | .values => "MAP.values"
  | .members => "SET.set2list"

def kind : Listing → Kind
  | .keys | .values => .map
  | .members => .set

def rows {α : Type} (op : Listing) (xs : Rows α) : Rows α :=
  match op with
  | .keys | .members => xs.map fun e => (e.1,e.1)
  | .values => xs.map fun e => (e.2,e.2)

theorem rows_length {α : Type} (op : Listing) (xs : Rows α) :
    (op.rows xs).length = xs.length := by
  cases op <;> simp only [rows, List.length_map]

theorem rows_lift {α β : Type} (op : Listing) (f : α → β) (xs : Rows α) :
    op.rows (liftRows f xs) = liftRows f (op.rows xs) := by
  cases op <;> simp [rows,liftRows,List.map_map,Function.comp_def]

/-- t451 states the multiplicities. In particular, projection to
    values retains repetitions. No relation between the order of
    keys and the order of values is assumed. -/
def Law (op : Listing) (sig : Signature) (M : Model) : Prop :=
  ∀ r (g : Library sig M op.kind r) t (l : Library sig M .list t) h,
    Named sig h [r.sort] t.sort op.key →
    ∀ xs, Usable M op.kind xs →
    ∃ ys, List.Perm ys (op.rows xs) ∧ Usable M .list ys ∧
      ∀ z, M.rel h [g.pack xs] z ↔ l.pack ys = z

variable {sig : Signature} {M : Model} {ρ : Valuation M} {op : Listing}
  {r t : Roles} {h consumer : Head} {p : Pat} {xs : Rows M.Val}

/-- A consumer with the same denotation on every permitted order
    can be evaluated without selecting an order in the model. -/
theorem observed (law : op.Law sig M) (g : Library sig M op.kind r)
    (l : Library sig M .list t) (source : Named sig h [r.sort] t.sort op.key)
    (valid : Usable M op.kind xs) (arg : Value M ρ p (g.pack xs))
    {result : Region M.Val}
    (allOrders : ∀ ys, List.Perm ys (op.rows xs) → Usable M .list ys →
      ∀ z, M.rel consumer [l.pack ys] z ↔ result z) :
    ∀ z, M.denotes ρ (.app consumer [.app h [p]]) z ↔ result z := by
  obtain ⟨ys,perm,good,graph⟩ := law _ g _ l _ source _ valid
  have value : Value M ρ (.app h [p]) (l.pack ys) :=
    fun z => (arg.unary h z).trans (graph z)
  exact fun z => (value.unary consumer z).trans (allOrders ys perm good z)

/-- For example, LIST.size after MAP.keys_list counts the bindings,
    including in a model which uses a different order for each map. -/
theorem observed_size {choice : Choice} {s : KSort}
    (law : op.Law sig M) (g : Library sig M op.kind r)
    (known : Known sig .list t) (a : Operations sig choice M .list t)
    (source : Named sig h [r.sort] t.sort op.key)
    (valid : Usable M op.kind xs) (arg : Value M ρ p (g.pack xs))
    (size : Named sig consumer [t.sort] s "LIST.size")
    (domain : domainName? sig s = some integers.hook)
    (ri : Representation integers M s) :
    Value M ρ (.app consumer [.app h [p]]) (ri.encode (Int.ofNat xs.length)) := by
  apply observed (consumer := consumer) (result := fun z => ri.encode (Int.ofNat xs.length) = z)
    law g ⟨a.toAlgebra,known⟩ source valid arg
  intro ys perm good z
  have eq := a.size consumer s size domain ri ys good z
  rw [perm.length_eq,rows_length] at eq
  exact eq

/-- Empty and singleton projections always pass. So does a projection
    of many map entries to repetitions of the very same value term. -/
def uniform : Rows Pat → Bool
  | [] => true
  | p :: ps => ps.all fun q => decide (q = p)

theorem unique {α : Type} (f : Pat → α) {ps : Rows Pat} (ok : uniform ps = true)
    {ys : Rows α} (perm : List.Perm ys (liftRows f ps)) :
    ys = liftRows f ps := by
  cases ps with
  | nil => exact List.perm_nil.mp perm
  | cons p ps =>
    have same : ∀ q ∈ p :: ps, q = p := by
      intro q hq
      rcases List.mem_cons.mp hq with eq | mem
      · exact eq
      · rw [uniform] at ok
        exact of_decide_eq_true (List.all_eq_true.mp ok q mem)
    have eq := List.eq_replicate_of_mem same
    rw [eq, liftRows,List.map_replicate] at perm ⊢
    exact List.perm_replicate.mp perm

def run (op : Listing) (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s], [p] =>
    withRole u op.kind s fun r =>
    withRole u .list c.op.result fun t =>
    input u op.kind r p fun xs =>
      if uniform (op.rows xs) then emit u .list t (op.rows xs) else .unknown
  | _, _ => .unknown

theorem run_correct {u : Runtime} {choice : Choice} {c : Call}
    (op : Listing) (b : Basis u choice M ρ c) (law : op.Law u.sig M)
    (keyEq : c.key = op.key) : CorrectResult M ρ c (op.run u c) := by
  unfold run
  split
  next s p types args =>
    apply withRole_correct b
    intro r sort g
    rw [← sort] at types
    apply withRole_correct b
    intro t out l
    apply input_correct b g
    intro xs _ good val
    split
    next same =>
      apply emit_correct b l
      intro _ z
      obtain ⟨ys,perm,_,graph⟩ := law _ g _ l _ (named_for b.checked types out.symm keyEq)
        _ good
      rw [rows_lift] at perm
      rw [unique b.atoms.value same perm] at graph
      rw [args]
      exact (val.unary _ z).trans (graph z)
    next => exact True.intro
  next => exact True.intro

end Listing
end KoreLean.Builtin.Collections.Order
