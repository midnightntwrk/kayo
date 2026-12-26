import KoreLean.Builtins.Collections.More.Select

namespace KoreLean.Builtin.Collections.More

inductive Merge where
  | difference | intersection | union | differenceMap | removeAll | updateAll

namespace Merge

def hook : Merge → String
  | .difference => "SET.difference"
  | .intersection => "SET.intersection"
  | .union => "SET.union"
  | .differenceMap => "MAP.difference"
  | .removeAll => "MAP.removeAll"
  | .updateAll => "MAP.updateAll"

def lhs : Merge → Kind
  | .difference | .intersection | .union => .set
  | .differenceMap | .removeAll | .updateAll => .map

def rhs : Merge → Kind
  | .difference | .intersection | .union | .removeAll => .set
  | .differenceMap | .updateAll => .map

/-- t501–503. Set items have type (v,v), so pair membership is
    ordinary set membership. Unlike updateAll, differenceMap drops a
    binding only if the right-hand map has exactly the same value. -/
def member {α : Type} (op : Merge) (xs ys : Rows α) (e : α × α) : Prop :=
  match op with
  | .difference | .differenceMap => e ∈ xs ∧ e ∉ ys
  | .intersection => e ∈ xs ∧ e ∈ ys
  | .union => e ∈ xs ∨ e ∈ ys
  | .removeAll => e ∈ xs ∧ e.1 ∉ ys.map Prod.fst
  | .updateAll => (e ∈ xs ∧ e.1 ∉ ys.map Prod.fst) ∨ e ∈ ys

def Law (op : Merge) (sig : Signature) (M : Model) : Prop :=
  ∀ r (g : Library sig M op.lhs r) t (a : Library sig M op.rhs t) h,
    Named sig h [r.sort,t.sort] r.sort op.hook →
    ∀ xs ys, Usable M op.lhs xs → Usable M op.rhs ys →
    ∀ zs, Usable M op.lhs zs → (∀ e, e ∈ zs ↔ op.member xs ys e) →
    ∀ z, M.rel h [g.pack xs,a.pack ys] z ↔ g.pack zs = z

def mode : Merge → MatchBy
  | .removeAll | .updateAll => .key
  | _ => .pair

def keep : Merge → Bool
  | .intersection => true
  | _ => false

def finish {α : Type} (op : Merge) (filtered ys : Rows α) : Rows α :=
  match op with
  | .union | .updateAll => filtered ++ ys
  | _ => filtered

private theorem union_iff {P Q : Prop} : ((P ∧ ¬ Q) ∨ Q) ↔ P ∨ Q := by
  constructor
  · exact fun h => h.elim (fun pair => .inl pair.1) Or.inr
  · intro h
    by_cases q : Q
    · exact .inr q
    · exact .inl ⟨h.resolve_right q,q⟩

theorem finish_correct {α β : Type} (f : α → β) (op : Merge) (xs ys zs : Rows α)
    (filtered : ∀ e, e ∈ liftRows f zs ↔ e ∈ liftRows f xs ∧
      keepIf op.keep (op.mode.present e (liftRows f ys))) :
    ∀ e, e ∈ liftRows f (op.finish zs ys) ↔ op.member (liftRows f xs) (liftRows f ys) e := by
  have append : liftRows f (zs ++ ys) = liftRows f zs ++ liftRows f ys := List.map_append
  intro e
  cases op <;> simp only [finish,append,List.mem_append,filtered,member,keepIf,
    keep,mode,MatchBy.present,ite_true,Bool.false_eq_true,ite_false,union_iff]

def run (op : Merge) (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s,t], [p,q] =>
    if c.op.result = s then
      withRole u op.lhs s fun r =>
      withRole u op.rhs t fun a =>
      input u op.lhs r p fun xs =>
      input u op.rhs a q fun ys =>
        match selectIndexed u.index op.mode op.keep ys xs with
        | none => .unknown
        | some zs => emit u op.lhs r (op.finish zs ys)
    else .unknown
  | _, _ => .unknown

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

theorem run_correct (op : Merge) (b : Basis u choice M ρ c) (laws : op.Law u.sig M)
    (hk : c.key = op.hook) : CorrectResult M ρ c (op.run u c) := by
  unfold run
  split
  next s t p q types args =>
    split
    next out =>
      apply withRole_correct b
      intro r left g
      rw [← left] at types
      apply withRole_correct b
      intro a right lib
      rw [← right] at types
      rw [← left] at out
      apply input_correct b g
      intro xs ready valid val
      apply input_correct b lib
      intro ys ready' valid' val'
      rw [selectIndexed_eq]
      cases check : select u.cmp op.mode op.keep ys xs with
      | none => exact True.intro
      | some zs =>
        have nonlist : op.rhs ≠ .list := by cases op <;> decide
        have filter := select_correct b.atoms ready' (Or.resolve_left valid'.2 nonlist)
          ready check
        apply emit_correct b g
        intro output z
        have law := laws _ g _ lib _ (named_for b.checked types out hk) _ _ valid valid'
          _ output (op.finish_correct b.atoms.value xs ys zs filter)
        rw [args]
        exact (val.binary val' _ z).trans (law z)
    next => exact True.intro
  next => exact True.intro

end Merge

inductive Inclusion where
  | set | map

namespace Inclusion

def hook : Inclusion → String
  | .set => "SET.inclusion"
  | .map => "MAP.inclusion"

def kind : Inclusion → Kind
  | .set => .set
  | .map => .map

/-- t205 and t455. Inclusion is reflexive and compares the entire
    binding on maps. -/
def Law (op : Inclusion) (sig : Signature) (M : Model) : Prop :=
  ∀ r (g : Library sig M op.kind r) h s,
    Named sig h [r.sort,r.sort] s op.hook → domainName? sig s = some booleans.hook →
    ∀ (rb : Representation booleans M s) xs ys, Usable M op.kind xs → Usable M op.kind ys →
    ∀ ans : Bool, (ans = true ↔ ∀ e, e ∈ xs → e ∈ ys) →
    ∀ z, M.rel h [g.pack xs,g.pack ys] z ↔ rb.encode ans = z

def run (op : Inclusion) (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s,t], [p,q] =>
    if t = s ∧ domainName? u.sig c.op.result = some booleans.hook then
      withRole u op.kind s fun r =>
      input u op.kind r p fun xs =>
      input u op.kind r q fun ys =>
        match selectIndexed u.index .pair false ys xs with
        | none => .unknown
        | some zs => .value (.dv c.op.result (toString zs.isEmpty))
    else .unknown
  | _, _ => .unknown

private theorem subset {α β : Type} (f : α → β) {xs ys zs : Rows α}
    (filter : ∀ e, e ∈ liftRows f zs ↔ e ∈ liftRows f xs ∧ e ∉ liftRows f ys) :
    zs.isEmpty = true ↔ ∀ e, e ∈ liftRows f xs → e ∈ liftRows f ys := by
  have eq : (liftRows f zs).isEmpty = zs.isEmpty := List.isEmpty_map
  rw [← eq,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · intro empty e mem
    by_cases hit : e ∈ liftRows f ys
    · exact hit
    · exact False.elim (empty e ((filter e).mpr ⟨mem,hit⟩))
  · intro incl e mem
    obtain ⟨yes,no⟩ := (filter e).mp mem
    exact no (incl e yes)

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

theorem run_correct (op : Inclusion) (b : Basis u choice M ρ c) (laws : op.Law u.sig M)
    (hk : c.key = op.hook) : CorrectResult M ρ c (op.run u c) := by
  unfold run
  split
  next s t p q types args =>
    split
    next ok =>
      obtain ⟨same,domain⟩ := ok
      rw [same] at types
      obtain ⟨rb⟩ := b.laws.bools _ b.checked.output domain
      apply withRole_correct b
      intro r left g
      rw [← left] at types
      apply input_correct b g
      intro xs ready valid val
      apply input_correct b g
      intro ys ready' valid' val'
      rw [selectIndexed_eq]
      cases check : select u.cmp .pair false ys xs with
      | none => exact True.intro
      | some zs =>
        have nonlist : op.kind ≠ .list := by cases op <;> decide
        have filter := select_correct b.atoms ready' (Or.resolve_left valid'.2 nonlist)
          ready check
        have incl := subset b.atoms.value (xs := xs) (ys := ys) (zs := zs) filter
        have law := laws _ g _ _ (named_for b.checked types rfl hk) domain rb _ _ valid valid'
          zs.isEmpty incl
        intro z
        rw [args]
        exact (val.binary val' _ z).trans ((law z).trans
          ((Scalar.Spells.printBool zs.isEmpty).denotes rb ρ z).symm)
    next => exact True.intro
  next => exact True.intro

end Inclusion
end KoreLean.Builtin.Collections.More
