import KoreLean.Schemas.Selection
import Std.Data.String.ToNat

/-! Give each source variable (including its original sort) one name
    throughout a rule. Distinct free variables then stay distinct even
    when the same sort is substituted for several parameters. -/

namespace KoreLean.Schemas

abbrev Slots := List Var

mutual
  def keys : Pat → Slots
    | .var x => [x]
    | .app _ ps => keysList ps
    | .bind _ _ x p => x :: keys p
    | .un _ _ p | .test _ _ _ p => keys p
    | .bin _ _ p q | .cmp _ _ _ p q => keys p ++ keys q
    | _ => []

  def keysList : List Pat → Slots
    | [] => []
    | p :: ps => keys p ++ keysList ps
end

mutual
  private def keysInto (p : Pat) (tail : Slots) : Slots :=
    match p with
    | .var x => x :: tail
    | .app _ ps => keysListInto ps tail
    | .bind _ _ x a => x :: keysInto a tail
    | .un _ _ a | .test _ _ _ a => keysInto a tail
    | .bin _ _ a b | .cmp _ _ _ a b => keysInto a (keysInto b tail)
    | _ => tail

  private def keysListInto : List Pat → Slots → Slots
    | [], tail => tail
    | p :: ps, tail => keysInto p (keysListInto ps tail)
end

mutual
  private theorem keysInto_eq (p : Pat) (tail : Slots) :
      keysInto p tail = keys p ++ tail := by
    cases p <;> simp [keysInto, keys, keysInto_eq, keysListInto_eq, List.append_assoc]

  private theorem keysListInto_eq (ps : List Pat) (tail : Slots) :
      keysListInto ps tail = keysList ps ++ tail := by
    cases ps <;> simp [keysListInto, keysList, keysInto_eq, keysListInto_eq, List.append_assoc]
end

private def keysFast (p : Pat) := keysInto p []

@[csimp] private theorem keys_eq : @keys = @keysFast := by
  funext p
  simp [keysFast, keysInto_eq]

def slots (r : Rule) : Slots := keys r.lhs ++ keys r.rhs ++ keys (beforeEnsures r.post r.rhs)

def slot (vs : Slots) (σ : SortEnv) (x : Var) : Var :=
  ⟨"V" ++ Nat.repr (vs.idxOf x), x.ty.subst σ, x.isSet⟩

theorem slot_name {vs : Slots} {σ : SortEnv} {x y : Var}
    (hx : x ∈ vs) (hy : y ∈ vs) (eq : (slot vs σ x).name = (slot vs σ y).name) :
    x = y := by
  have same : vs.idxOf x = vs.idxOf y :=
    Nat.repr_injective ((String.append_right_inj "V").mp eq)
  have left := List.idxOf_lt_length_of_mem hx
  have right := List.idxOf_lt_length_of_mem hy
  calc
    x = vs[vs.idxOf x] := (List.getElem_idxOf left).symm
    _ = vs[vs.idxOf y] := getElem_congr (rfl : vs = vs) same left
    _ = y := List.getElem_idxOf right

mutual
  def ground (vs : Slots) (σ : SortEnv) : Pat → Pat
    | .var x => .var (slot vs σ x)
    | .lit text => .lit text
    | .top s => .top (s.subst σ)
    | .bot s => .bot (s.subst σ)
    | .dv s text => .dv (s.subst σ) text
    | .app h ps => .app (h.subst σ) (groundList vs σ ps)
    | .bind op s x p => .bind op (s.subst σ) (slot vs σ x) (ground vs σ p)
    | .un op s p => .un op (s.subst σ) (ground vs σ p)
    | .test op a s p => .test op (a.subst σ) (s.subst σ) (ground vs σ p)
    | .bin op s p q => .bin op (s.subst σ) (ground vs σ p) (ground vs σ q)
    | .cmp op a s p q => .cmp op (a.subst σ) (s.subst σ) (ground vs σ p) (ground vs σ q)

  def groundList (vs : Slots) (σ : SortEnv) : List Pat → List Pat
    | [] => []
    | p :: ps => ground vs σ p :: groundList vs σ ps
end

theorem groundList_map (vs : Slots) (σ : SortEnv) (ps : List Pat) :
    groundList vs σ ps = ps.map (ground vs σ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [groundList, List.map_cons, ih]

private def render (pick : Assignment) (t : KSort) (r : Rule) (build : Pat → Pat) : Instance :=
  ⟨r, t, build r.lhs, build r.rhs, build (beforeEnsures r.post r.rhs), pick⟩

def renamedAt (pick : Assignment) (t : KSort) (r : Rule) : Instance :=
  render pick t r (ground (slots r) (assign pick t r))

/-- Preserve concrete syntax when no substitution is needed, including
    variable names that may be printed in existential residuals. -/
def materializeAt (pick : Assignment) (t : KSort) (r : Rule) : Instance :=
  render pick t r (if r.params = [] ∧ r.ty = t then id else ground (slots r) (assign pick t r))

abbrev renamed (t : KSort) (r : Rule) : Instance := renamedAt [] t r

abbrev materialize (t : KSort) (r : Rule) : Instance := materializeAt [] t r

theorem materializeAt_plain {pick : Assignment} {r : Rule} {t : KSort}
    (same : r.params = [] ∧ r.ty = t) :
    materializeAt pick t r = ⟨r, t, r.lhs, r.rhs, beforeEnsures r.post r.rhs, pick⟩ := by
  rw [materializeAt, ite_eq_left same] <;> rfl

theorem materializeAt_renamed {pick : Assignment} {r : Rule} {t : KSort}
    (diff : ¬ (r.params = [] ∧ r.ty = t)) :
    materializeAt pick t r = renamedAt pick t r := by
  rw [materializeAt, ite_eq_right diff] <;> rfl

theorem materializeAt_env (pick : Assignment) (t : KSort) (r : Rule) :
    (materializeAt pick t r).env = assign pick t r := rfl

theorem assign_self {pick : Assignment} {r : Rule} {t : KSort}
    (same : r.params = [] ∧ r.ty = t) : assign pick t r = KSort.var := by
  funext n
  have projected := project_subst KSort.var r.ty n
  rw [KSort.subst_id, same.2] at projected
  rw [assign_outside pick t r (by rw [same.1]; exact List.not_mem_nil), same.2, projected]
  split <;> rfl

/-- The parameters that the configuration sort leaves open. -/
def loose (r : Rule) : List String := r.params.filter fun n => !(names r.ty).contains n

def picks (cs : List KSort) : List String → List Assignment
  | [] => [[]]
  | n :: ns => cs.flatMap fun s => (picks cs ns).map fun rest => (n, s) :: rest

/-- One row for each choice of closed sorts at the open parameters. -/
def members (sig : Signature) (cs : List KSort) (t : KSort) (r : Rule) : List Instance :=
  ((picks cs (loose r)).filter fun pick =>
    agrees t r && r.params.all fun n => sig.sortOK [] (assign pick t r n)).map
      fun pick => materializeAt pick t r

/-- The execution support of a row includes its independently
    materialized pre-ensures pattern. -/
def Instance.freeVars (i : Instance) : List Var :=
  i.lhs.freeVars ++ i.rhs.freeVars ++ i.blocker.freeVars

def compile (sig : Signature) (t : KSort) : Option (List Instance) :=
  (select sig t).map (List.map (materialize t))

variable {sig : Signature} {t : KSort} {rows : List Instance}

/-- Every compiled row comes from one selected source. Keeping the original
    rule makes this equality hold even when different rules ground alike. -/
theorem compiled_row {i : Instance} (ok : compile sig t = some rows) (mem : i ∈ rows) :
    i.source ∈ sig.rules ∧ i.sort = t ∧ materialize t i.source = i := by
  unfold compile at ok
  obtain ⟨rs, selectedAt, rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  exact ⟨(selected selectedAt hr).1, rfl, rfl⟩

theorem compiled_mem {r : Rule} {σ : SortEnv} (ok : compile sig t = some rows)
    (mem : r ∈ sig.rules) (valid : GroundEnv sig r.params σ) (ty : r.ty.subst σ = t) :
    materialize t r ∈ rows := by
  unfold compile at ok
  obtain ⟨rs, selectedAt, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact List.mem_map.mpr ⟨r, complete selectedAt mem valid ty, rfl⟩

theorem supports (r : Rule) :
    keys r.lhs ⊆ slots r ∧ keys r.rhs ⊆ slots r ∧ keys (beforeEnsures r.post r.rhs) ⊆ slots r :=
  ⟨fun _ h => List.mem_append_left _ (List.mem_append_left _ h),
    fun _ h => List.mem_append_left _ (List.mem_append_right _ h),
    fun _ h => List.mem_append_right _ h⟩

end KoreLean.Schemas
