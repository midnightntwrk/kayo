import KoreLean.Schemas.Projection
import KoreLean.Rewriting

namespace KoreLean.Schemas

/-- Whether the signature accepts no closed sort other than t. -/
def sole (sig : Signature) (t : KSort) : Bool :=
  match t with
  | .app n [] =>
    (sig.sorts[n]?).any (fun d => d.params.isEmpty) && sig.sorts.keys.all (· == n)
  | _ => false

/-- Every closed sort, when no declared sort takes a parameter. -/
def closed (sig : Signature) : Option (List KSort) :=
  if sig.sorts.keys.all (fun n => (sig.sorts[n]?).all fun d => d.params.isEmpty) then
    some (sig.sorts.keys.map fun n => .app n [])
  else none

/-- Whether the closed sorts are listed and include t. -/
def wide (sig : Signature) (t : KSort) : Bool := sig.sortOK [] t && (closed sig).isSome

/-- The configuration sort fixes the parameters it mentions. Any other
    parameter takes its chosen sort, or the requested sort by default. -/
def assign (pick : Assignment) (t : KSort) (r : Rule) : SortEnv :=
  fun n => if n ∈ r.params ∧ n ∉ names r.ty then (pick.lookup n).getD t else project r.ty t n

/-- With nothing chosen, a parameter outside the configuration sort takes
    the requested sort. That is its sole closed value, one member of a
    listed family, or a choice that no sort the rule writes can see. -/
abbrev env (t : KSort) (r : Rule) : SortEnv := assign [] t r

def determines (r : Rule) : Bool := r.params.all (names r.ty).contains

/-- Whether every sort written in the pattern names only kept names. -/
def within (keep : String → Bool) (p : Pat) : Bool :=
  p.every fun q => q.localSorts.all fun s => (names s).all keep

/-- Whether the configuration sort names every sort name the rule writes.
    The rows of such a rule are the same at every matching assignment. -/
def bound (r : Rule) : Bool :=
  within (names r.ty).contains r.lhs && within (names r.ty).contains r.rhs &&
    within (names r.ty).contains (beforeEnsures r.post r.rhs)

/-- Whether one row at a closed requested sort stands for the rule. -/
def spare (sig : Signature) (t : KSort) (r : Rule) : Bool := sig.sortOK [] t && bound r

def agrees (t : KSort) (r : Rule) : Bool := r.ty.subst (env t r) == t

def usable (sig : Signature) (t : KSort) (r : Rule) : Bool :=
  agrees t r && r.params.all fun n => sig.sortOK [] (env t r n)

/-- A schema with an undetermined parameter is harmless when no
    instance of its configuration sort can match this request,
    when the requested sort is the only closed sort, when the
    closed sorts are listed, so that its instances form a finite family,
    or when the rule writes no sort that names the parameter. -/
def ready (sig : Signature) (t : KSort) : Bool :=
  sig.rules.all fun r => !agrees t r || determines r || sole sig t || wide sig t || spare sig t r

/-- The returned list retains the source rule for priority selection,
    original variable identities and comparison to the source theory.
    Each entry is used at the assignment the requested sort fixes.
    Where that leaves a parameter open, it stands alone when the rule
    writes no sort naming the parameter, and for a finite family otherwise.
    None signals an unbounded family, some [] an empty system. -/
def select (sig : Signature) (t : KSort) : Option (List Rule) :=
  if ready sig t then some (sig.rules.filter (usable sig t)) else none

structure Instance where
  source : Rule
  sort : KSort
  lhs : Pat
  rhs : Pat
  blocker : Pat
  pick : Assignment := []
  deriving Inhabited, Repr

/-- The sort assignment at which this row instantiates its source. -/
def Instance.env (i : Instance) : SortEnv := assign i.pick i.sort i.source

/-- The assignments of the source rule that this row stands for. -/
def Instance.Fits (i : Instance) (σ : SortEnv) : Prop :=
  bound i.source = true ∨ ∀ n ∈ i.source.params, i.env n = σ n

theorem Instance.fits_env (i : Instance) : i.Fits i.env := .inr fun _ _ => rfl

/-- Determine the t03 ensures position before grounding, exactly as
    Frame.Applies does. A sort parameter can specialize to SortBool. -/
def specialize (t : KSort) (r : Rule) : Instance :=
  let σ := env t r
  ⟨r, t, r.lhs.instantiate σ, r.rhs.instantiate σ, (beforeEnsures r.post r.rhs).instantiate σ, []⟩

def system (sig : Signature) (t : KSort) : Option (List Instance) :=
  (select sig t).map (List.map (specialize t))

variable {sig : Signature} {t : KSort} {r : Rule} {σ : SortEnv} {rs : List Rule}

theorem determines_iff (r : Rule) :
    determines r = true ↔ ∀ n ∈ r.params, n ∈ names r.ty := by
  simp only [determines, List.all_eq_true, List.contains_iff_mem]

theorem sole_spec {s : KSort} (one : sole sig t = true) (ok : sig.sortOK [] s = true) :
    s = t := by
  cases t with
  | var _ => simp [sole] at one
  | app n ts =>
    cases ts with
    | cons _ _ => simp [sole] at one
    | nil =>
      simp only [sole, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true,
        beq_iff_eq, Std.HashMap.mem_keys] at one
      obtain ⟨⟨d, found, plain⟩, only⟩ := one
      cases s with
      | var _ => simp [Signature.sortOK, KSort.fold] at ok
      | app m xs =>
        unfold Signature.sortOK at ok
        rw [KSort.fold] at ok
        split at ok
        · contradiction
        · next e hit =>
          have name : m = n := only m (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hit]; rfl))
          subst m
          rw [found] at hit
          cases hit
          rw [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff.mp plain] at ok
          cases xs with
          | nil => rfl
          | cons _ _ => simp [KSort.foldList] at ok

theorem closed_mem {cs : List KSort} {s : KSort} (all : closed sig = some cs)
    (ok : sig.sortOK [] s = true) : s ∈ cs := by
  unfold closed at all
  split at all
  next plain =>
    cases all
    cases s with
    | var _ => simp [Signature.sortOK, KSort.fold] at ok
    | app m xs =>
      unfold Signature.sortOK at ok
      rw [KSort.fold] at ok
      split at ok
      · contradiction
      · next e hit =>
        have known : m ∈ sig.sorts.keys :=
          Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hit]; rfl))
        have none := List.all_eq_true.mp plain m known
        rw [hit] at none
        have empty : e.params = [] := List.isEmpty_iff.mp none
        rw [Bool.and_eq_true, beq_iff_eq, empty] at ok
        cases xs with
        | nil => exact List.mem_map.mpr ⟨m, known, rfl⟩
        | cons _ _ => simp [KSort.foldList] at ok
  · contradiction

variable {pick : Assignment}

theorem assign_named (pick : Assignment) (t : KSort) (r : Rule) {n : String}
    (mem : n ∈ names r.ty) : assign pick t r n = project r.ty t n :=
  ite_eq_right fun both => both.2 mem

theorem assign_outside (pick : Assignment) (t : KSort) (r : Rule) {n : String}
    (out : n ∉ r.params) : assign pick t r n = project r.ty t n :=
  ite_eq_right fun both => out both.1

theorem assign_type (pick : Assignment) (t : KSort) (r : Rule) :
    r.ty.subst (assign pick t r) = r.ty.subst (project r.ty t) :=
  subst_names _ _ r.ty fun _ mem => assign_named pick t r mem

/-- An assignment that fits a matching closed assignment agrees with it
    wherever it does not leave a name untouched. -/
theorem assign_restricts (fits : ∀ n ∈ r.params, assign pick t r n = σ n)
    (matchSort : r.ty.subst σ = t) (n : String) :
    assign pick t r n = σ n ∨ assign pick t r n = .var n := by
  by_cases mem : n ∈ r.params
  · exact .inl (fits n mem)
  · rw [assign_outside pick t r mem]
    exact restricts matchSort n

theorem agrees_iff (t : KSort) (r : Rule) :
    agrees t r = true ↔ ∃ σ : SortEnv, r.ty.subst σ = t :=
  ⟨fun yes => ⟨env t r, eq_of_beq yes⟩,
    fun ⟨_, eq⟩ => beq_of_eq ((assign_type [] t r).trans (rebuild eq))⟩

theorem ready_of_determined (all : ∀ r ∈ sig.rules, determines r = true) (t : KSort) :
    ready sig t = true := by
  unfold ready
  exact List.all_eq_true.mpr fun r mem => by simp [all r mem]

theorem select_iff (sig : Signature) (t : KSort) (rs : List Rule) :
    select sig t = some rs ↔ ready sig t = true ∧ sig.rules.filter (usable sig t) = rs := by
  cases h : ready sig t <;> simp [select, h]

theorem selected (ok : select sig t = some rs) (mem : r ∈ rs) :
    r ∈ sig.rules ∧ GroundEnv sig r.params (env t r) ∧ r.ty.subst (env t r) = t := by
  rw [← ((select_iff sig t rs).mp ok).2] at mem
  obtain ⟨source, checked⟩ := List.mem_filter.mp mem
  simp only [usable, agrees, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at checked
  exact ⟨source, checked.2, checked.1⟩

/-- Where the requested sort leaves no choice, the selected assignment
    is the only closed one that reproduces it. -/
theorem exact_fits (exact : determines r = true ∨ sole sig t = true)
    (ground : GroundEnv sig r.params σ) (matchSort : r.ty.subst σ = t) :
    ∀ n ∈ r.params, env t r n = σ n := by
  intro n mem
  by_cases named : n ∈ names r.ty
  · exact (assign_named [] t r named).trans (recover matchSort named)
  · rcases exact with all | one
    · exact absurd ((determines_iff r).mp all n mem) named
    · have chosen : env t r n = t := ite_eq_left ⟨mem, named⟩
      rw [chosen]
      exact (sole_spec one (ground n mem)).symm

theorem selected_ready (ok : select sig t = some rs) (source : r ∈ sig.rules)
    (matchSort : r.ty.subst σ = t) :
    ((determines r = true ∨ sole sig t = true) ∨ wide sig t = true) ∨ spare sig t r = true := by
  have readyAt := ((select_iff sig t rs).mp ok).1
  unfold ready at readyAt
  have open_ := List.all_eq_true.mp readyAt r source
  have hit := (agrees_iff t r).mpr ⟨σ, matchSort⟩
  simpa only [hit, Bool.not_true, Bool.false_or, Bool.or_eq_true] using open_

theorem complete (ok : select sig t = some rs) (source : r ∈ sig.rules)
    (ground : GroundEnv sig r.params σ) (matchSort : r.ty.subst σ = t) : r ∈ rs := by
  rw [← ((select_iff sig t rs).mp ok).2]
  refine List.mem_filter.mpr ⟨source, ?_⟩
  simp only [usable, Bool.and_eq_true, List.all_eq_true]
  refine ⟨(agrees_iff t r).mpr ⟨σ, matchSort⟩, ?_⟩
  intro n mem
  have closedAt : (determines r = true ∨ sole sig t = true) ∨ sig.sortOK [] t = true := by
    rcases selected_ready ok source matchSort with (exact | many) | one
    · exact .inl exact
    · exact .inr (Bool.and_eq_true_iff.mp many).1
    · exact .inr (Bool.and_eq_true_iff.mp one).1
  rcases closedAt with exact | sorted
  · rw [exact_fits exact ground matchSort n mem]
    exact ground n mem
  · by_cases named : n ∈ names r.ty
    · have fixed : env t r n = σ n :=
        (assign_named [] t r named).trans (recover matchSort named)
      rw [fixed]
      exact ground n mem
    · have chosen : env t r n = t := ite_eq_left ⟨mem, named⟩
      rw [chosen]
      exact sorted

theorem mem_iff (ok : select sig t = some rs) (r : Rule) :
    r ∈ rs ↔ r ∈ sig.rules ∧ ∃ σ, GroundEnv sig r.params σ ∧ r.ty.subst σ = t := by
  constructor
  · intro mem
    obtain ⟨source, valid⟩ := selected ok mem
    exact ⟨source, env t r, valid⟩
  · rintro ⟨source, σ, ground, eq⟩
    exact complete ok source ground eq

theorem bounded (ok : select sig t = some rs) : rs.length ≤ sig.rules.length := by
  rw [← ((select_iff sig t rs).mp ok).2]
  exact List.length_filter_le _ _

theorem refused_iff (sig : Signature) (t : KSort) :
    select sig t = none ↔ ∃ r ∈ sig.rules, ((((∃ σ : SortEnv, r.ty.subst σ = t) ∧
      ∃ n ∈ r.params, n ∉ names r.ty) ∧ sole sig t = false) ∧ wide sig t = false) ∧
        spare sig t r = false := by
  have no : select sig t = none ↔ ready sig t = false := by
    cases h : ready sig t <;> simp [select, h]
  rw [no]
  have missing : ∀ r : Rule, determines r = false ↔ ∃ n ∈ r.params, n ∉ names r.ty := by
    intro r
    simp only [determines, List.all_eq_false, List.contains_iff_mem]
  simp only [ready, List.all_eq_false, Bool.not_eq_true, Bool.or_eq_false_iff,
    Bool.not_eq_false', agrees_iff, missing]

end KoreLean.Schemas
