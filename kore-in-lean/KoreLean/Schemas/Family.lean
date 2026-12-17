import KoreLean.Schemas.Slots
import KoreLean.Schemas.Table

namespace KoreLean.Schemas
open P1.Spec

variable {V : P1.Spec.Context} {params : List String} {σ : SortEnv}
  {sig : Signature} {p : Pat} {s : KSort} {vs : Slots}

theorem keys_member {ps : List Pat} {q : Pat} (mem : q ∈ ps) :
    keys q ⊆ keysList ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rw [keysList]
    rcases List.mem_cons.mp mem with eq | tail
    · subst p; exact fun _ h => List.mem_append_left _ h
    · exact fun _ h => List.mem_append_right _ (ih tail h)

theorem child_keys {p q : Pat} (mem : q ∈ children p) : keys q ⊆ keys p := by
  cases p with
  | app _ ps => exact keys_member mem
  | bind _ _ x body =>
    rw [children] at mem
    have eq := List.mem_singleton.mp mem
    subst q
    exact fun _ h => .tail x h
  | un _ _ body | test _ _ _ body =>
    rw [children] at mem
    have eq := List.mem_singleton.mp mem
    subst q
    exact List.Subset.refl _
  | bin _ _ a b | cmp _ _ _ a b =>
    rw [children] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact fun _ h => List.mem_append_left _ h
    · have eq := List.mem_singleton.mp tail
      subst q
      exact fun _ h => List.mem_append_right _ h
  | _ => simp [children] at mem

theorem ground_result (bounds : ProfileBounds V) (vs : Slots) (σ : SortEnv)
    (out : Result V p s) : Result V (ground vs σ p) (s.subst σ) := by
  cases p with
  | app h ps =>
    obtain ⟨ts, prof⟩ := out
    exact ⟨_, prof.subst bounds σ⟩
  | lit _ => contradiction
  | var x =>
    have eq : x.ty = s := Option.some.inj out
    subst s
    rfl
  | top t | bot t | un _ t _ | bin _ t _ _ | bind _ t _ _
      | cmp _ _ t _ _ | test _ _ t _ | dv t _ =>
    have eq : t = s := Option.some.inj out
    subst s
    rfl

private theorem ground_args {ps : List Pat} {ts : List KSort} (bounds : ProfileBounds V)
    (vs : Slots) (σ : SortEnv) (args : Arguments V ps ts) :
    Arguments V (groundList vs σ ps) (KSort.substList σ ts) := by
  induction args with
  | nil => exact .nil
  | cons head _ ih => exact .cons (ground_result bounds vs σ head) ih

private theorem ground_node (inst : Written.Instance sig V params σ)
    (vs : Slots) (ok : TypingRule V params p) : TypingRule V [] (ground vs σ p) := by
  have here : (ground vs σ p).localSorts = p.localSorts.map (KSort.subst σ) := by
    cases p with
    | app h ps => exact KSort.substList_map σ h.sorts
    | _ => rfl
  refine ⟨?_, ?_⟩
  · rw [here, List.forall_mem_map]
    exact fun t ht => (sortOK_iff inst.presents [] _).mp (inst.sort (ok.1 t ht))
  · cases p with
    | app h ps =>
      obtain ⟨ts, t, prof, args⟩ := ok.2
      exact ⟨_, _, prof.subst inst.bounds σ, ground_args inst.bounds vs σ args⟩
    | bind op t x q =>
      exact ⟨⟨ok.2.1.1, fun h => congrArg (KSort.subst σ) (ok.2.1.2 h)⟩,
        ground_result inst.bounds vs σ ok.2.2⟩
    | un _ _ _ | test _ _ _ _ => exact ground_result inst.bounds vs σ ok.2
    | bin _ _ _ _ | cmp _ _ _ _ _ =>
      exact ⟨ground_result inst.bounds vs σ ok.2.1, ground_result inst.bounds vs σ ok.2.2⟩
    | _ => exact trivial

private theorem ground_children (vs : Slots) (σ : SortEnv) (p : Pat) :
    children (ground vs σ p) = (children p).map (ground vs σ) := by
  cases p with
  | app h ps => exact groundList_map vs σ ps
  | _ => rfl

private theorem ground_nodes (inst : Written.Instance sig V params σ)
    (vs : Slots) {e : List Var} (nodes : Under (fun _ => TypingRule V params) e p) :
    ∀ a, Under (fun _ => TypingRule V []) a (ground vs σ p) := by
  induction nodes with
  | node head _ ih =>
    intro a
    refine .node (ground_node inst vs head) ?_
    rw [ground_children, List.forall_mem_map]
    exact fun q hq => ih q hq _

private theorem ground_binding (inst : Written.Instance sig V params σ)
    {e : List Var} (nodes : Under (fun _ => TypingRule V params) e p) :
    keys p ⊆ vs → ∀ a : List Var, a ⊆ vs → Under (BindingRule []) (a.map (slot vs σ)) (ground vs σ p) := by
  induction nodes with
  | @node e p head _ ih =>
    intro support a inside
    refine .node ⟨?_, ?_⟩ ?_
    · exact fun t ht => ((ground_node inst vs head).1 t ht).parameters
    · cases p with
      | var x =>
        change ∀ y, Nearest (a.map (slot vs σ)) (slot vs σ x) y → y.ty = (slot vs σ x).ty
        intro y near
        have found := (nearest_iff _ _ _).mpr near
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
        have eq := slot_name (σ := σ) (x := x) (support (.head _)) (inside hz) near.1.1
        subst z
        rfl
      | _ => exact trivial
    · have extended : enter a p ⊆ vs := by
        cases p with
        | bind _ _ x q =>
          intro v hv
          rcases List.mem_cons.mp hv with rfl | old
          · exact support (.head _)
          · exact inside old
        | _ => exact inside
      have eq : enter (a.map (slot vs σ)) (ground vs σ p) =
          (enter a p).map (slot vs σ) := by cases p <;> rfl
      rw [eq, ground_children, List.forall_mem_map]
      exact fun q hq => ih q hq (List.Subset.trans (child_keys hq) support) _ extended

/-- Collision-safe materialization produces a checked ground-sort pattern. -/
theorem ground_typed (inst : Written.Instance sig V params σ)
    (ok : Typed V params p s) (support : keys p ⊆ vs) :
    Typed V [] (ground vs σ p) (s.subst σ) :=
  ⟨ground_binding inst ok.2.1 support [] (fun _ h => by cases h),
    ground_nodes inst vs ok.2.1 [], ground_result inst.bounds vs σ ok.2.2⟩

end KoreLean.Schemas

namespace KoreLean.Schemas

variable {M : Model} {sig : Signature} {vs : Slots} {σ : SortEnv}
  {η ρ : Valuation M} {x : Var}

/-- The same assignment, once on the schema and once on the materialized syntax.
    Tracking both components makes this stable under every kind of binder. -/
def Related (vs : Slots) (σ : SortEnv) (η ρ : Valuation M) : Prop :=
  ∀ v ∈ vs, η.elem v = ρ.elem (slot vs σ v) ∧ η.sets v = ρ.sets (slot vs σ v)

namespace Related

theorem put (h : Related vs σ η ρ) (hx : x ∈ vs) (u : M.Val) :
    Related vs σ (η.put x u) (ρ.put (slot vs σ x) u) := by
  intro v hv
  by_cases eq : v = x
  · subst v
    simp [Valuation.put, (h x hx).2]
  · have different : slot vs σ v ≠ slot vs σ x :=
      fun same => eq (slot_name (σ := σ) hv hx (congrArg Var.name same))
    simp [Valuation.put, eq, different, (h v hv).1, (h v hv).2]

theorem putSet (h : Related vs σ η ρ) (hx : x ∈ vs) (u : Region M.Val) :
    Related vs σ (η.putSet x u) (ρ.putSet (slot vs σ x) u) := by
  intro v hv
  by_cases eq : v = x
  · subst v
    simp [Valuation.putSet, (h x hx).1]
  · have different : slot vs σ v ≠ slot vs σ x :=
      fun same => eq (slot_name (σ := σ) hv hx (congrArg Var.name same))
    simp [Valuation.putSet, eq, different, (h v hv).1, (h v hv).2]

def pull (vs : Slots) (σ : SortEnv) (ρ : Valuation M) : Valuation M :=
  ⟨fun v => ρ.elem (slot vs σ v), fun v => ρ.sets (slot vs σ v)⟩

theorem from_ground (vs : Slots) (σ : SortEnv) (sorted : ρ.Sorted sig KSort.var) :
    ∃ η : Valuation M, η.Sorted sig σ ∧ Related vs σ η ρ := by
  refine ⟨pull vs σ ρ, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
  intro v hv
  have valid : sig.sortOK [] ((slot vs σ v).ty.subst KSort.var) = true := by
    rw [KSort.subst_id]
    exact hv
  have values := sorted (slot vs σ v) valid
  rw [KSort.subst_id] at values
  exact values

/-- Recover an original coordinate if one was assigned this name.
    Unused variable values can be supplied from the original valuation,
    since their indexed sort is already ground. -/
private def back (vs : Slots) (σ : SortEnv) (v : Var) : Var :=
  (vs.find? (fun x => slot vs σ x == v)).getD v

private theorem back_slot (σ : SortEnv) (hx : x ∈ vs) :
    back vs σ (slot vs σ x) = x := by
  unfold back
  cases hit : vs.find? (fun y => slot vs σ y == slot vs σ x) with
  | none =>
    have no := List.find?_eq_none.mp hit x hx
    simp at no
  | some y =>
    have found := List.find?_some hit
    have eq : slot vs σ y = slot vs σ x := eq_of_beq found
    exact slot_name (σ := σ) (List.mem_of_find?_eq_some hit) hx (congrArg Var.name eq)

private theorem back_ty (vs : Slots) (σ : SortEnv) {v : Var}
    (ok : sig.sortOK [] v.ty = true) : (back vs σ v).ty.subst σ = v.ty := by
  unfold back
  cases hit : vs.find? (fun x => slot vs σ x == v) with
  | none => exact KSort.subst_ground σ v.ty (sig.sortOK_ground _ ok)
  | some x =>
    have found := List.find?_some hit
    have eq : slot vs σ x = v := eq_of_beq found
    exact congrArg Var.ty eq

theorem to_ground (vs : Slots) (sorted : η.Sorted sig σ) :
    ∃ ρ : Valuation M, ρ.Sorted sig KSort.var ∧ Related vs σ η ρ := by
  refine ⟨⟨fun v => η.elem (back vs σ v), fun v => η.sets (back vs σ v)⟩, ?_, ?_⟩
  · intro v hv
    rw [KSort.subst_id] at hv ⊢
    have ty := back_ty vs σ hv
    have values := sorted (back vs σ v) (by rw [ty]; exact hv)
    rw [ty] at values
    exact values
  · intro v hv
    change η.elem v = η.elem (back vs σ (slot vs σ v)) ∧ η.sets v = η.sets (back vs σ (slot vs σ v))
    rw [back_slot σ hv]
    exact ⟨rfl, rfl⟩

end Related
end KoreLean.Schemas

namespace KoreLean.Schemas

variable {M : Model} {vs : Slots} {σ : SortEnv}

namespace Related

mutual
  /-- The two syntax trees denote equal regions under related valuations.
      No model law is needed. In particular μ and ν use exactly the same
      operator after transporting the updated set variable. -/
  theorem denote {η ρ : Valuation M} (h : Related vs σ η ρ)
      (p : Pat) (support : keys p ⊆ vs) :
      M.denote σ η p = M.denote KSort.var ρ (ground vs σ p) := by
    cases p with
    | var x =>
      obtain ⟨elem, sets⟩ := h x (support (.head _))
      have kind : (slot vs σ x).isSet = x.isSet := rfl
      simp only [ground, Model.denote, elem, sets, kind]
    | bot _ | lit _ => rfl
    | top _ | dv _ _ => simp only [ground, Model.denote, KSort.subst_id]
    | app f ps =>
      have children := denoteArgs h ps support
      simp only [ground, Model.denote, Head.subst_id, children]
    | un _ _ p | test _ _ _ p =>
      have child := denote h p support
      simp only [ground, Model.denote, KSort.subst_id, child]
    | bin _ _ p q | cmp _ _ _ p q =>
      rw [keys] at support
      have left := denote h p (fun _ mem => support (List.mem_append_left _ mem))
      have right := denote h q (fun _ mem => support (List.mem_append_right _ mem))
      simp only [ground, Model.denote, KSort.subst_id, left, right]
    | bind op s x p =>
      rw [keys] at support
      have hx : x ∈ vs := support (.head _)
      have rest : keys p ⊆ vs := fun _ h => support (.tail _ h)
      have ty : (slot vs σ x).ty = x.ty.subst σ := rfl
      cases op with
      | ex | all =>
        have child := fun v : M.Val => denote (h.put hx v) p rest
        simp only [ground, Model.denote, Model.quantify, KSort.subst_id, ty, child]
      | mu | nu =>
        have child := fun a : Region M.Val => denote (h.putSet hx a) p rest
        simp only [ground, Model.denote, Model.quantify, KSort.subst_id, ty, child]

  theorem denoteArgs {η ρ : Valuation M} (h : Related vs σ η ρ)
      (ps : List Pat) (support : keysList ps ⊆ vs) :
      M.denoteArgs σ η ps = M.denoteArgs KSort.var ρ (groundList vs σ ps) := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [keysList] at support
      have head := denote h p (fun _ mem => support (List.mem_append_left _ mem))
      have tail := denoteArgs h ps (fun _ mem => support (List.mem_append_right _ mem))
      simp only [groundList, Model.denoteArgs, head, tail]
end

end Related

/-- Preserve all three observations with the same assignment. Matching,
    blocking and successor information must not be recombined across
    unrelated valuations. -/
structure Observes (M : Model) (σ : SortEnv) (r : Rule) (i : Instance)
    (η ρ : Valuation M) : Prop where
  lhs : M.denote σ η r.lhs = M.denotes ρ i.lhs
  rhs : M.denote σ η r.rhs = M.denotes ρ i.rhs
  blocker : M.denote σ η (beforeEnsures r.post r.rhs) = M.denotes ρ i.blocker

theorem observations {pick : Assignment} {η ρ : Valuation M} {r : Rule} {t : KSort}
    (h : Related (slots r) (assign pick t r) η ρ) :
    Observes M (assign pick t r) r (renamedAt pick t r) η ρ :=
  ⟨h.denote _ (supports r).1, h.denote _ (supports r).2.1, h.denote _ (supports r).2.2⟩

variable {req : Request} {r : Rule} {t : KSort} {rs : List Rule} {pick : Assignment}

theorem materialize_to {sig : Signature} {η : Valuation M}
    (sorted : η.Sorted sig (assign pick t r)) :
    ∃ ρ : Valuation M, ρ.Sorted sig KSort.var ∧
      Observes M (assign pick t r) r (materializeAt pick t r) η ρ := by
  by_cases same : r.params = [] ∧ r.ty = t
  · rw [assign_self same] at sorted
    rw [assign_self same, materializeAt_plain same]
    exact ⟨η, sorted, rfl, rfl, rfl⟩
  rw [materializeAt_renamed same]
  obtain ⟨ρ, typed, rel⟩ := Related.to_ground (slots r) sorted
  exact ⟨ρ, typed, observations rel⟩

theorem materialize_from {sig : Signature} {ρ : Valuation M} (sorted : ρ.Sorted sig KSort.var) :
    ∃ η : Valuation M, η.Sorted sig (assign pick t r) ∧
      Observes M (assign pick t r) r (materializeAt pick t r) η ρ := by
  by_cases same : r.params = [] ∧ r.ty = t
  · rw [assign_self same, materializeAt_plain same]
    exact ⟨ρ, sorted, rfl, rfl, rfl⟩
  rw [materializeAt_renamed same]
  obtain ⟨η, typed, rel⟩ := Related.from_ground (slots r) (assign pick t r) sorted
  exact ⟨η, typed, observations rel⟩

/-- Every closed assignment that reproduces the requested sort
    materializes to a well-typed row. -/
theorem materializeAt_valid (valid : P1.Answerable req) (source : r ∈ req.signature.rules)
    (groundEnv : GroundEnv req.signature r.params (assign pick t r))
    (eq : r.ty.subst (assign pick t r) = t) : (materializeAt pick t r).Valid req := by
  have wf := ((P1.Spec.answerable_iff req).mp valid).text
  have inst : Written.Instance req.signature (req.definition.Visible req.root) r.params
      (assign pick t r) :=
    ⟨wf.requestPresents req, wf.profileBounds req.root, groundEnv⟩
  have checked := source_checked valid source
  refine ⟨(inst.presents.text _).mp (Signature.mem_axioms.mp (rule_origin source)), ?_⟩
  by_cases same : r.params = [] ∧ r.ty = t
  · rw [materializeAt_plain same]
    rw [same.1, same.2] at checked
    exact checked
  rw [materializeAt_renamed same]
  have left := ground_typed inst checked.lhs (supports r).1
  have right := ground_typed inst checked.rhs (supports r).2.1
  have gate := ground_typed inst checked.guard (supports r).2.2
  rw [eq] at left right gate
  exact ⟨left, right, gate⟩

theorem materialize_valid (valid : P1.Answerable req) (ok : select req.signature t = some rs)
    (mem : r ∈ rs) : (materialize t r).Valid req := by
  obtain ⟨source, groundEnv, eq⟩ := selected ok mem
  exact materializeAt_valid valid source groundEnv eq

theorem compile_valid (valid : P1.Answerable req) {entries : List Instance}
    (ok : compile req.signature t = some entries) :
    entries.length ≤ req.signature.rules.length ∧ ∀ i ∈ entries,
      i.sort = t ∧ i.Valid req := by
  unfold compile at ok
  obtain ⟨rs, prepared, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [List.length_map, List.forall_mem_map]
  exact ⟨bounded prepared, fun _ h => ⟨rfl, materialize_valid valid prepared h⟩⟩

end KoreLean.Schemas

namespace KoreLean.Schemas

/-- Exact finite semantics of the materialized patterns, where the
    requested sort leaves each rule one assignment. A client needs
    the selected request and successful computation. No satisfaction,
    uniqueness or determinism hypothesis enters compilation. -/
structure Compiled (w : Frame) (t : KSort) where
  rows : List Instance
  request : Request
  valid : P1.Answerable request
  scope : w.sig = request.signature
  built : compile w.sig t = some rows
  exact : ∀ r ∈ w.sig.rules, agrees t r = true → determines r = true ∨ sole w.sig t = true

namespace Compiled

variable {w : Frame} {t : KSort} {r : Rule} {σ : SortEnv}
  {η ρ : Valuation w.M} {x y : w.M.Val}

def Match (a : Compiled w t) (r : Rule) (ρ : Valuation w.M) (x : w.M.Val) : Prop :=
  ∃ i ∈ a.rows, i.source = r ∧ ρ.Sorted w.sig KSort.var ∧ w.M.denotes ρ i.lhs x

def Applies (a : Compiled w t) (r : Rule) (x : w.M.Val) : Prop :=
  ∃ i ∈ a.rows, i.source = r ∧ ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧
    w.M.denotes ρ i.lhs x ∧ (w.choice Point.blocking.key = "applied-blocks" ∨
      Inhabits (w.M.denotes ρ i.blocker))

def Enabled (a : Compiled w t) (r : Rule) (x : w.M.Val) : Prop :=
  a.Applies r x ∧ ∀ i ∈ a.rows, w.priority i.source < w.priority r → ¬ a.Applies i.source x

def Transition (a : Compiled w t) (x y : w.M.Val) : Prop :=
  ∃ i ∈ a.rows, a.Enabled i.source x ∧ ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧
    w.M.denotes ρ i.lhs x ∧ w.M.denotes ρ i.rhs y

def Final (a : Compiled w t) (x : w.M.Val) : Prop :=
  ∀ i ∈ a.rows, ¬ a.Applies i.source x

def Positive (a : Compiled w t) : Prop :=
  ∀ i ∈ a.rows, ∀ x (ρ : Valuation w.M), a.Enabled i.source x → ρ.Sorted w.sig KSort.var →
    w.M.denotes ρ i.lhs x → Inhabits (w.M.denotes ρ i.rhs) →
    ∃ y, w.M.step t x y ∧ w.M.denotes ρ i.rhs y

def UniqueResults (a : Compiled w t) : Prop :=
  ∀ i ∈ a.rows, ∀ x (ρ : Valuation w.M), a.Enabled i.source x → ρ.Sorted w.sig KSort.var →
    w.M.denotes ρ i.lhs x →
    ∀ y z, w.M.denotes ρ i.rhs y → w.M.denotes ρ i.rhs z → y = z

variable (a : Compiled w t)

theorem valid_rows :
    a.rows.length ≤ w.sig.rules.length ∧ ∀ i ∈ a.rows, i.sort = t ∧ i.Valid a.request := by
  have ok := a.built
  rw [a.scope] at ok ⊢
  exact compile_valid a.valid ok

/-- Every original match has one ground-sort match preserving the
    entire RHS and blocker regions simultaneously. -/
theorem emit (matched : w.MatchAt t r σ η x) :
    materialize t r ∈ a.rows ∧ ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧
      w.M.denotes ρ (materialize t r).lhs x ∧ Observes w.M σ r (materialize t r) η ρ := by
  have built := a.built
  unfold compile at built
  obtain ⟨rs, ok, eq⟩ := Option.map_eq_some_iff.mp built
  let table : Table w t := ⟨rs, a.request, a.valid, a.scope, ok, a.exact⟩
  obtain ⟨hit, same⟩ := table.match_of matched
  obtain ⟨ρ, sorted, obs⟩ := materialize_to (r := r) (t := t) hit.2.1
  have left := hit.2.2
  rw [obs.lhs] at left
  refine ⟨?_, ρ, sorted, left, (same.lhs η).trans obs.lhs,
    (same.rhs η).trans obs.rhs, (same.blocker η).trans obs.blocker⟩
  rw [← eq]
  exact List.mem_map.mpr ⟨r, hit.1, rfl⟩

/-- Use the *particular* row in a schedule. This matters when
    comparing its blocker and target with a single source match. -/
theorem emit_at {i : Instance} (mem : i ∈ a.rows) (matched : w.MatchAt t i.source σ η x) :
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧ w.M.denotes ρ i.lhs x ∧
      Observes w.M σ i.source i η ρ := by
  have hit := (a.emit matched).2
  rw [(compiled_row a.built mem).2.2] at hit
  exact hit

/-- Every match of a returned row is realized by a single sorted
    valuation of the actual source rule, at its canonical assignment. -/
theorem recover {i : Instance} (mem : i ∈ a.rows) (sorted : ρ.Sorted w.sig KSort.var)
    (hit : w.M.denotes ρ i.lhs x) :
    ∃ η : Valuation w.M, w.MatchAt t i.source (env t i.source) η x ∧
      Observes w.M (env t i.source) i.source i η ρ := by
  have built := a.built
  unfold compile at built
  obtain ⟨rs, ok, eq⟩ := Option.map_eq_some_iff.mp built
  rw [← eq] at mem
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  obtain ⟨source, valid, config⟩ := selected ok hr
  obtain ⟨η, typed, obs⟩ := materialize_from (r := r) (t := t) sorted
  rw [← obs.lhs] at hit
  exact ⟨η, ⟨source, valid, config, typed, hit⟩, obs⟩

theorem match_iff (r : Rule) (x : w.M.Val) :
    (∃ ρ, a.Match r ρ x) ↔ ∃ σ η, w.MatchAt t r σ η x := by
  constructor
  · rintro ⟨_, i, mem, rfl, sorted, hit⟩
    obtain ⟨η, m, _⟩ := a.recover mem sorted hit
    exact ⟨_, η, m⟩
  · rintro ⟨_, _, m⟩
    obtain ⟨mem, ρ, sorted, hit, _⟩ := a.emit m
    exact ⟨ρ, _, mem, rfl, sorted, hit⟩

theorem applies_iff (r : Rule) (x : w.M.Val) :
    a.Applies r x ↔ w.Applies t r x := by
  constructor
  · rintro ⟨i, mem, rfl, ρ, sorted, hit, blocks⟩
    obtain ⟨η, m, obs⟩ := a.recover mem sorted hit
    rw [← obs.blocker] at blocks
    exact ⟨_, η, m, blocks⟩
  · rintro ⟨_, _, m, blocks⟩
    obtain ⟨mem, ρ, sorted, hit, obs⟩ := a.emit m
    rw [obs.blocker] at blocks
    exact ⟨_, mem, rfl, ρ, sorted, hit, blocks⟩

theorem enabled_iff (r : Rule) (x : w.M.Val) :
    a.Enabled r x ↔ w.Enabled t r x := by
  constructor
  · rintro ⟨app, best⟩
    refine ⟨(a.applies_iff r x).mp app, ?_⟩
    intro b lt active
    have other := (a.applies_iff b x).mpr active
    obtain ⟨i, mem, eq, _⟩ := other
    exact best i mem (by rw [eq]; exact lt) ((a.applies_iff i.source x).mpr (by rw [eq]; exact active))
  · rintro ⟨app, best⟩
    exact ⟨(a.applies_iff r x).mpr app,
      fun i _ lt other => best i.source lt ((a.applies_iff i.source x).mp other)⟩

end Compiled
end KoreLean.Schemas

/-! Rows of one rule at several closed assignments. Where the requested
    sort leaves a parameter open and the closed sorts are listed, the
    rows at every choice together stand for the rule. -/

namespace KoreLean.Schemas

/-- A row built at one closed assignment of its source rule. -/
structure Member (sig : Signature) (t : KSort) (i : Instance) : Prop where
  source : i.source ∈ sig.rules
  closed : GroundEnv sig i.source.params (assign i.pick t i.source)
  config : i.source.ty.subst (assign i.pick t i.source) = t
  built : materializeAt i.pick t i.source = i

variable {sig : Signature} {t : KSort} {i : Instance} {r : Rule} {σ : SortEnv}
  {cs : List KSort}

namespace Member

theorem sort (m : Member sig t i) : i.sort = t := (congrArg Instance.sort m.built).symm

theorem env (m : Member sig t i) : i.env = assign i.pick t i.source := by
  unfold Instance.env
  rw [m.sort]

theorem of_compiled {rows : List Instance} (ok : compile sig t = some rows) (mem : i ∈ rows) :
    Member sig t i ∧ i.pick = [] := by
  unfold compile at ok
  obtain ⟨rs, selectedAt, rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
  obtain ⟨source, closed, config⟩ := selected selectedAt hr
  exact ⟨⟨source, closed, config, rfl⟩, rfl⟩

theorem valid {req : Request} (m : Member req.signature t i) (ok : P1.Answerable req) :
    i.Valid req := by
  have built := materializeAt_valid ok m.source m.closed m.config
  rw [m.built] at built
  exact built

variable {w : Frame} {req : Request} {η ρ : Valuation w.M} {x : w.M.Val}

/-- Every match of the row is a match of its source at the row's assignment. -/
theorem recover (m : Member w.sig t i) (sorted : ρ.Sorted w.sig KSort.var)
    (hit : w.M.denotes ρ i.lhs x) :
    ∃ η : Valuation w.M, w.MatchAt t i.source (assign i.pick t i.source) η x ∧
      Observes w.M (assign i.pick t i.source) i.source i η ρ := by
  obtain ⟨η, typed, obs⟩ := materialize_from (pick := i.pick) (r := i.source) (t := t) sorted
  rw [m.built] at obs
  rw [← obs.lhs] at hit
  exact ⟨η, ⟨m.source, m.closed, m.config, typed, hit⟩, obs⟩

private theorem emit_fits (m : Member w.sig t i) (valid : P1.Answerable req)
    (scope : w.sig = req.signature) (matched : w.MatchAt t i.source σ η x)
    (fits : ∀ n ∈ i.source.params, assign i.pick t i.source n = σ n) :
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧ w.M.denotes ρ i.lhs x ∧
      Observes w.M σ i.source i η ρ := by
  obtain ⟨source, ground, eq, sorted, left⟩ := matched
  have closed := m.closed
  rw [scope] at source closed
  have cov : Covers req.signature w.M (assign i.pick t i.source) i.source σ :=
    covers_at valid source closed eq fits
  rw [← scope] at cov
  obtain ⟨ρ, typed, obs⟩ := materialize_to (cov.sorted η sorted)
  rw [m.built] at obs
  rw [cov.lhs η, obs.lhs] at left
  exact ⟨ρ, typed, left, (cov.lhs η).trans obs.lhs, (cov.rhs η).trans obs.rhs,
    (cov.blocker η).trans obs.blocker⟩

/-- A rule whose configuration sort names every sort name it writes
    grounds to the same row at every matching assignment. -/
private theorem emit_bound (m : Member w.sig t i) (matched : w.MatchAt t i.source σ η x)
    (params : i.source.params ≠ []) (tight : bound i.source = true) :
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧ w.M.denotes ρ i.lhs x ∧
      Observes w.M σ i.source i η ρ := by
  obtain ⟨_, _, eq, sorted, left⟩ := matched
  obtain ⟨ρ, typed, rel⟩ := Related.to_ground (slots i.source) sorted
  have agree : ∀ n, (names i.source.ty).contains n = true →
      σ n = assign i.pick t i.source n := fun n mem =>
    ((assign_named i.pick t i.source (List.contains_iff_mem.mp mem)).trans
      (Schemas.recover eq (List.contains_iff_mem.mp mem))).symm
  simp only [bound, Bool.and_eq_true] at tight
  have built := m.built
  rw [materializeAt_renamed (fun both => params both.1)] at built
  have lhs : i.lhs = ground (slots i.source) σ i.source.lhs :=
    (congrArg Instance.lhs built).symm.trans (ground_within agree tight.1.1).symm
  have rhs : i.rhs = ground (slots i.source) σ i.source.rhs :=
    (congrArg Instance.rhs built).symm.trans (ground_within agree tight.1.2).symm
  have blocker : i.blocker = ground (slots i.source) σ (beforeEnsures i.source.post i.source.rhs) :=
    (congrArg Instance.blocker built).symm.trans (ground_within agree tight.2).symm
  have obs : Observes w.M σ i.source i η ρ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [lhs]; exact rel.denote _ (supports i.source).1
    · rw [rhs]; exact rel.denote _ (supports i.source).2.1
    · rw [blocker]; exact rel.denote _ (supports i.source).2.2
  rw [obs.lhs] at left
  exact ⟨ρ, typed, left, obs⟩

/-- Every match of the source at an assignment the row fits is a match
    of the row, with the same right side and blocker. -/
theorem emit (m : Member w.sig t i) (valid : P1.Answerable req) (scope : w.sig = req.signature)
    (matched : w.MatchAt t i.source σ η x)
    (fits : bound i.source = true ∨ ∀ n ∈ i.source.params, assign i.pick t i.source n = σ n) :
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧ w.M.denotes ρ i.lhs x ∧
      Observes w.M σ i.source i η ρ := by
  rcases fits with tight | fits
  · by_cases params : i.source.params = []
    · exact m.emit_fits valid scope matched fun n mem => by
        rw [params] at mem
        exact absurd mem List.not_mem_nil
    · exact m.emit_bound matched params tight
  · exact m.emit_fits valid scope matched fits

/-- A row whose requested sort leaves no choice fits every match. -/
theorem fits_exact (m : Member sig t i) (plain : i.pick = [])
    (exact : (determines i.source = true ∨ sole sig t = true) ∨ bound i.source = true)
    (ground : GroundEnv sig i.source.params σ) (matchSort : i.source.ty.subst σ = t) :
    i.Fits σ := by
  rcases exact with exact | tight
  · refine .inr fun n mem => ?_
    rw [m.env, plain]
    exact exact_fits exact ground matchSort n mem
  · exact .inl tight

end Member

theorem picks_mem (σ : SortEnv) : ∀ ns : List String, (∀ n ∈ ns, σ n ∈ cs) →
    ns.map (fun n => (n, σ n)) ∈ picks cs ns
  | [], _ => List.mem_singleton.mpr rfl
  | n :: ns, all =>
    List.mem_flatMap.mpr ⟨σ n, all n (.head _),
      List.mem_map.mpr ⟨_, picks_mem σ ns (fun m h => all m (.tail _ h)), rfl⟩⟩

theorem lookup_graph (σ : SortEnv) (ns : List String) {n : String} (mem : n ∈ ns) :
    (ns.map fun x => (x, σ x)).lookup n = some (σ n) := by
  induction ns with
  | nil => exact absurd mem List.not_mem_nil
  | cons a ns ih =>
    by_cases eq : n = a
    · subst a
      simp
    · have later : n ∈ ns := (List.mem_cons.mp mem).resolve_left eq
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr eq, ih later]

theorem members_member (source : r ∈ sig.rules) (mem : i ∈ members sig cs t r) :
    Member sig t i ∧ i.source = r := by
  obtain ⟨pick, kept, rfl⟩ := List.mem_map.mp mem
  have checked := (List.mem_filter.mp kept).2
  simp only [Bool.and_eq_true, List.all_eq_true] at checked
  exact ⟨⟨source, checked.2,
    (assign_type pick t r).trans ((assign_type [] t r).symm.trans (eq_of_beq checked.1)), rfl⟩, rfl⟩

/-- The rows at every choice leave no closed matching assignment out. -/
theorem members_cover (all : closed sig = some cs) (ground : GroundEnv sig r.params σ)
    (matchSort : r.ty.subst σ = t) : ∃ i ∈ members sig cs t r, i.Fits σ := by
  have fits : ∀ n ∈ r.params, assign ((loose r).map fun n => (n, σ n)) t r n = σ n := by
    intro n mem
    by_cases named : n ∈ names r.ty
    · exact (assign_named _ t r named).trans (recover matchSort named)
    · have free : n ∈ loose r := List.mem_filter.mpr ⟨mem, by simpa using named⟩
      have chosen : assign ((loose r).map fun n => (n, σ n)) t r n =
          (((loose r).map fun n => (n, σ n)).lookup n).getD t := ite_eq_left ⟨mem, named⟩
      rw [chosen, lookup_graph σ _ free]
      rfl
  refine ⟨materializeAt ((loose r).map fun n => (n, σ n)) t r,
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨picks_mem σ _ ?_, ?_⟩, rfl⟩, .inr fits⟩
  · exact fun n hn => closed_mem all (ground n (List.mem_filter.mp hn).1)
  · simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨(agrees_iff t r).mpr ⟨σ, matchSort⟩, fun n mem => by rw [fits n mem]; exact ground n mem⟩

end KoreLean.Schemas
