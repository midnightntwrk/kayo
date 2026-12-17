import KoreLean.Schemas.Selection
import KoreLean.Proofs.EquationCandidate
import KoreLean.Proofs.Rules
import KoreLean.Proofs.Requirement

/-! Specialization in the selected signature. P1 is preserved for the
    instantiated patterns, including lexical binding at nested binders. -/

namespace KoreLean.Schemas
open P1.Spec

variable {V : P1.Spec.Context} {params : List String} {σ : SortEnv}
  {sig : Signature} {p : Pat} {s : KSort}

private theorem grounded (ok : Parameters params s)
    (ground : ∀ n ∈ params, Parameters [] (σ n)) : Parameters [] (s.subst σ) := by
  unfold Parameters at ok ground ⊢
  induction ok with
  | var h => exact ground _ h
  | app _ _ ih =>
    rw [KSort.subst, KSort.substList_map]
    exact .app trivial (List.forall_mem_map.mpr ih)

/-- Binder resolution looks at kind and name. Grounding their sorts
    preserves that lookup and the equality of the two selected sorts. -/
theorem nearest {e : List Var} {x : Var} (σ : SortEnv)
    (check : ∀ y, Nearest e x y → y.ty = x.ty) :
    ∀ y, Nearest (e.map (fun v => v.subst σ)) (x.subst σ) y → y.ty = (x.subst σ).ty := by
  intro y near
  have read := (nearest_iff _ _ _).mpr near
  rw [List.find?_map] at read
  change (e.find? (Var.sameName x)).map (fun v => v.subst σ) = some y at read
  obtain ⟨z, found, rfl⟩ := Option.map_eq_some_iff.mp read
  exact congrArg (KSort.subst σ) (check z ((nearest_iff _ _ _).mp found))

private theorem localSorts (σ : SortEnv) (p : Pat) :
    (p.instantiate σ).localSorts = p.localSorts.map (KSort.subst σ) := by
  cases p with
  | app h ps => exact KSort.substList_map σ h.sorts
  | _ => rfl

private theorem children_map (σ : SortEnv) (p : Pat) :
    children (p.instantiate σ) = (children p).map (fun q => q.instantiate σ) := by
  cases p with
  | app h ps => rw [Pat.instantiate_app] <;> rfl
  | bind op t v q => rw [Pat.instantiate_bind] <;> rfl
  | _ => rfl

private theorem enter_map (σ : SortEnv) (e : List Var) (p : Pat) :
    enter (e.map (fun v => v.subst σ)) (p.instantiate σ) = (enter e p).map (fun v => v.subst σ) := by
  cases p <;> rfl

theorem binding (inst : Written.Instance sig V params σ)
    {e : List Var} (bound : Under (BindingRule params) e p) :
    Under (BindingRule []) (e.map (fun v => v.subst σ)) (p.instantiate σ) := by
  have ground : ∀ n ∈ params, Parameters [] (σ n) :=
    fun n hn => ((sortOK_iff inst.presents [] _).mp (inst.ground n hn)).parameters
  induction bound with
  | @node e p check _ ih =>
    refine .node ⟨?_, ?_⟩ ?_
    · rw [localSorts, List.forall_mem_map]
      exact fun t ht => grounded (check.1 t ht) ground
    · cases p with
      | var x => exact nearest (x := x) (e := e) σ check.2
      | _ => exact trivial
    · rw [children_map, List.forall_mem_map, enter_map]
      exact ih

theorem typed (inst : Written.Instance sig V params σ) (ok : Typed V params p s) :
    Typed V [] (p.instantiate σ) (s.subst σ) :=
  ⟨binding inst ok.1, nodes_instantiate inst ok.2.1, ok.2.2.instantiate inst.bounds σ⟩

/-- A value-level statement convenient for clients with the Boolean P1
    check. In particular, the source definition itself need not be rebuilt. -/
theorem grounded_pattern (inst : Written.Instance sig V params σ)
    (ok : P1.patternOK sig params p = true) (out : sig.result? p = some s) :
    P1.patternOK sig [] (p.instantiate σ) = true ∧
    sig.result? (p.instantiate σ) = some (s.subst σ) := by
  have pr := inst.presents
  obtain ⟨_, bindings, nodes, _⟩ := (typed_iff pr _ _).mp ok
  have grounded := typed inst (s := s) ⟨bindings, nodes, (result_iff pr _ _).mp out⟩
  exact ⟨(typed_iff pr _ _).mpr ⟨_, grounded⟩, (result_iff pr _ _).mpr grounded.2.2⟩

end KoreLean.Schemas

namespace KoreLean.Schemas
open P1.Spec

variable {V : P1.Spec.Context} {params : List String} {p : Pat} {s : KSort}
  {req : Request} {r : Rule} {t : KSort} {rs : List Rule}

/-- Carry both judgments down an existential before removing a postcondition.
    Its binder still scopes over the entire remaining subpattern. -/
private theorem strip (side : Option Bool) {s : KSort} (p : Pat) (e a : List Var)
    (bind : Under (BindingRule params) e p)
    (nodes : Under (fun _ => TypingRule V params) a p)
    (out : Result V p s) :
    Under (BindingRule params) e (beforeEnsures side p) ∧
    Under (fun _ => TypingRule V params) a (beforeEnsures side p) ∧
    Result V (beforeEnsures side p) s := by
  cases p with
  | bind op u x p =>
    cases op with
    | ex =>
      cases bind with
      | node head kids =>
        cases nodes with
        | node rule parts =>
          have child := strip side (s := u) p (x :: e) (x :: a) (kids p (.head _)) (parts p (.head _))
            rule.2.2
          rw [beforeEnsures]
          refine ⟨.node head ?_, .node ⟨rule.1, rule.2.1, child.2.2⟩ ?_, out⟩
          · rw [children, List.forall_mem_singleton]
            exact child.1
          · rw [children, List.forall_mem_singleton]
            exact child.2.1
    | _ => exact ⟨bind, nodes, out⟩
  | bin op u p q =>
    cases op with
    | conj =>
      rw [beforeEnsures]
      split
      · have eq : u = s := Option.some.inj out
        subst s
        cases bind with
        | node _ kids =>
          cases nodes with
          | node rule parts =>
            exact ⟨kids p (.head _), parts p (.head _), rule.2.1⟩
      · split
        · have eq : u = s := Option.some.inj out
          subst s
          cases bind with
          | node _ kids =>
            cases nodes with
            | node rule parts =>
              exact ⟨kids q (.tail _ (.head _)), parts q (.tail _ (.head _)), rule.2.2⟩
        · exact ⟨bind, nodes, out⟩
    | _ => exact ⟨bind, nodes, out⟩
  | _ => exact ⟨bind, nodes, out⟩

theorem strip_typed {side : Option Bool} (ok : Typed V params p s) :
    Typed V params (beforeEnsures side p) s :=
  strip side p [] [] ok.1 ok.2.1 ok.2.2

structure Checked (V : P1.Spec.Context) (params : List String) (s : KSort)
    (left right blocker : Pat) : Prop where
  lhs : Typed V params left s
  rhs : Typed V params right s
  guard : Typed V params blocker s

theorem source_checked (valid : P1.Answerable req) (source : r ∈ req.signature.rules) :
    Checked (req.definition.Visible req.root) r.params r.ty r.lhs r.rhs
      (beforeEnsures r.post r.rhs) := by
  have ok := (answerable_iff req).mp valid
  have visible := ((ok.text.requestPresents req).text _).mp
    (Signature.mem_axioms.mp (rule_origin source))
  have active : P1.theoryBody r.formula = true := by
    obtain ⟨⟨ps, body, attrs⟩, _, hit⟩ := List.mem_filterMap.mp source
    cases body <;> simp [ruleOf?] at hit
    split at hit <;> simp_all [P1.theoryBody, Rule.formula]
    rw [← hit.2]
    exact hit.1
  obtain ⟨_, bound, typedNodes, _⟩ := ok.axiom_typed visible active
  unfold BoundPattern at bound
  unfold Everywhere at typedNodes
  cases bound with
  | node _ childrenBound =>
    cases typedNodes with
    | node rule childrenTyped =>
      have right : Typed (req.definition.Visible req.root) r.params r.rhs r.ty :=
        ⟨childrenBound r.rhs (.tail _ (.head _)), childrenTyped r.rhs (.tail _ (.head _)),
          rule.2.2⟩
      exact ⟨Rule.lhs_typed source ⟨childrenBound _ (.head _), childrenTyped _ (.head _), rule.2.1⟩,
        right, strip_typed right⟩

def Instance.Valid (req : Request) (i : Instance) : Prop :=
  req.definition.Visible req.root (.ax i.source.formula) ∧
    Checked (req.definition.Visible req.root) [] i.sort i.lhs i.rhs i.blocker

theorem selected_valid (valid : P1.Answerable req) (ok : select req.signature t = some rs)
    (mem : r ∈ rs) : (specialize t r).Valid req := by
  obtain ⟨source, ground, eq⟩ := selected ok mem
  have wf := ((answerable_iff req).mp valid).text
  have inst : Written.Instance req.signature (req.definition.Visible req.root) r.params (env t r) :=
    ⟨wf.requestPresents req, wf.profileBounds req.root, ground⟩
  have checked := source_checked valid source
  refine ⟨(inst.presents.text _).mp (Signature.mem_axioms.mp (rule_origin source)), ?_⟩
  have left := typed inst checked.lhs
  have right := typed inst checked.rhs
  have gate := typed inst checked.guard
  rw [eq] at left right gate
  exact ⟨left, right, gate⟩

theorem system_valid (valid : P1.Answerable req) {entries : List Instance}
    (ok : system req.signature t = some entries) :
    entries.length ≤ req.signature.rules.length ∧ ∀ i ∈ entries,
      i.sort = t ∧ i.Valid req := by
  unfold system at ok
  obtain ⟨rs, prepared, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [List.length_map, List.forall_mem_map]
  exact ⟨bounded prepared, fun _ h => ⟨rfl, selected_valid valid prepared h⟩⟩

end KoreLean.Schemas

/-! Restrict sort assignments while preserving a single valuation of
    the original variables. This handles accidental coincidences of
    free variables after specialization, as well as fixed points. -/

namespace KoreLean.Schemas
open P1.Spec

variable {M : Model} {sig : Signature} {σ τ : SortEnv} {params : List String}
  {V : P1.Spec.Context} {ρ : Valuation M} {r : Rule} {t : KSort}

theorem valuation (sorted : ρ.Sorted sig σ)
    (sub : ∀ n, τ n = σ n ∨ τ n = .var n) : ρ.Sorted sig τ := by
  intro x hx
  have same : x.ty.subst σ = x.ty.subst τ :=
    subst_restrict sub x.ty (sig.sortOK_ground _ hx)
  rw [← same] at hx ⊢
  exact sorted x hx

def Same (M : Model) (σ τ : SortEnv) (p : Pat) : Prop :=
  ∀ η : Valuation M, M.denote σ η p = M.denote τ η p

private theorem args (ps : List Pat) (ih : ∀ p ∈ ps, Same M σ τ p) (η : Valuation M) :
    M.denoteArgs σ η ps = M.denoteArgs τ η ps := by
  induction ps with
  | nil => rfl
  | cons p ps rest =>
    have tail := rest (fun q h => ih q (.tail _ h))
    simp only [Model.denoteArgs, ih p (.head _) η, tail]

private theorem quantify (η : Valuation M) (op : Binder) (s : KSort) (x : Var)
    (body : Valuation M → Region M.Val) (eq : x.ty.subst σ = x.ty.subst τ) :
    M.quantify σ η op s x body = M.quantify τ η op s x body := by
  unfold Model.quantify
  rw [eq]

private theorem same_node (inst : Written.Instance sig V params τ)
    (sub : ∀ n, τ n = σ n ∨ τ n = .var n) (p : Pat)
    (node : TypingRule V params p) (ih : ∀ q ∈ children p, Same M σ τ q) :
    Same M σ τ p := by
  have here : ∀ s ∈ p.localSorts, s.subst σ = s.subst τ :=
    fun s mem => subst_restrict sub s (sig.sortOK_ground _ (inst.sort (node.1 s mem)))
  intro η
  cases p with
  | var _ | lit _ | bot _ => rfl
  | top s | dv s _ => simp only [Model.denote, here s (.head _)]
  | app h ps =>
    have eq : h.subst σ = h.subst τ := by
      unfold Head.subst
      rw [KSort.substList_map, KSort.substList_map]
      exact congrArg (Head.mk h.name) (List.map_congr_left here)
    simp only [Model.denote, eq, args ps ih η]
  | un _ s p =>
    simp only [Model.denote, here s (.head _), ih p (.head _) η]
  | bin _ s p q =>
    simp only [Model.denote, here s (.head _), ih p (.head _) η, ih q (.tail _ (.head _)) η]
  | bind op s x p =>
    have eq : (fun ν : Valuation M => M.denote σ ν p) = (fun ν => M.denote τ ν p) :=
      funext (ih p (.head _))
    rw [Model.denote, Model.denote, eq, here s (.head _)]
    exact quantify η op _ x _ (here x.ty (.tail _ (.head _)))
  | test _ a s p =>
    simp only [Model.denote, here a (.head _), here s (.tail _ (.head _)), ih p (.head _) η]
  | cmp _ _ s p q =>
    simp only [Model.denote, here s (.tail _ (.head _)), ih p (.head _) η, ih q (.tail _ (.head _)) η]

theorem same (inst : Written.Instance sig V params τ)
    (sub : ∀ n, τ n = σ n ∨ τ n = .var n)
    {p : Pat} (nodes : Everywhere (TypingRule V params) p) : Same M σ τ p := by
  have aux : ∀ {e q}, Under (fun _ => TypingRule V params) e q → Same M σ τ q := by
    intro e q ok
    induction ok with
    | node head _ ih => exact same_node inst sub _ head ih
  exact aux nodes

/-- Two assignments that agree on every name a pattern writes
    ground it to the same row. -/
theorem ground_within {keep : String → Bool} {vs : Slots}
    (agree : ∀ n, keep n = true → σ n = τ n) {p : Pat} (ok : within keep p = true) :
    ground vs σ p = ground vs τ p := by
  have nodes : Everywhere (fun q => (q.localSorts.all fun s => (names s).all keep) = true) p :=
    (every_iff (fun _ => Iff.rfl) p).mp ok
  have aux : ∀ {e q}, Under (fun _ q => (q.localSorts.all fun s => (names s).all keep) = true) e q →
      ground vs σ q = ground vs τ q := by
    intro e q under
    induction under with
    | @node _ q head _ ih =>
      have here : ∀ s ∈ q.localSorts, s.subst σ = s.subst τ := fun s mem =>
        subst_names σ τ s fun n hn =>
          agree n (List.all_eq_true.mp (List.all_eq_true.mp head s mem) n hn)
      cases q with
      | lit _ => rfl
      | var x => simp only [ground, slot, here x.ty (.head _)]
      | top s | bot s | dv s _ => simp only [ground, here s (.head _)]
      | app h ps =>
        have eq : h.subst σ = h.subst τ := by
          unfold Head.subst
          rw [KSort.substList_map, KSort.substList_map]
          exact congrArg (Head.mk h.name) (List.map_congr_left here)
        have rest : ps.map (ground vs σ) = ps.map (ground vs τ) := List.map_congr_left ih
        simp only [ground, eq, groundList_map, rest]
      | un _ s p => simp only [ground, here s (.head _), ih p (.head _)]
      | bin _ s p q =>
        simp only [ground, here s (.head _), ih p (.head _), ih q (.tail _ (.head _))]
      | bind _ s x p =>
        simp only [ground, slot, here s (.head _), here x.ty (.tail _ (.head _)), ih p (.head _)]
      | test _ a s p =>
        simp only [ground, here a (.head _), here s (.tail _ (.head _)), ih p (.head _)]
      | cmp _ a s p q =>
        simp only [ground, here a (.head _), here s (.tail _ (.head _)), ih p (.head _),
          ih q (.tail _ (.head _))]
  exact aux nodes

/-- Instantiate at the source schema with the projected environment.
    This is intentionally stronger than independent statements of LHS
    and RHS membership: exactly the same valuation witnesses each side. -/
structure Covers (sig : Signature) (M : Model) (τ : SortEnv) (r : Rule) (σ : SortEnv) : Prop where
  sorted : ∀ η : Valuation M, η.Sorted sig σ → η.Sorted sig τ
  lhs : Same M σ τ r.lhs
  rhs : Same M σ τ r.rhs
  blocker : Same M σ τ (beforeEnsures r.post r.rhs)

/-- A closed assignment covers each matching assignment that it fits. -/
theorem covers_at {req : Request} {pick : Assignment} (valid : P1.Answerable req)
    (source : r ∈ req.signature.rules)
    (closed : GroundEnv req.signature r.params (assign pick t r)) (eq : r.ty.subst σ = t)
    (fits : ∀ n ∈ r.params, assign pick t r n = σ n) :
    Covers req.signature M (assign pick t r) r σ := by
  have wf := ((answerable_iff req).mp valid).text
  have inst : Written.Instance req.signature (req.definition.Visible req.root) r.params
      (assign pick t r) :=
    ⟨wf.requestPresents req, wf.profileBounds req.root, closed⟩
  have checked := source_checked valid source
  have sub := assign_restricts fits eq
  exact ⟨fun _ sorted => valuation sorted sub,
    same inst sub checked.lhs.2.1,
    same inst sub checked.rhs.2.1,
    same inst sub checked.guard.2.1⟩

theorem covers {req : Request} {rs : List Rule} (valid : P1.Answerable req)
    (ok : select req.signature t = some rs)
    (exact : determines r = true ∨ sole req.signature t = true)
    (source : r ∈ req.signature.rules)
    (ground : GroundEnv req.signature r.params σ) (eq : r.ty.subst σ = t) :
    r ∈ rs ∧ Covers req.signature M (env t r) r σ := by
  have mem := complete ok source ground eq
  exact ⟨mem, covers_at valid source (selected ok mem).2.1 eq (exact_fits exact ground eq)⟩

end KoreLean.Schemas

namespace KoreLean.Schemas

/-- A finite source-indexed table. All valuation quantifiers here range
    over element and set variables only. No sort assignments are searched. -/
structure Table (w : Frame) (t : KSort) where
  rules : List Rule
  request : Request
  valid : P1.Answerable request
  scope : w.sig = request.signature
  selected : select w.sig t = some rules
  exact : ∀ r ∈ w.sig.rules, agrees t r = true → determines r = true ∨ sole w.sig t = true

namespace Table

variable {w : Frame} {t : KSort} {r : Rule} {σ : SortEnv}
  {ρ : Valuation w.M} {x y : w.M.Val}

def Match (a : Table w t) (r : Rule) (ρ : Valuation w.M) (x : w.M.Val) : Prop :=
  r ∈ a.rules ∧ ρ.Sorted w.sig (env t r) ∧ w.M.denote (env t r) ρ r.lhs x

def Applies (a : Table w t) (r : Rule) (x : w.M.Val) : Prop :=
  ∃ ρ, a.Match r ρ x ∧ (w.choice Point.blocking.key = "applied-blocks" ∨
    Inhabits (w.M.denote (env t r) ρ (beforeEnsures r.post r.rhs)))

def Enabled (a : Table w t) (r : Rule) (x : w.M.Val) : Prop :=
  a.Applies r x ∧ ∀ other ∈ a.rules, w.priority other < w.priority r → ¬ a.Applies other x

def Transition (a : Table w t) (x y : w.M.Val) : Prop :=
  ∃ r ρ, a.Enabled r x ∧ a.Match r ρ x ∧ w.M.denote (env t r) ρ r.rhs y

def Final (a : Table w t) (x : w.M.Val) : Prop := ∀ r ∈ a.rules, ¬ a.Applies r x

def Positive (a : Table w t) : Prop :=
  ∀ r x ρ, a.Enabled r x → a.Match r ρ x → Inhabits (w.M.denote (env t r) ρ r.rhs) →
    ∃ y, w.M.step t x y ∧ w.M.denote (env t r) ρ r.rhs y

def UniqueResults (a : Table w t) : Prop :=
  ∀ r x ρ, a.Enabled r x → a.Match r ρ x →
    ∀ y z, w.M.denote (env t r) ρ r.rhs y → w.M.denote (env t r) ρ r.rhs z → y = z

variable (a : Table w t)

theorem match_of (matched : w.MatchAt t r σ ρ x) :
    a.Match r ρ x ∧ Covers w.sig w.M (env t r) r σ := by
  obtain ⟨source, ground, eq, sorted, left⟩ := matched
  have ok := a.selected
  have exact := a.exact r source ((agrees_iff t r).mpr ⟨σ, eq⟩)
  rw [a.scope] at source ground ok exact
  obtain ⟨mem, equiv⟩ := covers (M := w.M) a.valid ok exact source ground eq
  rw [← a.scope] at equiv
  rw [equiv.lhs ρ] at left
  exact ⟨⟨mem, equiv.sorted ρ sorted, left⟩, equiv⟩

theorem match_to (matched : a.Match r ρ x) :
    w.MatchAt t r (env t r) ρ x := by
  obtain ⟨source, ground, eq⟩ := Schemas.selected a.selected matched.1
  exact ⟨source, ground, eq, matched.2⟩

theorem match_iff (r : Rule) (ρ : Valuation w.M) (x : w.M.Val) :
    a.Match r ρ x ↔ ∃ σ, w.MatchAt t r σ ρ x :=
  ⟨fun m => ⟨_, a.match_to m⟩, fun ⟨_, m⟩ => (a.match_of m).1⟩

theorem applies_iff (r : Rule) (x : w.M.Val) : a.Applies r x ↔ w.Applies t r x := by
  constructor
  · rintro ⟨ν, matched, blocks⟩
    exact ⟨_, ν, a.match_to matched, blocks⟩
  · rintro ⟨_, ν, matched, blocks⟩
    obtain ⟨hit, equiv⟩ := a.match_of matched
    rw [equiv.blocker ν] at blocks
    exact ⟨ν, hit, blocks⟩

theorem applies_mem (app : a.Applies r x) : r ∈ a.rules := by
  obtain ⟨_, matched, _⟩ := app
  exact matched.1

theorem enabled_iff (r : Rule) (x : w.M.Val) : a.Enabled r x ↔ w.Enabled t r x := by
  constructor
  · rintro ⟨app, best⟩
    refine ⟨(a.applies_iff r x).mp app, ?_⟩
    intro b lt active
    have other := (a.applies_iff b x).mpr active
    exact best b (a.applies_mem other) lt other
  · rintro ⟨app, best⟩
    exact ⟨(a.applies_iff r x).mpr app,
      fun b _ lt other => best b lt ((a.applies_iff b x).mp other)⟩

theorem transition_iff (x y : w.M.Val) : a.Transition x y ↔ w.Transition t x y := by
  constructor
  · rintro ⟨r, ν, active, hit, result⟩
    exact ⟨r, _, ν, (a.enabled_iff r x).mp active, a.match_to hit, result⟩
  · rintro ⟨r, _, ν, active, matched, result⟩
    obtain ⟨hit, equiv⟩ := a.match_of matched
    rw [equiv.rhs ν] at result
    exact ⟨r, ν, (a.enabled_iff r x).mpr active, hit, result⟩

theorem final_iff (x : w.M.Val) : a.Final x ↔ w.Final t x := by
  constructor
  · intro final r app
    have hit := (a.applies_iff r x).mpr app
    exact final r (a.applies_mem hit) hit
  · exact fun final r _ app => final r ((a.applies_iff r x).mp app)

theorem positive_iff : a.Positive ↔
    ∀ r x σ ρ, w.Enabled t r x → w.MatchAt t r σ ρ x →
      Inhabits (w.M.denote σ ρ r.rhs) →
      ∃ y, w.M.step t x y ∧ w.M.denote σ ρ r.rhs y := by
  constructor
  · intro positive r x σ ρ active matched
    obtain ⟨hit, equiv⟩ := a.match_of matched
    rw [equiv.rhs ρ]
    exact positive r x ρ ((a.enabled_iff r x).mpr active) hit
  · exact fun positive r x ρ active hit =>
      positive r x _ ρ ((a.enabled_iff r x).mp active) (a.match_to hit)

theorem unique_iff : a.UniqueResults ↔ w.UniqueResults t := by
  constructor
  · intro unique r x σ ρ active matched
    obtain ⟨hit, equiv⟩ := a.match_of matched
    rw [equiv.rhs ρ]
    exact unique r x ρ ((a.enabled_iff r x).mpr active) hit
  · exact fun unique r x ρ active hit =>
      unique r x _ ρ ((a.enabled_iff r x).mp active) (a.match_to hit)

theorem step_iff (law : w.Lawful) (one : a.UniqueResults) (x y : w.M.Val) :
    w.M.step t x y ↔ a.Transition x y :=
  (Frame.step_iff law (a.unique_iff.mp one) x y).trans (a.transition_iff x y).symm

end Table
end KoreLean.Schemas
