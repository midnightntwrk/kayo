import KoreLean.Proofs.Requirement
import KoreLean.Proofs.ValiditySpecInstantiation
import KoreLean.Proofs.Sorting

namespace KoreLean

open P1.Spec

namespace Model.Sorted

variable {M : Model} {sig : Signature} {V : P1.Spec.Context}
  {σ : SortEnv} {params : List String}

private def Carried (M : Model) (sig : Signature) (V : P1.Spec.Context) (σ : SortEnv)
    (p : Pat) : Prop :=
  ∀ s, Result V p s → ∀ η : Valuation M, η.Sorted sig σ →
    Included (M.denote σ η p) (M.carrier (s.subst σ))

private theorem carried_args {ps : List Pat} {ts : List KSort}
    (typed : Arguments V ps ts) (ih : ∀ p ∈ ps, Carried M sig V σ p)
    (η : Valuation M) (hη : η.Sorted sig σ) :
    Included (M.denoteArgs σ η ps) (M.TypedArgs (KSort.substList σ ts)) := by
  induction typed with
  | nil =>
    intro xs hxs
    rw [Model.denoteArgs] at hxs
    subst xs
    exact trivial
  | cons head _ tail =>
    intro xs hxs
    rw [Model.denoteArgs] at hxs
    obtain ⟨z, zs, rfl, hz, rest⟩ := hxs
    exact ⟨ih _ (.head _) _ head η hη z hz,
      tail (fun q h => ih q (.tail _ h)) zs rest⟩

private theorem carried_node (hm : M.Sorted sig) (pr : sig.Presents V) (bounds : ProfileBounds V)
    (ground : GroundEnv sig params σ) (p : Pat) (ok : TypingRule V params p)
    (ih : ∀ q ∈ children p, Carried M sig V σ q) : Carried M sig V σ p := by
  have env : ∀ n ∈ params, WellSorted V [] (σ n) :=
    fun n hn => (sortOK_iff pr [] _).mp (ground n hn)
  have valid : ∀ t ∈ p.localSorts, sig.sortOK [] (t.subst σ) = true :=
    fun t ht => (sortOK_iff pr [] _).mpr ((ok.1 t ht).subst env)
  intro s result η hη z hz
  cases p with
  | var x =>
    have eq : x.ty = s := Option.some.inj result
    subst s
    have values := hη x (valid x.ty (.head _))
    rw [Model.denote] at hz
    split at hz
    · exact values.2 z hz
    · rw [hz]; exact values.1
  | app h ps =>
    obtain ⟨ts, t, profile, args⟩ := ok.2
    have out := (result_iff pr (.app h ps) s).mpr result
    change (sig.profile? h).map Prod.snd = some s at out
    rw [(profile_iff pr _ _ _).mpr profile] at out
    have eq : t = s := Option.some.inj out
    subst t
    have hs : (h.subst σ).sorts.all (sig.sortOK []) = true := by
      rw [Head.subst]
      change (KSort.substList σ h.sorts).all (sig.sortOK []) = true
      rw [KSort.substList_map, List.all_eq_true, List.forall_mem_map]
      exact valid
    have instantiated := (profile_iff pr _ _ _).mpr (profile.subst bounds σ)
    rw [Model.denote] at hz
    obtain ⟨xs, hxs, rel⟩ := hz
    exact hm.symbols _ _ _ instantiated hs xs (carried_args args ih η hη xs hxs) z rel
  | lit _ | bot _ =>
    rw [Model.denote] at hz
    exact False.elim hz
  | top t =>
    have eq : t = s := Option.some.inj result
    subst s
    exact hz
  | un op t q =>
    have eq : t = s := Option.some.inj result
    subst s
    rw [Model.denote] at hz
    cases op with
    | neg => exact hz.1
    | next =>
      obtain ⟨y, step, _⟩ := hz
      exact (hm.steps _ z y step).1
  | bin op t a b =>
    have eq : t = s := Option.some.inj result
    subst s
    have left := ih a (.head _) t ok.2.1 η hη
    have right := ih b (.tail _ (.head _)) t ok.2.2 η hη
    rw [Model.denote] at hz
    cases op with
    | conj => exact left z hz.1
    | disj => exact Or.elim hz (left z) (right z)
    | imp | iff | rewrites => exact hz.1
  | bind op t x body =>
    have eq : t = s := Option.some.inj result
    subst s
    have fixed : op.fixed = true → x.ty.subst σ = t.subst σ :=
      fun h => congrArg (KSort.subst σ) (ok.2.1.2 h)
    rw [Model.denote] at hz
    exact quantify_sorted (op := op) (x := x) (ρ := η) (σ := σ)
      (body := fun ν => M.denote σ ν body) fixed
      (fun v hv => ih body (.head _) t ok.2.2 (η.put x v) (hη.put (x := x) hv)) z hz
  | test _ _ t _ | cmp _ _ t _ _ =>
    have eq : t = s := Option.some.inj result
    subst s
    rw [Model.denote] at hz
    exact hz.1
  | dv t text =>
    have eq : t = s := Option.some.inj result
    subst s
    rw [Model.denote] at hz
    exact hm.tokens _ text (valid t (.head _)) z hz

private theorem carried (hm : M.Sorted sig) (pr : sig.Presents V) (bounds : ProfileBounds V)
    (ground : GroundEnv sig params σ) {env q} (typed : Under (fun _ => TypingRule V params) env q) :
    Carried M sig V σ q := by
  induction typed with
  | node head _ ih => exact carried_node hm pr bounds ground _ head ih

/-- Sort substitution acts on the carriers and symbol profiles.
    The valuation continues to use the original variable identities. -/
theorem of_nodes (hm : M.Sorted sig) (pr : sig.Presents V) (bounds : ProfileBounds V)
    (ground : GroundEnv sig params σ) {p : Pat} {s : KSort}
    (nodes : Everywhere (TypingRule V params) p) (out : Result V p s)
    {η : Valuation M} (sorted : η.Sorted sig σ) :
    Included (M.denote σ η p) (M.carrier (s.subst σ)) := by
  exact carried hm pr bounds ground nodes s out η sorted

theorem plain_eq (hm : M.Sorted sig) (pr : sig.Presents V) (bounds : ProfileBounds V)
    (ground : GroundEnv sig params σ) {p : Pat} {s : KSort}
    (nodes : Everywhere (TypingRule V params) p) (out : Result V p s)
    {η : Valuation M} (sorted : η.Sorted sig σ) :
    M.denote σ η (plain p) = M.denote σ η p :=
  plain_denote (fun typed => carried hm pr bounds ground typed _) nodes out sorted

theorem of_valid {d : Definition} {root : String} {p : Pat} {s : KSort}
    (hm : M.Sorted (Signature.ofModule d root)) (valid : P1.Valid d)
    (ground : GroundEnv (Signature.ofModule d root) params σ)
    (ok : P1.patternOK (Signature.ofModule d root) params p = true)
    (out : (Signature.ofModule d root).result? p = some s)
    {η : Valuation M} (sorted : η.Sorted (Signature.ofModule d root) σ) :
    Included (M.denote σ η p) (M.carrier (s.subst σ)) := by
  have pr := valid.presents root
  obtain ⟨_, _, nodes, _⟩ := (typed_iff pr _ _).mp ok
  exact hm.of_nodes pr (((valid_iff d).mp valid).profileBounds root) ground nodes
    ((result_iff pr _ _).mp out) sorted

theorem condition_eq (bools : Builtin.Interprets Builtin.booleans sig M) (hm : M.Sorted sig) (pr : sig.Presents V) (bounds : ProfileBounds V)
    (ground : GroundEnv sig params σ) {p : Pat} {s : KSort}
    (nodes : Everywhere (TypingRule V params) p) (out : Result V p s)
    {η : Valuation M} (sorted : η.Sorted sig σ) :
    M.denote σ η (sig.condition p) = M.denote σ η p :=
  plainWith_denote (Plain.boolModel bools) (fun typed => carried hm pr bounds ground typed _) nodes out sorted

end Model.Sorted

theorem Rule.source_lhs {d : Definition} {root : String} {sig : Signature} {r : Rule}
    (wf : WellFormed d) (pr : sig.Presents (d.Visible root)) (mem : r ∈ sig.rules) :
    Typed (d.Visible root) r.params r.lhs r.ty := by
  have visible := (pr.text _).mp (Signature.mem_axioms.mp (rule_origin mem))
  obtain ⟨_,hm,_,decl⟩ := visible
  have bound := (wf.bindings _ hm _ decl).2.1 r.formula.body (.head _)
  have nodes := wf.axiom_nodes ((pr.text _).mp (Signature.mem_axioms.mp (rule_origin mem)))
  obtain ⟨_,bs⟩ := bound
  obtain ⟨head,ts⟩ := nodes
  exact lhs_typed mem ⟨bs _ (.head _),ts _ (.head _),head.2.1⟩

theorem Frame.matchesSorted_of_source {w : Frame} {d : Definition} {root : String}
    (hm : w.M.Sorted w.sig) (valid : P1.Valid d) (pr : w.sig.Presents (d.Visible root)) :
    w.MatchesSorted := by
  have wf := (P1.Spec.valid_iff d).mp valid
  rintro s r σ η z ⟨hr, ground, eq, sorted, matched⟩
  have left := Rule.source_lhs wf pr hr
  rw [← eq]
  exact hm.of_nodes pr (wf.profileBounds root) ground left.2.1 left.2.2 sorted z matched

theorem Frame.Realizes.matchesSorted {w : Frame} {std : Standard} {x : Request}
    (hw : w.Realizes std x) (valid : P1.Valid x.definition) : w.MatchesSorted :=
  Frame.matchesSorted_of_source (root := x.root) hw.2.2.2.text.sorted valid (by rw [hw.2.1]; exact valid.requestPresents x)

theorem Frame.Realizes.restricted_iff {w : Frame} {std : Standard} {x : Request}
    (hw : w.Realizes std x) (valid : P1.Valid x.definition) : w.Restricted ↔ w.Positive :=
  Frame.restricted_iff (hw.matchesSorted valid)

end KoreLean
