import KoreLean.Proofs.Conditions
import KoreLean.Proofs.Substitution.Equation
import KoreLean.Proofs.WrittenProfiles
import KoreLean.Proofs.Exclusion

namespace KoreLean.P1.Spec

variable {sig : Signature} {V : Context} {params : List String} {σ : SortEnv}
  {s : KSort} {p : Pat}

theorem Result.instantiate (bounds : ProfileBounds V) (σ : SortEnv) (out : Result V p s) :
    Result V (p.instantiate σ) (s.subst σ) := by
  cases p with
  | app h ps =>
    obtain ⟨ts, prof⟩ := out
    rw [Pat.instantiate_app]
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

theorem Arguments.instantiate {ps : List Pat} {ts : List KSort}
    (bounds : ProfileBounds V) (σ : SortEnv) (args : Arguments V ps ts) :
    Arguments V (ps.map (fun q => q.instantiate σ)) (KSort.substList σ ts) := by
  induction args with
  | nil => exact .nil
  | cons head _ ih => exact .cons (head.instantiate bounds σ) ih

private theorem local_sorts (σ : SortEnv) (p : Pat) :
    (p.instantiate σ).localSorts = p.localSorts.map (KSort.subst σ) := by
  cases p with
  | app h ps => exact KSort.substList_map σ h.sorts
  | _ => rfl

private theorem subpatterns (σ : SortEnv) (p : Pat) :
    children (p.instantiate σ) = (children p).map (fun q => q.instantiate σ) := by
  cases p with
  | app h ps => rw [Pat.instantiate_app] <;> rfl
  | bind op t v q => rw [Pat.instantiate_bind] <;> rfl
  | _ => rfl

theorem TypingRule.instantiate (inst : Written.Instance sig V params σ)
    (ok : TypingRule V params p) : TypingRule V [] (p.instantiate σ) := by
  refine ⟨?_, ?_⟩
  · rw [local_sorts, List.forall_mem_map]
    exact fun t ht => (sortOK_iff inst.presents [] _).mp (inst.sort (ok.1 t ht))
  · cases p with
    | app h ps =>
      obtain ⟨ts, t, prof, args⟩ := ok.2
      rw [Pat.instantiate_app]
      exact ⟨_, _, prof.subst inst.bounds σ, args.instantiate inst.bounds σ⟩
    | bind op t x q =>
      rw [Pat.instantiate_bind]
      exact ⟨⟨ok.2.1.1, fun h => congrArg (KSort.subst σ) (ok.2.1.2 h)⟩,
        Result.instantiate inst.bounds σ ok.2.2⟩
    | un _ _ _ | test _ _ _ _ => exact Result.instantiate inst.bounds σ ok.2
    | bin _ _ _ _ | cmp _ _ _ _ _ =>
      exact ⟨Result.instantiate inst.bounds σ ok.2.1, Result.instantiate inst.bounds σ ok.2.2⟩
    | _ => exact trivial

theorem nodes_instantiate (inst : Written.Instance sig V params σ)
    (nodes : Everywhere (TypingRule V params) p) :
    Everywhere (TypingRule V []) (p.instantiate σ) := by
  have lift : ∀ {e q}, Under (fun _ => TypingRule V params) e q →
      ∀ e', Under (fun _ => TypingRule V []) e' (q.instantiate σ) := by
    intro e q typed
    induction typed with
    | @node env q head _ ih =>
      intro e'
      refine .node (TypingRule.instantiate inst head) ?_
      rw [subpatterns, List.forall_mem_map]
      exact fun r hr => ih r hr _
  exact lift nodes []

end KoreLean.P1.Spec

namespace KoreLean.Exec.Guards

open P1.Spec

/-- Grounding preserves all node and result checks, including substituted
    symbol profiles. Binding and capture are handled by the satisfaction
    theorem at the original sentence. -/
theorem Checked.instantiate {x : Request} {params : List String} {σ : SortEnv}
    {s : KSort} {p : Pat} (valid : P1.Answerable x)
    (ground : GroundEnv x.signature params σ) (ok : Checked x.signature params s p) :
    Checked x.signature [] (s.subst σ) (p.instantiate σ) := by
  have wf := ((answerable_iff x).mp valid).text
  have inst : Written.Instance x.signature (x.definition.Visible x.root) params σ :=
    ⟨wf.requestPresents x, wf.profileBounds x.root, ground⟩
  have pr := inst.presents
  have out := (result_iff pr _ _).mp ok.1
  have nodes := (every_iff (nodeOK_iff pr params) p).mp ok.2
  exact ⟨(result_iff pr _ _).mpr (out.instantiate inst.bounds σ),
    (every_iff (nodeOK_iff pr []) _).mpr (nodes_instantiate inst nodes)⟩

theorem Checked.comparison {sig : Signature} {params : List String} {s t : KSort}
    {p q : Pat} {op : CompareOp} (ok : Checked sig params t (.cmp op s t p q)) :
    Checked sig params s p ∧ Checked sig params s q := by
  let check := P1.nodeOK sig params
  have h : (check (.cmp op s t p q) && (p.every check && (q.every check && true))) = true :=
    ok.2
  simp only [Bool.and_eq_true] at h
  have node := h.1
  simp only [check, P1.nodeOK, Bool.and_eq_true, beq_iff_eq] at node
  exact ⟨⟨node.2.1, h.2.1⟩, ⟨node.2.2, h.2.2.1⟩⟩

end KoreLean.Exec.Guards

namespace KoreLean.Exec.Equation

open Guards P1.Spec

/-- Semantic and typing evidence needed by a reduction. The equality's
    predicate sort and its operand sort may differ. -/
abbrev Supported (eqn : Equation) (sig : Signature) (M : Model) : Prop :=
  ∃ t s, eqn.ValidAt sig M t ∧ eqn.Bound ∧ Checked sig [] s (.app eqn.head eqn.args) ∧
    Checked sig [] s eqn.rhs ∧ (∀ p, eqn.premise = some p → Checked sig [] t p)

theorem supported {eqn : Equation} {sig : Signature} {M : Model} {t s : KSort}
    (valid : eqn.ValidAt sig M t) (left : Checked sig [] s (.app eqn.head eqn.args))
    (right : Checked sig [] s eqn.rhs)
    (premise : ∀ p, eqn.premise = some p → Checked sig [] t p) : Supported eqn sig M :=
  ⟨t, s, valid, ⟨P1.binderKinds_of_nodes left.2, P1.binderKinds_of_nodes right.2,
    fun p hp => P1.binderKinds_of_nodes (premise p hp).2⟩, left, right, premise⟩

private theorem var_args {V : P1.Spec.Context} (vs : List Var) :
    Arguments V (vs.map Pat.var) (vs.map Var.ty) := by
  induction vs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

variable {x : Request} {d : SymbolDecl} {h : Head} {args : List Pat} {rhs : Pat}

private theorem alias_checked (valid : P1.Answerable x)
    (source : Sentence.aliasDecl d (.app h args) rhs ∈ x.signature.sentences)
    (mono : d.params = []) :
    Checked x.signature [] d.result (.app h args) ∧ Checked x.signature [] d.result rhs := by
  have wf := ((answerable_iff x).mp valid).text
  have pr := wf.requestPresents x
  have visible := (pr.text _).mp source
  obtain ⟨m, hm, path, declared⟩ := visible
  have rule : Alias (x.definition.Visible m.name) d (.app h args) rhs :=
    wf.aliases m hm _ declared
  obtain ⟨vs, shape, _, types, result, _⟩ := rule
  have out := (extends_of_reaches path).result result
  have atRoot := (pr.text _).mp source
  have nodes : Everywhere (TypingRule (x.definition.Visible x.root) d.params) rhs :=
    wf.nodes atRoot (.head _)
  rw [mono] at nodes
  refine ⟨?_, (result_iff pr _ _).mpr out, (every_iff (nodeOK_iff pr []) _).mpr nodes⟩
  rw [mono, List.map_nil] at shape
  have env : KSort.inst d.params [] = KSort.var := by
    funext n
    simp [KSort.inst, mono]
  have profile : Profile (x.definition.Visible x.root) ⟨d.name, []⟩ d.args d.result :=
    ⟨d, ⟨.inr ⟨_, _, atRoot⟩, rfl⟩, by simp [mono],
      by rw [env, KSort.substList_id], by rw [env, KSort.subst_id]⟩
  have inputs : Arguments (x.definition.Visible x.root) (vs.map Pat.var) d.args := by
    rw [← types]
    exact var_args vs
  rw [shape]
  refine ⟨(result_iff pr _ _).mpr ⟨_, profile⟩, (every_iff (nodeOK_iff pr []) _).mpr ?_⟩
  refine .node ⟨fun _ h => False.elim (List.not_mem_nil h), _, _, profile, inputs⟩ ?_
  rw [children, List.forall_mem_map]
  intro v hv
  have member : v.ty ∈ d.args := by
    rw [← types]
    exact List.mem_map.mpr ⟨v, hv, rfl⟩
  have sort : WellSorted (x.definition.Visible x.root) d.params v.ty :=
    wf.declared_sort atRoot (.tail _ member)
  rw [mono] at sort
  refine .node ⟨?_, trivial⟩ (fun _ h => False.elim (List.not_mem_nil h))
  exact List.forall_mem_singleton.mpr sort

theorem alias_supported {w : Frame} {std : Standard} (valid : P1.Answerable x)
    (hw : w.Realizes std x)
    (source : Sentence.aliasDecl d (.app h args) rhs ∈ x.signature.sentences)
    (mono : d.params = []) : Supported ⟨h, args, rhs, none, none⟩ x.signature w.M := by
  have text := hw.2.2.2.text
  rw [hw.2.1] at text
  obtain ⟨left, right⟩ := alias_checked valid source mono
  exact supported (ValidAt.of_alias (t := d.result) (text.aliases _ _ _ source) mono)
    left right (fun _ eq => by contradiction)

end KoreLean.Exec.Equation

namespace KoreLean.Exec.Equation

open Guards

variable {x : Request} {w : Frame} {std : Standard} {eqn : Equation}
  {consult : Priority.Consult}

private theorem recognizes {p : Pat} {premise : Option Pat} {rank : Option Int}
    (ok : fromConclusion? premise p rank = some eqn) :
    ∃ a t h args rhs, p = .cmp .eq a t (.app h args) rhs ∧ a.ground = true ∧
      eqn = ⟨h.subst (fun _ => a), args.map (fun q => q.instantiate (fun _ => a)),
        rhs.instantiate (fun _ => a), premise.map (fun q => q.instantiate (fun _ => a)), rank⟩ := by
  cases p with
  | cmp op a t lhs rhs =>
    cases op with
    | eq =>
      cases lhs with
      | app h args =>
        unfold fromConclusion? at ok
        obtain ⟨ground, result⟩ := Written.after_guard ok
        exact ⟨a, t, h, args, rhs, rfl, ground, (Option.some.inj result).symm⟩
      | _ => contradiction
    | mem => contradiction
  | _ => contradiction

private theorem classify (p : Pat) {rank : Option Int}
    (ok : (match p with
      | .bin .imp _ cond rhs => fromConclusion? (some cond) rhs rank
      | _ => fromConclusion? none p rank) = some eqn) :
    fromConclusion? none p rank = some eqn ∨
      ∃ t c q, p = .bin .imp t c q ∧ fromConclusion? (some c) q rank = some eqn := by
  cases p with
  | bin op t a b =>
    cases op with
    | imp => exact .inr ⟨t, a, b, rfl, ok⟩
    | _ => exact .inl ok
  | _ => exact .inl ok

/-- First instantiate at the checked request sort to prove the closed
    operand annotation valid. It can then serve as the value of every
    parameter, exactly as in the executable recognizer. -/
private theorem instance_sorts {a t : KSort} {params : List String} {lhs rhs : Pat}
    (valid : P1.Answerable x) (closed : a.ground = true)
    (checked : Checked x.signature params t (.cmp .eq a t lhs rhs)) :
    GroundEnv x.signature params (fun _ => a) ∧
      x.signature.sortOK [] (t.subst (fun _ => a)) = true := by
  obtain ⟨seed, _, ticket⟩ := valid.start_sort
  have initial : GroundEnv x.signature params (fun _ => seed) := fun _ _ => ticket
  have first := (Checked.instantiate valid initial checked).2
  rw [Pat.instantiate_cmp] at first
  have good := P1.checked_local first (s := a.subst (fun _ => seed)) (.head _)
  rw [KSort.subst_ground _ _ closed] at good
  have env : GroundEnv x.signature params (fun _ => a) := fun _ _ => good
  have grounded := (Checked.instantiate valid env checked).2
  rw [Pat.instantiate_cmp] at grounded
  exact ⟨env, P1.checked_local grounded (.tail _ (.head _))⟩

theorem equality_supported {f : Formula} (valid : P1.Answerable x)
    (hw : w.Realizes std x)
    (ok : P1.patternOK x.signature f.params f.body = true)
    (license : asserted f = true →
      w.M.Satisfies x.signature f)
    (found : equation? consult f = some eqn) : Supported eqn x.signature w.M := by
  obtain ⟨params, p, attrs⟩ := f
  have text := hw.2.2.2.text
  rw [hw.2.1] at text
  unfold equation? at found
  obtain ⟨active, rest⟩ := Written.after_guard found
  change P1.patternOK x.signature params p = true at ok
  rcases classify p rest with plain | ⟨t, cond, q, rfl, conditional⟩
  · obtain ⟨a, t, h, args, rhs, rfl, closed, rfl⟩ := recognizes plain
    have sat := license active
    have checked : Checked x.signature params t (.cmp .eq a t (.app h args) rhs) :=
      Checked.of_patternOK rfl ok
    obtain ⟨env, good⟩ := instance_sorts valid closed checked
    obtain ⟨left, right⟩ := checked.comparison
    have call := Checked.instantiate valid env left
    rw [Pat.instantiate_app] at call
    exact supported (ValidAt.of_equality sat ok env (text.sorted.nonempty _ good))
      call (Checked.instantiate valid env right) (fun _ h => by contradiction)
  · obtain ⟨a, u, h, args, rhs, rfl, closed, rfl⟩ := recognizes conditional
    have sat := license active
    have checked : Checked x.signature params t (.bin .imp t cond (.cmp .eq a u (.app h args) rhs)) :=
      Checked.of_patternOK rfl ok
    obtain ⟨condition, conclusion⟩ := checked.binary
    have same : u = t := Option.some.inj conclusion.1
    subst u
    obtain ⟨env, good⟩ := instance_sorts valid closed conclusion
    obtain ⟨left, right⟩ := conclusion.comparison
    have call := Checked.instantiate valid env left
    rw [Pat.instantiate_app] at call
    refine supported (ValidAt.of_conditional sat ok env (text.sorted.nonempty _ good))
      call (Checked.instantiate valid env right) ?_
    intro q eq
    have matchCond : cond.instantiate (fun _ => a) = q := Option.some.inj eq
    subst q
    exact Checked.instantiate valid env condition

theorem candidate_supported (valid : P1.Answerable x) (hw : w.Realizes std x)
    {sent : Sentence} (source : sent ∈ x.signature.sentences)
    (keep : retain (CellErratum.plan x.signature) sent = true)
    (safe : EquationOrder.usable x.readings (EquationOrder.families x.signature) sent = true)
    (found : candidate? consult sent = some eqn) :
    Supported eqn x.signature w.M := by
  cases sent with
  | ax f =>
    have text := hw.2.2.2.text
    rw [hw.2.1] at text
    have member := Signature.mem_axioms.mpr source
    have active : asserted f = true := (Written.after_guard (show equation? consult f = some eqn from found)).1
    exact equality_supported valid hw (valid.axiom_checked member (Bool.and_eq_true_iff.mp active).2)
      (fun active => (text.sentences f member active
        (CellErratum.kept_of_retained keep)).direct hw.2.2.1 safe) found
  | aliasDecl d lhs rhs =>
    cases lhs with
    | app h args =>
      rw [candidate?] at found
      split at found
      · rename_i empty
        have same : Equation.mk h args rhs none none = eqn := Option.some.inj found
        subst eqn
        exact alias_supported valid hw source (List.isEmpty_iff.mp empty)
      · contradiction
    | _ => contradiction
  | _ => contradiction

theorem prepared_supported (valid : P1.Answerable x) (hw : w.Realizes std x)
    {sent prepared : Sentence} (source : sent ∈ x.signature.sentences)
    (keep : retain (CellErratum.plan x.signature) sent = true)
    (compiled : EquationOrder.prepare? x.signature x.readings
      (EquationOrder.families x.signature) sent = some prepared)
    (found : candidate? consult prepared = some eqn) : Supported eqn x.signature w.M := by
  unfold EquationOrder.prepare? at compiled
  split at compiled
  next direct =>
    have same := Option.some.inj compiled
    subst prepared
    exact candidate_supported valid hw source keep direct found
  next =>
    cases sent with
    | ax f =>
      obtain ⟨out, ok, rfl⟩ := Option.map_eq_some_iff.mp compiled
      change equation? consult out = some eqn at found
      have active : asserted out = true := by
        have hit := found
        unfold equation? at hit
        exact (Written.after_guard hit).1
      have text := hw.2.2.2.text
      rw [hw.2.1] at text
      obtain ⟨checked, sat⟩ := EquationOrder.restrict_sound text hw.2.2.1
        (Signature.mem_axioms.mpr source) ok active
      exact equality_supported valid hw checked (fun _ => sat) found
    | _ => contradiction

/-- An equation read under the request's readings carries the rank its
    sentence has in the equation order. -/
theorem equation_rank {rs : Readings} {f : Formula}
    (found : equation? (selected rs) f = some eqn) :
    eqn.rank = EquationOrder.number? rs f := by
  obtain ⟨params, p, attrs⟩ := f
  unfold equation? at found
  obtain ⟨_, rest⟩ := Written.after_guard found
  rcases classify p rest with plain | ⟨_, _, _, rfl, conditional⟩
  · obtain ⟨_, _, _, _, _, rfl, _, rfl⟩ := recognizes plain
    rfl
  · obtain ⟨_, _, _, _, _, rfl, _, rfl⟩ := recognizes conditional
    rfl

/-- Strengthening a premise keeps the attributes, hence the rank. -/
theorem restricted_attrs {sig : Signature} {rs : Readings} {groups : EquationOrder.Families}
    {f out : Formula} (ok : EquationOrder.restrict? sig rs groups f = some out) :
    out.attrs = f.attrs := by
  obtain ⟨params, body, attrs⟩ := f
  unfold EquationOrder.restrict? at ok
  cases body with
  | bin op t p q =>
    cases op with
    | imp =>
      rw [EquationOrder.restrictBody?] at ok
      obtain ⟨lhs, key, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨tests, built, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨checked, returned⟩ := Written.after_guard rest
      have eq : Formula.mk params (.bin .imp t (.bin .conj t p tests) q) attrs = out :=
        Option.some.inj returned
      subst out
      rfl
    | _ => contradiction
  | _ => contradiction

end KoreLean.Exec.Equation
