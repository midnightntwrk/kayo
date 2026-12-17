import KoreLean.Proofs.Match.Tree
import KoreLean.Proofs.Normalize.Comparison
import KoreLean.Builtins.Collections.Meet.Sound
import KoreLean.Proofs.Normalize.Traversal

/-! Completeness of the goal solver. Each answer is a checked substitution,
    and a valuation satisfying every goal fits one of the answers. A
    collection node is split by two host replies about the same query. -/

namespace KoreLean.Exec.Match

open Guards Normalize Builtin.CheckedCall
open Builtin.Collections.Meet (Goal Solution Joint)

variable {ctx : Context} {M : Model}

/-- A typed binding list whose terms are closed singletons. -/
structure Substitution (ctx : Context) (env : Bindings) : Prop where
  typed : Bindings.Typed ctx.sig env
  checked : Bindings.Checked ctx.singleton env

theorem Substitution.empty (ctx : Context) : Substitution ctx [] :=
  ⟨Bindings.Typed.nil _, Bindings.Checked.nil _⟩

theorem Substitution.assign {env : Bindings} {ρ : Valuation M} (h : Substitution ctx env)
    (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) :
    ∃ ν : Valuation M, ν.Sorted ctx.sig KSort.var ∧ ρ.WithTerms ν (fun x => env.lookup x) :=
  h.checked.valuation sorted (Bindings.Typed.interpreted h.typed b sorted)

def Open (ctx : Context) (g : Goal) : Prop :=
  Checked ctx.sig [] g.1 g.2.1 ∧ Checked ctx.sig [] g.1 g.2.2 ∧ g.2.2.closed = true

structure Solved (ctx : Context) (M : Model) (env : Bindings) (goals : List Goal)
    (outs : List Bindings) : Prop where
  ok : ∀ out ∈ outs, Substitution ctx out
  force : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → Fits ρ env → Joint M ρ goals →
    ∃ out ∈ outs, Fits ρ out

def Recurs (ctx : Context) (M : Model)
    (recur : Bindings → List Goal → Option (List Bindings)) : Prop :=
  ∀ env goals outs, Substitution ctx env → (∀ g ∈ goals, Open ctx g) →
    recur env goals = some outs → Solved ctx M env goals outs

/-- The unit operand is neutral at the closed side by the first reply.
    The second reply then describes the meet itself. -/
theorem meet_sound (b : Basis ctx M) {s : KSort} {p q : Pat} {sols : List Solution}
    (hit : ctx.meet? s p q = some sols) (hq : Checked ctx.sig [] s q)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var) {z : M.Val}
    (hp : M.denotes ρ p z) (hz : M.denotes ρ q z) : ∃ σ ∈ sols, Joint M ρ σ := by
  unfold Context.meet? at hit
  obtain ⟨unit, _, rest⟩ := bind_some hit
  obtain ⟨concat, _, rest⟩ := bind_some rest
  obtain ⟨probe, askP, rest⟩ := bind_some rest
  obtain ⟨query, askQ, rest⟩ := bind_some rest
  have first := b.host _ _ _ askP ρ sorted
  have second := b.host _ _ _ askQ ρ sorted
  obtain ⟨headP, argsP⟩ := call_source askP
  obtain ⟨headQ, argsQ⟩ := call_source askQ
  split at rest
  next same answer one two =>
    split at rest
    next eq =>
      subst same
      have written := Builtin.Collections.Meet.decode_sound rest
      rw [one] at first
      rw [two] at second
      simp only [Builtin.CorrectResult, headP, argsP] at first
      simp only [Builtin.CorrectResult, headQ, argsQ] at second
      obtain ⟨keep, z0, only⟩ := first
      have whole := (keep z).mpr hz
      have here : z = z0 := (only z).mp whole
      rw [Model.denotes, Model.app_binary] at whole
      obtain ⟨x, y, hx, hy, rel⟩ := whole
      have there : y = z0 := (only y).mp ((keep y).mpr hy)
      have same : y = z := there.trans here.symm
      rw [same] at rel
      have asked : M.denotes ρ (.app concat [.app unit [], .bin .conj s p q]) z := by
        rw [Model.denotes, Model.app_binary]
        exact ⟨x, z, hx, ⟨hp, hz⟩, rel⟩
      have answered := (second z).mp asked
      rw [← written] at answered
      have inside := (b.sorted sorted hq).inside z
      rw [KSort.subst_id] at inside
      exact ((Builtin.Collections.Meet.render_iff sols inside).mp answered).2
    next => contradiction
  next => contradiction

theorem argGoals_open {ts : List KSort} {ps qs : List Pat} {goals : List Goal}
    (pair : Aligned ctx.sig ts ps qs) (closed : ∀ q ∈ qs, q.closed = true)
    (hit : Context.argGoals ts ps qs = some goals) : ∀ g ∈ goals, Open ctx g := by
  induction ts generalizing ps qs goals with
  | nil =>
    cases ps <;> cases qs <;> simp only [Context.argGoals, Option.some.injEq, reduceCtorEq] at hit
    subst goals
    exact fun _ h => (nomatch h)
  | cons t ts ih =>
    cases ps with
    | nil => cases qs <;> simp only [Context.argGoals, reduceCtorEq] at hit
    | cons p ps =>
      cases qs with
      | nil => simp only [Context.argGoals, reduceCtorEq] at hit
      | cons q qs =>
        rw [Context.argGoals] at hit
        obtain ⟨more, tail, rfl⟩ := Option.map_eq_some_iff.mp hit
        obtain ⟨u, us, eq, hp, hq, good⟩ := pair.cons
        obtain ⟨rfl, rfl⟩ := List.cons.inj eq
        intro g hg
        rcases List.mem_cons.mp hg with rfl | later
        · exact ⟨hp, hq, closed q (.head _)⟩
        · exact ih good (fun a ha => closed a (.tail _ ha)) tail g later

theorem argGoals_joint {ρ : Valuation M} {ts : List KSort} {ps qs : List Pat}
    {goals : List Goal} (hit : Context.argGoals ts ps qs = some goals) {xs : List M.Val}
    (left : M.denoteArgs KSort.var ρ ps xs) (right : M.denoteArgs KSort.var ρ qs xs) :
    Joint M ρ goals := by
  induction ts generalizing ps qs goals xs with
  | nil =>
    cases ps <;> cases qs <;> simp only [Context.argGoals, Option.some.injEq, reduceCtorEq] at hit
    subst goals
    exact fun _ h => (nomatch h)
  | cons t ts ih =>
    cases ps with
    | nil => cases qs <;> simp only [Context.argGoals, reduceCtorEq] at hit
    | cons p ps =>
      cases qs with
      | nil => simp only [Context.argGoals, reduceCtorEq] at hit
      | cons q qs =>
        rw [Context.argGoals] at hit
        obtain ⟨more, tail, rfl⟩ := Option.map_eq_some_iff.mp hit
        rw [Model.denoteArgs] at left right
        obtain ⟨a, as, rfl, ha, restL⟩ := left
        obtain ⟨c, cs, eq, hc, restR⟩ := right
        cases eq
        intro g hg
        rcases List.mem_cons.mp hg with rfl | later
        · exact ⟨a, ha, hc⟩
        · exact ih tail restL restR g later

theorem gather_spec {α : Type} {f : α → Option (List Bindings)} {xs : List α}
    {outs : List Bindings} (hit : Context.gather f xs = some outs) :
    (∀ x ∈ xs, ∃ o, f x = some o ∧ ∀ y ∈ o, y ∈ outs) ∧
      ∀ y ∈ outs, ∃ x ∈ xs, ∃ o, f x = some o ∧ y ∈ o := by
  induction xs generalizing outs with
  | nil =>
    cases hit
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons x xs ih =>
    rw [Context.gather] at hit
    obtain ⟨here, first, rest⟩ := bind_some hit
    obtain ⟨more, tail, result⟩ := bind_some rest
    have eq : here ++ more = outs := Option.some.inj result
    subst outs
    obtain ⟨each, back⟩ := ih tail
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | later
      · exact ⟨here, first, fun y hy => List.mem_append_left _ hy⟩
      · obtain ⟨o, fo, sub⟩ := each a later
        exact ⟨o, fo, fun y hy => List.mem_append_right _ (sub y hy)⟩
    · intro y hy
      rcases List.mem_append.mp hy with l | r
      · exact ⟨x, .head _, here, first, l⟩
      · obtain ⟨a, ha, o, fo, yo⟩ := back y r
        exact ⟨a, .tail _ ha, o, fo, yo⟩

theorem Solved.none (ctx : Context) (env : Bindings) {goals : List Goal}
    (never : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → Fits ρ env → ¬ Joint M ρ goals) :
    Solved ctx M env goals [] :=
  ⟨fun _ h => (nomatch h), fun ρ sorted fit joint => (never ρ sorted fit joint).elim⟩

theorem joint_head {ρ : Valuation M} {g : Goal} {rest : List Goal}
    (h : Joint M ρ (g :: rest)) : ∃ a, M.denotes ρ g.2.1 a ∧ M.denotes ρ g.2.2 a :=
  h g (.head _)

theorem joint_tail {ρ : Valuation M} {g : Goal} {rest : List Goal}
    (h : Joint M ρ (g :: rest)) : Joint M ρ rest :=
  fun x hx => h x (.tail _ hx)

theorem joint_append {ρ : Valuation M} {a b : List Goal}
    (ha : Joint M ρ a) (hb : Joint M ρ b) : Joint M ρ (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem step (b : Basis ctx M) (sep : Separates ctx M) (inj : Decomposes ctx M)
    {recur : Bindings → List Goal → Option (List Bindings)} (again : Recurs ctx M recur)
    {env : Bindings} {s : KSort} {p q : Pat} {rest : List Goal} {outs : List Bindings}
    (ok : Substitution ctx env) (hp : Checked ctx.sig [] s p) (hq : Checked ctx.sig [] s q)
    (closed : q.closed = true) (others : ∀ g ∈ rest, Open ctx g)
    (hit : ctx.solveStep recur env s p q rest = some outs) :
    Solved ctx M env ((s, p, q) :: rest) outs := by
  have apart : ctx.apart p q = true → Solved ctx M env ((s, p, q) :: rest) [] := by
    intro yes
    apply Solved.none
    intro ρ sorted _ joint
    obtain ⟨a, ha, hb⟩ := joint_head joint
    exact sep s p q hp hq ρ sorted yes a ha hb
  unfold Context.solveStep at hit
  cases bound : ctx.bindTree env p q with
  | some out =>
    simp only [bound] at hit
    have effect := tree b inj env p q out ok.typed hp hq closed bound
    have next := again out rest outs
      ⟨effect.typed, (ctx.bindTree_checked env p q out ok.checked closed bound).1⟩ others hit
    refine ⟨next.ok, ?_⟩
    intro ρ sorted fit joint
    obtain ⟨a, ha, hb⟩ := joint_head joint
    exact next.force ρ sorted (effect.force ρ sorted fit a ha hb) (joint_tail joint)
  | none =>
    simp only [bound] at hit
    split at hit
    next _ x =>
      cases old : env.lookup x with
      | none => simp only [old, reduceCtorEq] at hit
      | some v =>
        simp only [old] at hit
        have ty : x.ty = s := Option.some.inj hp.1
        subst s
        have next := again env _ outs ok (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | later
          · exact ⟨ok.typed x v old, hq, closed⟩
          · exact others g later) hit
        refine ⟨next.ok, ?_⟩
        intro ρ sorted fit joint
        obtain ⟨a, ha, hb⟩ := joint_head joint
        apply next.force ρ sorted fit
        intro g hg
        rcases List.mem_cons.mp hg with rfl | later
        · exact ⟨a, (fit x v old ρ) ▸ ha, hb⟩
        · exact (joint_tail joint) g later
    next _ t l r =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have next := again env _ outs ok (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | later
        · exact ⟨hp.binary.1, hq, closed⟩
        · rcases List.mem_cons.mp later with rfl | last
          · exact ⟨hp.binary.2, hq, closed⟩
          · exact others g last) hit
      refine ⟨next.ok, ?_⟩
      intro ρ sorted fit joint
      obtain ⟨a, ha, hb⟩ := joint_head joint
      apply next.force ρ sorted fit
      intro g hg
      rcases List.mem_cons.mp hg with rfl | later
      · exact ⟨a, ha.1, hb⟩
      · rcases List.mem_cons.mp later with rfl | last
        · exact ⟨a, ha.2, hb⟩
        · exact (joint_tail joint) g last
    next h ps g qs =>
      split at hit
      next yes =>
        obtain ⟨same, mono⟩ := Bool.and_eq_true_iff.mp yes
        obtain rfl := eq_of_beq same
        obtain ⟨ts, typed, pair⟩ := aligned hp hq
        have profile : ctx.sig.profile? h = some (ts, s) := typed.1
        simp only [profile] at hit
        cases made : Context.argGoals ts ps qs with
        | none => simp only [made, reduceCtorEq] at hit
        | some goals =>
          simp only [made] at hit
          have opened := argGoals_open pair (Pat.closed_app_children closed) made
          have next := again env _ outs ok (fun g hg =>
            (List.mem_append.mp hg).elim (opened g) (others g)) hit
          refine ⟨next.ok, ?_⟩
          intro ρ sorted fit joint
          obtain ⟨a, ha, hb⟩ := joint_head joint
          rw [Model.denotes, Model.denote, Head.subst_id] at ha hb
          obtain ⟨xs, left, u⟩ := ha
          obtain ⟨ys, right, v⟩ := hb
          have eq := inj _ typed mono xs ys
            (b.model.args_of_every ps ts pair.first pair.left ρ sorted xs left)
            (b.model.args_of_every qs ts pair.second pair.right ρ sorted ys right) a u v
          subst ys
          exact next.force ρ sorted fit (joint_append (argGoals_joint made left right) (joint_tail joint))
      next =>
        cases met : ctx.meet? s (.app h ps) (.app g qs) with
        | none =>
          simp only [met] at hit
          split at hit
          next yes =>
            cases hit
            exact apart yes
          next => contradiction
        | some sols =>
          simp only [met] at hit
          split at hit
          next fine =>
            obtain ⟨each, back⟩ := gather_spec hit
            have opened : ∀ σ ∈ sols, ∀ g ∈ σ ++ rest, Open ctx g := by
              intro σ hσ g hg
              rcases List.mem_append.mp hg with here | later
              · have good := List.all_eq_true.mp (List.all_eq_true.mp fine σ hσ) g here
                simp only [Context.goalOK, Bool.and_eq_true, beq_iff_eq] at good
                exact ⟨⟨good.1.1.1.1, good.1.1.1.2⟩, ⟨good.1.1.2, good.1.2⟩, good.2⟩
              · exact others g later
            constructor
            · intro out mem
              obtain ⟨σ, hσ, o, run, inside⟩ := back out mem
              exact (again env _ o ok (opened σ hσ) run).ok out inside
            · intro ρ sorted fit joint
              obtain ⟨a, ha, hb⟩ := joint_head joint
              obtain ⟨σ, hσ, all⟩ := meet_sound b met hq sorted ha hb
              obtain ⟨o, run, sub⟩ := each σ hσ
              obtain ⟨out, mem, fits⟩ := (again env _ o ok (opened σ hσ) run).force ρ sorted fit
                (joint_append all (joint_tail joint))
              exact ⟨out, sub out mem, fits⟩
          next => contradiction
    next =>
      split at hit
      next yes =>
        cases hit
        exact apart yes
      next => contradiction

theorem solve (b : Basis ctx M) (sep : Separates ctx M) (inj : Decomposes ctx M)
    (fuel : Nat) : Recurs ctx M (ctx.solve fuel) := by
  induction fuel with
  | zero =>
    intro env goals outs ok _ hit
    cases goals with
    | nil =>
      cases hit
      exact ⟨fun out h => List.mem_singleton.mp h ▸ ok,
        fun _ _ fit _ => ⟨env, List.mem_singleton.mpr rfl, fit⟩⟩
    | cons _ _ => contradiction
  | succ fuel ih =>
    intro env goals outs ok opened hit
    cases goals with
    | nil =>
      cases hit
      exact ⟨fun out h => List.mem_singleton.mp h ▸ ok,
        fun _ _ fit _ => ⟨env, List.mem_singleton.mpr rfl, fit⟩⟩
    | cons g rest =>
      obtain ⟨hp, hq, closed⟩ := opened g (.head _)
      exact step b sep inj ih ok hp hq closed (fun x hx => opened x (.tail _ hx)) hit

end KoreLean.Exec.Match

namespace KoreLean.Exec.Match

open Guards Normalize

variable {ctx : Context} {M : Model} {s : KSort}
  {env : Bindings} {lhs src d p shape cond : Pat} {ρ ν : Valuation M}

theorem Substitution.part (h : Substitution ctx env) (norm : Preserves ctx.sig M ctx.normalize)
    (hp : Checked ctx.sig [] s p) : Part ctx.sig s p.freeVars (ctx.applyBindings env p) := by
  have rep := norm s _ (TypedTerms.substitute h.typed hp)
  refine ⟨rep.checked, ?_⟩
  intro x hx
  exact ((Pat.mem_free_subst _ h.checked.closed p x).mp (rep.support x hx)).1

theorem Substitution.meaning (h : Substitution ctx env) (norm : Preserves ctx.sig M ctx.normalize)
    (hp : Checked ctx.sig [] s p) (sorted : ρ.Sorted ctx.sig KSort.var)
    (assigned : ρ.WithTerms ν (fun x => env.lookup x)) :
    M.denotes ρ (ctx.applyBindings env p) = M.denotes ν p := by
  have rep := norm s _ (TypedTerms.substitute h.typed hp)
  exact (rep.meaning ρ sorted).symm.trans (assigned.denotes (P1.binderKinds_of_nodes hp.2))

/-- The residual domain represents exactly the original left side on the
    source, at the valuation determined by the bindings. Every original
    match still has such a valuation, namely its own. -/
structure Specialized (ctx : Context) (M : Model) (s : KSort)
    (src lhs : Pat) (env : Bindings) (d : Pat) : Prop where
  bindings : Substitution ctx env
  domain : Part ctx.sig s lhs.freeVars d
  force : ∀ ν : Valuation M, ν.Sorted ctx.sig KSort.var →
    ∀ z, M.denotes ν src z → M.denotes ν lhs z → Fits ν env
  exactAt : ∀ ρ ν : Valuation M, ρ.Sorted ctx.sig KSort.var → ν.Sorted ctx.sig KSort.var →
    ρ.WithTerms ν (fun x => env.lookup x) →
    ∀ z, M.denotes ν src z → (M.denotes ρ d z ↔ M.denotes ν lhs z)

theorem unchanged (hp : Checked ctx.sig [] s lhs) : Specialized ctx M s src lhs [] lhs := by
  refine ⟨.empty ctx, .self hp, fun ν _ _ _ _ => .nil ν, ?_⟩
  intro ρ ν _ _ assigned z _
  have eq := assigned.denotes (P1.binderKinds_of_nodes hp.2)
  rw [Pat.subst_eq_self (fun x => ([] : Bindings).lookup x) lhs (fun _ _ => rfl)] at eq
  rw [eq]

theorem Specialized.precompose {raw : Pat} (spec : Specialized ctx M s src lhs env d)
    (same : Replaces ctx.sig M s raw lhs) : Specialized ctx M s src raw env d := by
  refine ⟨spec.bindings, ⟨spec.domain.checked, fun x hx =>
    same.support x (spec.domain.support x hx)⟩, ?_, ?_⟩
  · intro ν sorted z hz hl
    rw [same.meaning ν sorted] at hl
    exact spec.force ν sorted z hz hl
  · intro ρ ν hρ hν assigned z hz
    rw [same.meaning ν hν]
    exact spec.exactAt ρ ν hρ hν assigned z hz

structure Split (sig : Signature) (M : Model) (s : KSort) (lhs shape cond : Pat) : Prop where
  shapeOK : Checked sig [] s shape
  condition : Part sig s lhs.freeVars cond
  meaning : ∀ ν : Valuation M, ν.Sorted sig KSort.var →
    ∀ z, M.denotes ν lhs z ↔ M.denotes ν shape z ∧ M.denotes ν cond z

structure Forced {α : Type} (ctx : Context) (M : Model) (env out : Bindings)
    (left right : Valuation M → Region α) : Prop where
  ok : Substitution ctx out
  force : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → Fits ρ env →
    ∀ z, left ρ z → right ρ z → Fits ρ out

theorem Forced.skip {α : Type} (left right : Valuation M → Region α)
    (ok : Substitution ctx env) : Forced ctx M env env left right :=
  ⟨ok, fun _ _ fit _ _ _ => fit⟩

mutual
  theorem forced (b : Basis ctx M) (inj : Decomposes ctx M) {s : KSort}
      (env : Bindings) (p q : Pat) (ok : Substitution ctx env)
      (hp : Checked ctx.sig [] s p) (hq : Checked ctx.sig [] s q) (closed : q.closed = true) :
      Forced ctx M env (ctx.forced env p q) (fun ρ => M.denotes ρ p) (fun ρ => M.denotes ρ q) := by
    cases p with
    | var x =>
      rw [Context.forced]
      cases hit : ctx.bindTree env (.var x) q with
      | none => exact .skip _ _ ok
      | some out =>
        have effect := element b ok.typed hp hq closed hit
        exact ⟨⟨effect.typed, (ctx.bindTree_checked env _ _ _ ok.checked closed hit).1⟩, effect.force⟩
    | app h ps =>
      cases q with
      | app g qs =>
        rw [Context.forced]
        split
        next yes =>
          obtain ⟨eq, mono⟩ := Bool.and_eq_true_iff.mp yes
          obtain rfl := eq_of_beq eq
          obtain ⟨ts, typed, pair⟩ := aligned hp hq
          have recd := forcedArgs b inj env ps qs ok pair (Pat.closed_app_children closed)
          refine ⟨recd.ok, ?_⟩
          intro ρ sorted fit z l r
          rw [Model.denotes, Model.denote, Head.subst_id] at l r
          obtain ⟨xs, a, u⟩ := l
          obtain ⟨ys, c, v⟩ := r
          have same := inj _ typed mono xs ys
            (b.model.args_of_every ps ts pair.first pair.left ρ sorted xs a)
            (b.model.args_of_every qs ts pair.second pair.right ρ sorted ys c) z u v
          subst ys
          exact recd.force ρ sorted fit xs a c
        · exact .skip _ _ ok
      | _ => exact .skip _ _ ok
    | bin op t l r =>
      cases op with
      | conj =>
        have eq : t = s := Option.some.inj hp.1
        subst t
        have a := forced b inj env l q ok hp.binary.1 hq closed
        have c := forced b inj _ r q a.ok hp.binary.2 hq closed
        refine ⟨c.ok, ?_⟩
        intro ρ sorted fit z h hz
        exact c.force ρ sorted (a.force ρ sorted fit z h.1 hz) z h.2 hz
      | _ => exact .skip _ _ ok
    | _ => exact .skip _ _ ok

  theorem forcedArgs (b : Basis ctx M) (inj : Decomposes ctx M) {ts : List KSort}
      (env : Bindings) (ps qs : List Pat) (ok : Substitution ctx env)
      (pair : Aligned ctx.sig ts ps qs) (closed : ∀ q ∈ qs, q.closed = true) :
      Forced ctx M env (ctx.forcedArgs env ps qs)
        (fun ρ => M.denoteArgs KSort.var ρ ps) (fun ρ => M.denoteArgs KSort.var ρ qs) := by
    cases ps with
    | nil => exact .skip _ _ ok
    | cons p ps =>
      cases qs with
      | nil => exact .skip _ _ ok
      | cons q qs =>
        obtain ⟨t, rest, _, hp, hq, tail⟩ := pair.cons
        have a := forced b inj env p q ok hp hq (closed q (.head _))
        have c := forcedArgs b inj _ ps qs a.ok tail (fun q h => closed q (.tail _ h))
        refine ⟨c.ok, ?_⟩
        intro ρ sorted fit xs l r
        rw [Model.denoteArgs] at l r
        obtain ⟨x, xs, rfl, hx, hs⟩ := l
        obtain ⟨y, ys, eq, hy, ht⟩ := r
        cases eq
        exact c.force ρ sorted (a.force ρ sorted fit x hx hy) xs hs ht
end

end KoreLean.Exec.Match
