import KoreLean.Proofs.Normalize.Basis
import KoreLean.Proofs.Substitution.Reduction
import KoreLean.Proofs.Substitution.Tree

namespace KoreLean.Exec

open Guards

def TypedTerms (sig : Signature) (θ : Var → Option Pat) : Prop :=
  ∀ x p, θ x = some p → Checked sig [] x.ty p

abbrev Bindings.Typed (sig : Signature) (env : Bindings) : Prop :=
  TypedTerms sig (fun x => env.lookup x)

variable {sig : Signature} {s : KSort} {p : Pat} {θ : Var → Option Pat}

theorem TypedTerms.shadow (h : TypedTerms sig θ) (x : Var) :
    TypedTerms sig (Pat.shadow x θ) := by
  intro y q ok
  unfold Pat.shadow at ok
  split at ok
  · contradiction
  · exact h y q ok

theorem TypedTerms.result (h : TypedTerms sig θ) (p : Pat) :
    sig.result? (p.subst KSort.var θ) = sig.result? p := by
  cases p with
  | var x =>
    rw [Pat.subst, Var.subst_id]
    cases hit : θ x with
    | none => rfl
    | some q => exact (h x q hit).1
  | app g ps =>
    rw [Pat.subst, Head.subst_id]
    rfl
  | lit _ => rfl
  | _ => simp only [Pat.subst, KSort.subst_id, Signature.result?, Pat.annotatedSort?]

theorem TypedTerms.args (h : TypedTerms sig θ) (ps : List Pat) (ss : List KSort)
    (ok : P1.argumentsOK sig ps ss = true) :
    P1.argumentsOK sig (Pat.substList KSort.var θ ps) ss = true := by
  induction ps generalizing ss with
  | nil => exact ok
  | cons p ps ih =>
    cases ss with
    | nil => simp [P1.argumentsOK] at ok
    | cons t ts =>
      obtain ⟨head, tail⟩ := P1.checked_args_cons ok
      have rest := ih ts tail
      simp only [P1.argumentsOK, Bool.and_eq_true, beq_iff_eq] at rest
      simp only [Pat.substList, P1.argumentsOK, List.length_cons, rest.1,
        List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, h.result, head]
      exact ⟨True.intro, True.intro, rest.2⟩

mutual
  theorem TypedTerms.nodes {θ : Var → Option Pat} (h : TypedTerms sig θ) (p : Pat)
      (checked : p.every (P1.nodeOK sig []) = true) :
      (p.subst KSort.var θ).every (P1.nodeOK sig []) = true := by
    cases p with
    | var x =>
      rw [Pat.subst, Var.subst_id]
      cases hit : θ x with
      | none => exact checked
      | some q => exact (h x q hit).2
    | app g ps =>
      obtain ⟨ts, t, prof, types, children⟩ := Context.app_profile checked
      have profile : sig.profile? g = some (ts,t) := prof.1
      have sorts : g.sorts.all (sig.sortOK []) = true := prof.2
      rw [Pat.subst, Head.subst_id, Pat.every_app_iff]
      exact ⟨by simp [P1.nodeOK, Pat.localSorts, profile, sorts, h.args ps ts types],
        h.list ps children⟩
    | bind b t v body =>
      have child := (h.shadow v).nodes body (P1.checked_bind checked).2.2
      have root := P1.checked_node checked
      rw [Pat.subst_bind, KSort.subst_id, Var.subst_id]
      simp only [Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true]
      refine ⟨?_, child⟩
      simpa only [P1.nodeOK, Pat.localSorts, (h.shadow v).result] using root
    | un _ _ a | test _ _ _ a =>
      simp only [Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at checked
      simp only [Pat.subst, KSort.subst_id, Pat.every, Pat.fold, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true]
      refine ⟨?_, h.nodes a checked.2⟩
      simpa only [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, h.result] using checked.1
    | bin _ _ a b | cmp _ _ _ a b =>
      simp only [Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at checked
      simp only [Pat.subst, KSort.subst_id, Pat.every, Pat.fold, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true]
      refine ⟨?_, h.nodes a checked.2.1, h.nodes b checked.2.2⟩
      simpa only [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, h.result] using checked.1
    | lit _ => exact checked
    | _ => simpa only [Pat.subst, KSort.subst_id] using checked

  theorem TypedTerms.list {θ : Var → Option Pat} (h : TypedTerms sig θ) (ps : List Pat)
      (checked : ∀ p ∈ ps, p.every (P1.nodeOK sig []) = true) :
      ∀ q ∈ Pat.substList KSort.var θ ps, q.every (P1.nodeOK sig []) = true := by
    cases ps with
    | nil => exact checked
    | cons p ps =>
      rw [Pat.substList, List.forall_mem_cons]
      exact ⟨h.nodes p (checked p (.head _)), h.list ps (fun a ha => checked a (.tail _ ha))⟩
end

theorem TypedTerms.substitute (h : TypedTerms sig θ) (hp : Checked sig [] s p) :
    Checked sig [] s (p.subst KSort.var θ) :=
  ⟨(h.result p).trans hp.1, h.nodes p hp.2⟩

namespace Bindings

variable {env : Bindings} {x : Var} {M : Model} {ctx : Context}

theorem Typed.nil (sig : Signature) : Typed sig [] :=
  fun _ _ h => nomatch h

theorem Typed.cons (h : Typed sig env) (hp : Guards.Checked sig [] x.ty p) :
    Typed sig ((x,p) :: env) := by
  intro y v hit
  dsimp only at hit
  by_cases same : y = x
  · subst y
    rw [List.lookup_cons_self] at hit
    cases hit
    exact hp
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr same] at hit
    exact h y v hit

theorem Typed.interpreted (typed : Typed ctx.sig env) (b : Normalize.Basis ctx M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var) : Interpreted ctx ρ env := by
  intro x q hit one
  have hp := typed x q hit
  obtain ⟨z, same⟩ := b.single ρ sorted q hp.2 one
  have inside := (b.sorted sorted hp).inside z ((same z).mpr rfl)
  rw [KSort.subst_id] at inside
  exact ⟨z, inside, funext fun y => propext (same y)⟩

end Bindings
end KoreLean.Exec

namespace KoreLean.Exec

open Guards

/-- Argument lists of two checked applications at the same head are
    checked against one and the same instantiated profile. -/
structure Aligned (sig : Signature) (ts : List KSort) (ps qs : List Pat) : Prop where
  left : P1.argumentsOK sig ps ts = true
  right : P1.argumentsOK sig qs ts = true
  first : ∀ p ∈ ps, p.every (P1.nodeOK sig []) = true
  second : ∀ q ∈ qs, q.every (P1.nodeOK sig []) = true

variable {sig : Signature} {s : KSort} {ts : List KSort} {ps qs : List Pat} {p q : Pat}
  {h : Head} {one : Pat → Bool} {env out : Bindings}

theorem aligned (a : Checked sig [] s (.app h ps)) (b : Checked sig [] s (.app h qs)) :
    ∃ ts, Written.Profiled sig ⟨h,ts,s⟩ ∧ Aligned sig ts ps qs := by
  obtain ⟨ts, profile, sorts, left, first⟩ := P1.checked_app a.2 a.1
  obtain ⟨us, other, _, right, second⟩ := P1.checked_app b.2 b.1
  have eq : ts = us := congrArg Prod.fst (Option.some.inj (profile.symm.trans other))
  subst us
  exact ⟨ts, ⟨profile, sorts⟩, left, right, first, second⟩

theorem Aligned.cons (a : Aligned sig ts (p :: ps) (q :: qs)) :
    ∃ t rest, ts = t :: rest ∧ Checked sig [] t p ∧ Checked sig [] t q ∧
      Aligned sig rest ps qs := by
  cases ts with
  | nil =>
    have bad := a.left
    simp [P1.argumentsOK] at bad
  | cons t ts =>
    obtain ⟨hp, left⟩ := P1.checked_args_cons a.left
    obtain ⟨hq, right⟩ := P1.checked_args_cons a.right
    exact ⟨t, ts, rfl, ⟨hp, a.first _ (.head _)⟩, ⟨hq, a.second _ (.head _)⟩,
      left, right, fun _ h => a.first _ (.tail _ h), fun _ h => a.second _ (.tail _ h)⟩

private theorem unchanged {test : Bool} (ok : Bindings.Typed sig env)
    (hit : (if test then some env else none) = some out) : Bindings.Typed sig out := by
  split at hit
  · cases hit; exact ok
  · contradiction

mutual
  theorem matchEquation_typed {s : KSort} (one : Pat → Bool) (env : Bindings) (p q : Pat)
      (out : Bindings) (ok : Bindings.Typed sig env)
      (hp : Checked sig [] s p) (hq : Checked sig [] s q)
      (hit : matchEquation one env p q = some out) : Bindings.Typed sig out := by
    cases p with
    | var x =>
      rw [matchEquation] at hit
      cases allowed : (!x.isSet && one q && q.closed) with
      | false =>
        rw [allowed] at hit
        change (none : Option Bindings) = some out at hit
        contradiction
      | true =>
        rw [allowed] at hit
        cases old : env.lookup x with
        | none =>
          rw [old] at hit
          have eq : (x,q) :: env = out := Option.some.inj hit
          subst out
          have ty : x.ty = s := Option.some.inj hp.1
          subst s
          exact Bindings.Typed.cons ok hq
        | some v =>
          rw [old] at hit
          exact unchanged (test := v == q) ok hit
    | app h ps =>
      cases q with
      | app g qs =>
        rw [matchEquation] at hit
        split at hit
        next eq =>
          have same := eq_of_beq eq
          subst g
          obtain ⟨ts, _, pair⟩ := aligned hp hq
          exact matchEquationArgs_typed one env ps qs out ok pair hit
        · contradiction
      | _ =>
        rw [matchEquation] at hit <;> try simp
        exact unchanged ok hit
    | _ =>
      rw [matchEquation] at hit <;> try simp
      exact unchanged ok hit

  theorem matchEquationArgs_typed {ts : List KSort} (one : Pat → Bool) (env : Bindings) (ps qs : List Pat)
      (out : Bindings) (ok : Bindings.Typed sig env) (a : Aligned sig ts ps qs)
      (hit : matchEquationArgs one env ps qs = some out) : Bindings.Typed sig out := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact ok
      | cons _ _ => contradiction
    | cons p ps =>
      cases qs with
      | nil => contradiction
      | cons q qs =>
        rw [matchEquationArgs] at hit
        change (matchEquation one env p q).bind
          (fun mid => matchEquationArgs one mid ps qs) = some out at hit
        obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨t, tail, _, hp, hq, pair⟩ := a.cons
        have typed := matchEquation_typed one env p q mid ok hp hq first
        exact matchEquationArgs_typed one mid ps qs out typed pair rest
end

end KoreLean.Exec

namespace KoreLean.Exec.Match

open Guards

/-- Agreement with a binding concerns the actual rule valuation. Its
    closed right side can be read in any ambient valuation. -/
def Fits {M : Model} (ρ : Valuation M) (env : Bindings) : Prop :=
  ∀ x p, env.lookup x = some p → ∀ ξ, M.denotes ξ p = M.denotes ρ (.var x)

variable {ctx : Context} {M : Model} {ρ η : Valuation M} {env out more : Bindings}
  {s : KSort} {p q : Pat}

theorem Fits.nil (ρ : Valuation M) : Fits ρ [] := by
  intro _ _ h
  contradiction

theorem Fits.prior (h : Fits ρ out) (ext : Bindings.Extends out env) : Fits ρ env :=
  fun x p hit => h x p (ext x p hit)

theorem Fits.cons {x : Var} (h : Fits ρ env)
    (eq : ∀ ξ, M.denotes ξ p = M.denotes ρ (.var x)) : Fits ρ ((x,p) :: env) := by
  intro y q found
  by_cases same : y = x
  · subst y
    rw [List.lookup_cons_self] at found
    cases found
    exact eq
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr same] at found
    exact h y q found

theorem Fits.assigned (h : Fits ρ env) : ρ.WithTerms ρ (fun x => env.lookup x) := by
  intro x
  unfold Valuation.ReplacesAt
  dsimp only
  cases found : env.lookup x with
  | none => simp only [Var.subst_id, SortEnv.thenSubst_id]
  | some p =>
    rw [SortEnv.thenSubst_id]
    exact h x p found

theorem Fits.of_terms (h : ρ.WithTerms η (fun x => env.lookup x)) : Fits η env := by
  intro x p found
  have atX := h x
  unfold Valuation.ReplacesAt at atX
  simp only [found, SortEnv.thenSubst_id] at atX
  exact atX

/-- An effect records precisely the two directions needed by the rule
    optimizer. Denoting both patterns forces the newly added bindings.
    Conversely, a valuation fitting all bindings makes the shape test
    redundant on every element of the source. -/
structure Effect {α : Type} (ctx : Context) (M : Model) (env out : Bindings)
    (left right : Valuation M → Region α) : Prop where
  typed : Bindings.Typed ctx.sig out
  extendsEnv : Bindings.Extends out env
  force : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → Fits ρ env →
    ∀ z, left ρ z → right ρ z → Fits ρ out
  covers : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → Fits ρ out →
    Included (right ρ) (left ρ)

abbrev Tree (ctx : Context) (M : Model) (env out : Bindings) (p q : Pat) :=
  Effect ctx M env out (fun ρ => M.denotes ρ p) (fun ρ => M.denotes ρ q)

abbrev Args (ctx : Context) (M : Model) (env out : Bindings) (ps qs : List Pat) :=
  Effect ctx M env out (fun ρ => M.denoteArgs KSort.var ρ ps) (fun ρ => M.denoteArgs KSort.var ρ qs)

theorem Effect.refl {α : Type} (f : Valuation M → Region α) (ok : Bindings.Typed ctx.sig env) :
    Effect ctx M env env f f :=
  ⟨ok, Bindings.Extends.refl _, fun _ _ h _ _ _ => h, fun _ _ _ _ h => h⟩

theorem same (ok : Bindings.Typed ctx.sig env)
    (hit : (if p == q then some env else none) = some out) : Tree ctx M env out p q := by
  split at hit
  next eq =>
    have same := eq_of_beq eq
    subst p
    cases hit
    exact Effect.refl _ ok
  · contradiction

theorem element {x : Var} (b : Normalize.Basis ctx M) (ok : Bindings.Typed ctx.sig env)
    (hp : Checked ctx.sig [] s (.var x)) (hq : Checked ctx.sig [] s q)
    (closed : q.closed = true) (hit : ctx.bindTree env (.var x) q = some out) :
    Tree ctx M env out (.var x) q := by
  have ty : x.ty = s := Option.some.inj hp.1
  subst s
  rw [Context.bindTree] at hit
  cases read : (!x.isSet && ctx.singleton q) with
  | false =>
    rw [read] at hit
    change (none : Option Bindings) = some out at hit
    contradiction
  | true =>
    rw [read] at hit
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at read
    cases old : env.lookup x with
    | some p =>
      rw [old] at hit
      change (if p == q then some env else none) = some out at hit
      split at hit
      next eq =>
        have same := eq_of_beq eq
        subst p
        cases hit
        refine ⟨ok, Bindings.Extends.refl _, fun _ _ h _ _ _ => h, ?_⟩
        intro ρ _ fit z hz
        exact (fit x q old ρ) ▸ hz
      · contradiction
    | none =>
      rw [old] at hit
      have eq : (x,q) :: env = out := Option.some.inj hit
      subst out
      refine ⟨Bindings.Typed.cons ok hq, Bindings.Extends.cons old q, ?_, ?_⟩
      · intro ρ sorted fit z hz hqz
        have value : z = ρ.elem x := (Model.elem_iff read.1).mp hz
        obtain ⟨a, singleton⟩ := b.single ρ sorted q hq.2 read.2
        have chosen : a = ρ.elem x := ((singleton z).mp hqz).symm.trans value
        apply fit.cons
        intro ξ
        refine (Model.denote_closed KSort.var ξ ρ (P1.binderKinds_of_nodes hq.2) closed).trans ?_
        funext y
        apply propext
        rw [chosen] at singleton
        exact (singleton y).trans (Model.elem_iff read.1).symm
      · intro ρ _ fit z hz
        have same := fit x q List.lookup_cons_self ρ
        exact same ▸ hz

theorem cons {ps qs : List Pat} (a : Tree ctx M env out p q)
    (b : Args ctx M out more ps qs) : Args ctx M env more (p :: ps) (q :: qs) := by
  refine ⟨b.typed, b.extendsEnv.trans a.extendsEnv, ?_, ?_⟩
  · intro ρ sorted fit xs left right
    rw [Model.denoteArgs] at left right
    obtain ⟨z, zs, rfl, hz, rest⟩ := left
    obtain ⟨y, ys, eq, hy, tail⟩ := right
    cases eq
    exact b.force ρ sorted (a.force ρ sorted fit z hz hy) zs rest tail
  · intro ρ sorted fit xs right
    rw [Model.denoteArgs] at right ⊢
    obtain ⟨y, ys, rfl, hy, tail⟩ := right
    exact ⟨y, ys, rfl, a.covers ρ sorted (fit.prior b.extendsEnv) y hy,
      b.covers ρ sorted fit ys tail⟩

end KoreLean.Exec.Match

namespace KoreLean.Exec.Match

open Guards

def Decomposes (ctx : Context) (M : Model) : Prop :=
  ∀ op, Written.Profiled ctx.sig op → ctx.injective op.head = true → M.Injective op

theorem decomposes {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame}
    (valid : P1.Answerable x) (hw : w.Realizes std x) :
    Decomposes (Context.make x host) w.M := by
  intro op typed check
  exact Context.injective_sound valid hw (by rw [hw.2.1]; exact typed) check

variable {ctx : Context} {M : Model} {s : KSort} {ts : List KSort}
  {env out : Bindings} {ps qs : List Pat}

theorem app (b : Normalize.Basis ctx M) {h : Head}
    (inj : M.Injective ⟨h,ts,s⟩) (pair : Aligned ctx.sig ts ps qs)
    (args : Args ctx M env out ps qs) :
    Tree ctx M env out (.app h ps) (.app h qs) := by
  refine ⟨args.typed, args.extendsEnv, ?_, ?_⟩
  · intro ρ sorted fit z left right
    rw [Model.denotes, Model.denote, Head.subst_id] at left right
    obtain ⟨xs, a, l⟩ := left
    obtain ⟨ys, c, r⟩ := right
    have eq := inj xs ys (b.model.args_of_every ps ts pair.first pair.left ρ sorted xs a)
      (b.model.args_of_every qs ts pair.second pair.right ρ sorted ys c) z l r
    subst ys
    exact args.force ρ sorted fit xs a c
  · intro ρ sorted fit z right
    rw [Model.denotes, Model.denote] at right ⊢
    obtain ⟨xs, inputs, rel⟩ := right
    exact ⟨xs, args.covers ρ sorted fit xs inputs, rel⟩

mutual
  theorem tree {s : KSort} (b : Normalize.Basis ctx M) (inj : Decomposes ctx M)
      (env : Bindings) (p q : Pat) (out : Bindings) (ok : Bindings.Typed ctx.sig env)
      (hp : Checked ctx.sig [] s p) (hq : Checked ctx.sig [] s q) (closed : q.closed = true)
      (hit : ctx.bindTree env p q = some out) : Tree ctx M env out p q := by
    cases p with
    | var x => exact element b ok hp hq closed hit
    | app h ps =>
      cases q with
      | app g qs =>
        rw [Context.bindTree] at hit
        cases heads : (h == g) with
        | false =>
          rw [heads] at hit
          change (none : Option Bindings) = some out at hit
          contradiction
        | true =>
          have eq := eq_of_beq heads
          subst g
          rw [heads] at hit
          cases args : (ps == qs) with
          | true =>
            rw [args] at hit
            have eq : env = out := Option.some.inj hit
            have inputs := eq_of_beq args
            subst out
            subst qs
            exact Effect.refl _ ok
          | false =>
            rw [args] at hit
            cases check : ctx.injective h with
            | false =>
              rw [check] at hit
              change (none : Option Bindings) = some out at hit
              contradiction
            | true =>
              rw [check] at hit
              obtain ⟨ts, typed, pair⟩ := aligned hp hq
              have effect := arguments b inj env ps qs out ok pair (Pat.closed_app_children closed) hit
              exact app b (inj _ typed check) pair effect
      | _ =>
        rw [Context.bindTree] at hit <;> try simp
        exact same ok hit
    | bin op t left right =>
      cases op with
      | conj =>
        have eq : t = s := Option.some.inj hp.1
        subst t
        rw [Context.bindTree] at hit
        obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp hit
        have a := tree b inj env left q mid ok hp.binary.1 hq closed first
        have c := tree b inj mid right q out a.typed hp.binary.2 hq closed rest
        refine ⟨c.typed, c.extendsEnv.trans a.extendsEnv, ?_, ?_⟩
        · intro ρ sorted fit z h hz
          exact c.force ρ sorted (a.force ρ sorted fit z h.1 hz) z h.2 hz
        · intro ρ sorted fit z hz
          exact ⟨a.covers ρ sorted (fit.prior c.extendsEnv) z hz, c.covers ρ sorted fit z hz⟩
      | _ =>
        rw [Context.bindTree] at hit <;> try simp
        exact same ok hit
    | top t =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have outEq : env = out := Option.some.inj hit
      subst out
      exact ⟨ok, Bindings.Extends.refl _, fun _ _ h _ _ _ => h,
        fun _ sorted _ => (b.sorted sorted hq).inside⟩
    | _ =>
      rw [Context.bindTree] at hit <;> try simp
      exact same ok hit

  theorem arguments {ts : List KSort} (b : Normalize.Basis ctx M) (inj : Decomposes ctx M)
      (env : Bindings) (ps qs : List Pat) (out : Bindings) (ok : Bindings.Typed ctx.sig env)
      (pair : Aligned ctx.sig ts ps qs) (closed : ∀ q ∈ qs, q.closed = true)
      (hit : ctx.bindArgs env ps qs = some out) : Args ctx M env out ps qs := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact Effect.refl _ ok
      | cons _ _ => contradiction
    | cons p ps =>
      cases qs with
      | nil => contradiction
      | cons q qs =>
        rw [Context.bindArgs] at hit
        change (ctx.bindTree env p q).bind
          (fun mid => ctx.bindArgs mid ps qs) = some out at hit
        obtain ⟨mid, head, rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨t, tail, _, hp, hq, good⟩ := pair.cons
        have a := tree b inj env p q mid ok hp hq (closed q (.head _)) head
        exact cons a (arguments b inj mid ps qs out a.typed good (fun q h => closed q (.tail _ h)) rest)
end

theorem uniform (b : Normalize.Basis ctx M) (inj : Decomposes ctx M)
    {p q : Pat} (hp : Checked ctx.sig [] s p) (hq : Sweep.Domain ctx.sig s q)
    (hit : ctx.bindTree [] p q = some out) :
    Bindings.Checked ctx.singleton out ∧ Tree ctx M [] out p q := by
  have closed : q.closed = true := List.isEmpty_iff.mpr hq.free
  exact ⟨(ctx.bindTree_checked [] p q out (Bindings.Checked.nil _) closed hit).1,
    tree b inj [] p q out (Bindings.Typed.nil _) hp hq.checked closed hit⟩

end KoreLean.Exec.Match
