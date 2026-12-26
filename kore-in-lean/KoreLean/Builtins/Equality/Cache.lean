import KoreLean.Builtins.Collections.Roles
import KoreLean.Interpreter.Facts
import KoreLean.Proofs.WrittenCover

namespace KoreLean.Exec.Context

theorem app_profile {sig : Signature} {h : Head} {ps : List Pat}
    (ok : (Pat.app h ps).every (P1.nodeOK sig []) = true) :
    ∃ ts s, Written.Profiled sig ⟨h, ts, s⟩ ∧ P1.argumentsOK sig ps ts = true ∧
      ∀ p ∈ ps, p.every (P1.nodeOK sig []) = true := by
  cases found : sig.profile? h with
  | none =>
    have node := P1.checked_node ok
    simp [P1.nodeOK, found] at node
  | some pair =>
    obtain ⟨ts, s⟩ := pair
    have out : sig.result? (.app h ps) = some s := by simp [Signature.result?, found]
    obtain ⟨us, decl, sorts, typed, children⟩ := P1.checked_app ok out
    exact ⟨us, s, ⟨decl, sorts⟩, typed, children⟩

theorem all_fold {f : Pat → List Bool → Bool} {ps : List Pat}
    (ok : (Pat.foldList f ps).all id = true) : ∀ p ∈ ps, p.fold f = true := by
  induction ps with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons p ps ih =>
    rw [Pat.foldList, List.all_cons, Bool.and_eq_true] at ok
    exact List.forall_mem_cons.mpr ⟨ok.1, ih ok.2⟩

end KoreLean.Exec.Context

namespace KoreLean.Builtin.Collections.SingletonKeys

@[inline] def candidate (f : @& Formula) : Bool :=
  match f.body with
  | .bin .disj s (.app _ []) (.bot t) => decide (s = item ∧ t = item ∧ f.params = [])
  | _ => false

structure CoverIndex where
  source : List Formula
  candidates : List Formula
  exactFilter : candidates = source.filter candidate

def prepare (sig : Signature) : CoverIndex :=
  let fs := sig.axioms
  ⟨fs,fs.filter candidate,rfl⟩

end KoreLean.Builtin.Collections.SingletonKeys

namespace KoreLean.Builtin.Equality

private def roleTable (base : Signature) (k : Collections.Kind) :=
  Exec.Memo.build base.sorts.keys fun n =>
    Thunk.mk fun _ => Collections.roles? base k (.app n [])

abbrev Resolver := {f : Signature → Collections.Kind → KSort → Option Collections.Roles //
  f = Collections.roles?}

private def prepareRoles (base : Signature) : Resolver :=
  let lists := Thunk.mk fun _ => roleTable base .list
  let sets := Thunk.mk fun _ => roleTable base .set
  let maps := Thunk.mk fun _ => roleTable base .map
  let table : ∀ k : Collections.Kind, Exec.Memo (fun n => Thunk.mk fun _ =>
      Collections.roles? base k (.app n [])) := fun k => match k with
    | .list => lists.get
    | .set => sets.get
    | .map => maps.get
  let lookup : ∀ (sig : Signature) (k : Collections.Kind) (s : KSort),
      {r // r = Collections.roles? sig k s} := fun sig k s =>
    match s with
    | .app n [] =>
      let memo := table k
      Collections.checkedRoles base sig k n (memo.get n).get (by
        rw [Exec.Memo.get_eq]; rfl)
    | t => ⟨Collections.roles? sig k t,rfl⟩
  ⟨fun sig k s => (lookup sig k s).val, funext fun sig => funext fun k =>
    funext fun s => (lookup sig k s).property⟩

/-- Build once from the selected scope and readings. Host calls then
    reuse the same head tests as the interpreter. The same ground edge test
    supplies direct injections to rewriting, equation matching and hooks. -/
structure Cache where
  one : Head → Bool
  /-- Evidence from marks and sentences, subject to the t764 comparison policy. -/
  injectiveEvidence : Head → Bool
  injectiveOn : Head → List Pat → List Pat → Bool
  separate : Head → Head → Bool
  below : KSort → KSort → Bool
  covers : Thunk (Option Collections.SingletonKeys.CoverIndex) := .mk fun _ => none
  roles : Resolver := ⟨Collections.roles?,rfl⟩

def Cache.Sound (cache : Cache) (sig : Signature) (M : Model) : Prop :=
  (∀ f, Written.Profiled sig f → cache.one f.head = true → M.Functional f) ∧
  (∀ f, Written.Profiled sig f → cache.injectiveEvidence f.head = true → M.Injective f) ∧
  (∀ f g, Written.Profiled sig f → Written.Profiled sig g → f.result = g.result →
    cache.separate f.head g.head = true → M.Disjoint f g) ∧
  (∀ f, Written.Profiled sig f → ∀ ps qs, cache.injectiveOn f.head ps qs = true →
    M.InjectiveOn f ps qs) ∧
  (∀ a b, cache.below a b = true → Below sig a b)

abbrev direct := Exec.Context.directInjection

def Cache.ofContext (ctx : Exec.Context) : Cache where
  one := ctx.functional
  injectiveEvidence := ctx.injectiveEvidence
  injectiveOn := ctx.injectiveOn
  separate := ctx.separated
  below := ctx.strictlyBelow
  covers := .mk fun _ => some (Collections.SingletonKeys.prepare ctx.sig)
  roles := prepareRoles ctx.sig

end KoreLean.Builtin.Equality
