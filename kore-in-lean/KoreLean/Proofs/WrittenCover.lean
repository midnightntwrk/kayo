import KoreLean.Interpreter.Consistency
import KoreLean.Semantics.Applications
import KoreLean.Semantics.Written
import KoreLean.Proofs.Sorting

namespace KoreLean.Written

/-- One occurrence of a symbol, at an instance of the axiom's sort parameters.
    The variable sorts determine the input tuple. A separate profile check
    will identify this operation with a particular declaration. -/
def argumentSorts (σ : SortEnv) (vs : List Var) := vs.map fun x => x.ty.subst σ

def operation (σ : SortEnv) (h : Head) (vs : List Var) (s : KSort) : Operation :=
  ⟨h.subst σ, argumentSorts σ vs, s.subst σ⟩

def Elements (vs : List Var) : Prop := ∀ x ∈ vs, x.isSet = false

variable {M : Model} {sig : Signature} {σ : SortEnv} {ρ : Valuation M}
  {vs ws : List Var} {xs ys : List M.Val} {z : M.Val}

theorem map_put (ρ : Valuation M) {x : Var} (fresh : x ∉ vs) (v : M.Val) :
    vs.map (ρ.put x v).elem = vs.map ρ.elem := by
  refine List.map_congr_left fun y hy => ?_
  have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
  simp [Valuation.put, ne]

theorem assign (seed : ρ.Sorted sig σ) (unique : vs.Nodup)
    (typed : M.TypedArgs (argumentSorts σ vs) xs) :
    ∃ η : Valuation M, η.Sorted sig σ ∧ vs.map η.elem = xs ∧
      ∀ y, y ∉ vs → η.elem y = ρ.elem y := by
  induction vs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨ρ, seed, rfl, fun _ _ => rfl⟩
    | cons _ _ => exact False.elim typed
  | cons v vs ih =>
    cases xs with
    | nil => exact False.elim typed
    | cons x xs =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
      obtain ⟨η, hη, values, keep⟩ := ih rest typed.2
      refine ⟨η.put v x, hη.put (x := v) typed.1, ?_, ?_⟩
      · rw [List.map_cons, map_put η fresh, values]
        simp [Valuation.put]
      · intro y hy
        have ne : y ≠ v := fun h => hy (List.mem_cons.mpr (.inl h))
        have tail : y ∉ vs := fun h => hy (.tail _ h)
        simp [Valuation.put, ne, keep y tail]

theorem assign_both (seed : ρ.Sorted sig σ) (unique : (vs ++ ws).Nodup)
    (left : M.TypedArgs (argumentSorts σ vs) xs) (right : M.TypedArgs (argumentSorts σ ws) ys) :
    ∃ η : Valuation M, η.Sorted sig σ ∧ vs.map η.elem = xs ∧ ws.map η.elem = ys := by
  obtain ⟨lv, rw', apart⟩ := List.nodup_append.mp unique
  obtain ⟨η, hη, hleft, _⟩ := assign seed lv left
  obtain ⟨ν, hν, hright, kept⟩ := assign hη rw' right
  refine ⟨ν, hν, ?_, hright⟩
  exact (List.map_congr_left (fun v hv => kept v (fun mem => apart v hv v mem rfl))).trans hleft

theorem denoteArgs_iff (σ : SortEnv) (ρ : Valuation M) (elem : Elements vs) (xs : List M.Val) :
    M.denoteArgs σ ρ (vs.map Pat.var) xs ↔ xs = vs.map ρ.elem := by
  induction vs generalizing xs with
  | nil => rw [List.map_nil, List.map_nil, Model.denoteArgs]
  | cons v vs ih =>
    rw [List.map_cons, List.map_cons, Model.denoteArgs]
    have head : ∀ y, M.denote σ ρ (.var v) y ↔ y = ρ.elem v :=
      fun _ => Model.elem_iff (elem v (.head _))
    have tail := ih (fun y hy => elem y (.tail _ hy))
    constructor
    · rintro ⟨x, ys, rfl, hx, hy⟩
      rw [(head x).mp hx, (tail ys).mp hy]
    · rintro rfl
      exact ⟨ρ.elem v, vs.map ρ.elem, rfl, (head _).mpr rfl, (tail _).mpr rfl⟩

theorem app_iff {h : Head} (elem : Elements vs) :
    M.denote σ ρ (.app h (vs.map Pat.var)) z ↔ M.rel (h.subst σ) (vs.map ρ.elem) z := by
  rw [Model.denote]
  constructor
  · rintro ⟨xs, hx, rel⟩
    rwa [← (denoteArgs_iff σ ρ elem xs).mp hx]
  · exact fun rel => ⟨_, (denoteArgs_iff σ ρ elem _).mpr rfl, rel⟩

end KoreLean.Written

namespace KoreLean.Written

/-- Satisfaction at one ground sort substitution. This is a uniform
    premise over the original variables, before choosing argument tuples. -/
def HoldsAt (M : Model) (sig : Signature) (σ : SortEnv) (t : KSort) (p : Pat) : Prop :=
  ∀ η : Valuation M, η.Sorted sig σ →
    Included (M.carrier (t.subst σ)) (M.denote σ η p)

variable {M : Model} {sig : Signature} {σ : SortEnv} {t : KSort} {p : Pat}
  {h : Head} {vs : List Var} {v : Var}

theorem holds_at {f : Formula} (ax : M.Satisfies sig f) (out : sig.result? f.body = some t)
    (ground : GroundEnv sig f.params σ) : HoldsAt M sig σ t f.body :=
  ax t out σ ground

private theorem put_self (ρ : Valuation M) (x : Var) : ρ.put x (ρ.elem x) = ρ := by
  have same : (fun y => if y == x then ρ.elem x else ρ.elem y) = ρ.elem := by
    funext y
    by_cases h : y = x <;> simp [h]
  rw [Valuation.put, same]

theorem HoldsAt.drop_all {x : Var} (ax : HoldsAt M sig σ t (.bind .all t x p))
    (valid : sig.sortOK [] (x.ty.subst σ) = true) : HoldsAt M sig σ t p := by
  intro η hη z hz
  have h := ax η hη z hz
  rw [Model.denote, Model.quantify] at h
  have body := h.2 (η.elem x) (hη x valid).1
  rwa [put_self] at body

def ValueEquation (v : Var) (p : Pat) (lhs rhs : Pat) : Prop :=
  (lhs = .var v ∧ rhs = p) ∨ (lhs = p ∧ rhs = .var v)

private theorem equation_iff {lhs rhs : Pat} (form : ValueEquation v p lhs rhs)
    {η : Valuation M} {s u : KSort} {z : M.Val}
    (holds : M.denote σ η (.cmp .eq s u lhs rhs) z) :
    SameRegion (M.denote σ η (.var v)) (M.denote σ η p) := by
  rw [Model.denote, Model.compareRegion] at holds
  rcases form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact holds.2
  · exact fun x => (holds.2 x).symm

/-- F1. The existential witness is the sole output of the relation.
    The predicate's result carrier needs a witness to read back equality. -/
theorem unique_output {lhs rhs : Pat} {s u : KSort}
    (ax : HoldsAt M sig σ t (.bind .ex t v (.cmp .eq s u lhs rhs)))
    (form : ValueEquation v (.app h (vs.map Pat.var)) lhs rhs)
    (valid : sig.sortOK [] (t.subst σ) = true) (hm : M.Sorted sig)
    (kind : v.isSet = false) (elem : Elements vs) (fresh : (v :: vs).Nodup)
    (xs : List M.Val) (typed : M.TypedArgs (argumentSorts σ vs) xs) :
    ∃ y, ∀ z, M.rel (h.subst σ) xs z ↔ z = y := by
  obtain ⟨w, hw⟩ := hm.nonempty _ valid
  obtain ⟨ρ, hρ⟩ := Exec.valuation_exists hm σ w
  obtain ⟨away, nd⟩ := List.nodup_cons.mp fresh
  obtain ⟨η, hη, values, _⟩ := assign hρ nd typed
  have holds := ax η hη w hw
  rw [Model.denote, Model.quantify] at holds
  obtain ⟨y, _, body⟩ := holds
  have same := equation_iff form body
  refine ⟨y, ?_⟩
  intro z
  have eq := same z
  rw [Model.elem_iff kind, app_iff elem, map_put η away, values] at eq
  simpa [Valuation.put] using eq.symm

theorem functional {lhs rhs : Pat} {s u : KSort}
    (ax : HoldsAt M sig σ t (.bind .ex t v (.cmp .eq s u lhs rhs)))
    (form : ValueEquation v (.app h (vs.map Pat.var)) lhs rhs)
    (valid : sig.sortOK [] (t.subst σ) = true) (hm : M.Sorted sig)
    (kind : v.isSet = false) (elem : Elements vs) (fresh : (v :: vs).Nodup) :
    M.Functional (operation σ h vs v.ty) := by
  have unique := unique_output ax form valid hm kind elem fresh
  constructor
  · intro xs typed
    obtain ⟨y, only⟩ := unique xs typed
    exact ⟨y, (only y).mpr rfl⟩
  · intro xs typed a b ha hb
    obtain ⟨_, only⟩ := unique xs typed
    exact ((only a).mp ha).trans ((only b).mp hb).symm

end KoreLean.Written

namespace KoreLean.Written

/-- The axiom's argument variables describe the declared input sorts at
    this instance, and every supplied sort argument is valid. -/
def Profiled (sig : Signature) (op : Operation) : Prop :=
  sig.profile? op.head = some (op.args, op.result) ∧ op.head.sorts.all (sig.sortOK []) = true

variable {M : Model} {sig : Signature} {σ : SortEnv} {s t : KSort}
  {h k : Head} {vs ws : List Var} {zs : List Pat}

theorem Profiled.carrier {op : Operation} (hp : Profiled sig op) (hm : M.Sorted sig)
    {z : M.Val} (p : M.Produces op z) : M.carrier op.result z := by
  obtain ⟨xs, tx, rel⟩ := p
  exact hm.symbols op.head op.args op.result hp.1 hp.2 xs tx z rel

/-- F2. Both argument tuples are assigned in one valuation.
    It suffices to sort the first occurrence to use the negation axiom. -/
theorem disjoint (hm : M.Sorted sig) (profile : Profiled sig (operation σ h vs s))
    (ax : HoldsAt M sig σ s (.un .neg s (.bin .conj t
      (.app h (vs.map Pat.var)) (.app k (ws.map Pat.var)))))
    (left : Elements vs) (right : Elements ws) (fresh : (vs ++ ws).Nodup) :
    M.Disjoint (operation σ h vs s) (operation σ k ws s) := by
  intro z a b
  have inside := profile.carrier hm a
  obtain ⟨xs, tx, hx⟩ := a
  obtain ⟨ys, ty, hy⟩ := b
  obtain ⟨ρ, hρ⟩ := Exec.valuation_exists hm σ z
  obtain ⟨η, hη, first, second⟩ := assign_both (vs := vs) (ws := ws) hρ fresh tx ty
  have holds := ax η hη z inside
  rw [Model.denote, Model.unary, Model.denote, Model.binary] at holds
  simp only [app_iff left, app_iff right, first, second] at holds
  exact holds.2 ⟨hx, hy⟩

/-- F3 may reverse either component conjunction independently. -/
inductive Components : List Var → List Var → List Pat → Prop where
  | nil : Components [] [] []
  | cons {x y : Var} {a b : Pat} {s : KSort} {xs ys ps} :
      ((a = .var x ∧ b = .var y) ∨ (a = .var y ∧ b = .var x)) →
      Components xs ys ps → Components (x :: xs) (y :: ys) (.bin .conj s a b :: ps)

private theorem component_eq {ρ : Valuation M} {z : M.Val} {x y : Var} {a b : Pat}
    (form : (a = .var x ∧ b = .var y) ∨ (a = .var y ∧ b = .var x))
    (hx : x.isSet = false) (hy : y.isSet = false)
    (mem : M.denote σ ρ (.bin .conj s a b) z) : ρ.elem x = ρ.elem y := by
  rw [Model.denote, Model.binary] at mem
  rcases form with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ((Model.elem_iff hx).mp mem.1).symm.trans ((Model.elem_iff hy).mp mem.2)
  · exact ((Model.elem_iff hx).mp mem.2).symm.trans ((Model.elem_iff hy).mp mem.1)

theorem Components.equal {ρ : Valuation M} {values : List M.Val} (form : Components vs ws zs)
    (left : Elements vs) (right : Elements ws) (mem : M.denoteArgs σ ρ zs values) :
    vs.map ρ.elem = ws.map ρ.elem := by
  induction form generalizing values with
  | nil => rfl
  | cons pair _ ih =>
    rw [Model.denoteArgs] at mem
    obtain ⟨z, rest, _, head, tail⟩ := mem
    have eq := component_eq pair (left _ (.head _)) (right _ (.head _)) head
    have same := ih (fun _ h => left _ (.tail _ h)) (fun _ h => right _ (.tail _ h)) tail
    rw [List.map_cons, List.map_cons, eq, same]

/-- F3. A shared result forces the conjunction on the right to have an
    argument tuple. Its coordinates witness agreement of the two inputs. -/
theorem injective (hm : M.Sorted sig) (profile : Profiled sig (operation σ h vs s))
    (ax : HoldsAt M sig σ s (.bin .imp s (.bin .conj t
      (.app h (vs.map Pat.var)) (.app h (ws.map Pat.var))) (.app h zs)))
    (left : Elements vs) (right : Elements ws) (fresh : (vs ++ ws).Nodup)
    (same : argumentSorts σ vs = argumentSorts σ ws) (form : Components vs ws zs) :
    M.Injective (operation σ h vs s) := by
  intro xs ys tx ty z hx hy
  have inside := profile.carrier hm (z := z) ⟨xs, tx, hx⟩
  have valid : M.TypedArgs (argumentSorts σ ws) ys := by rw [← same]; exact ty
  obtain ⟨ρ, hρ⟩ := Exec.valuation_exists hm σ z
  obtain ⟨η, hη, first, second⟩ := assign_both (vs := vs) (ws := ws) hρ fresh tx valid
  have holds := ax η hη z inside
  rw [Model.denote, Model.binary] at holds
  have rel : M.denote σ η (.app h zs) z := by
    apply holds.2
    rw [Model.denote, Model.binary]
    simp only [app_iff left, app_iff right, first, second]
    exact ⟨hx, hy⟩
  rw [Model.denote] at rel
  obtain ⟨_, args, _⟩ := rel
  exact first.symm.trans ((form.equal left right args).trans second)

end KoreLean.Written

namespace KoreLean.Written

/-- A one-layer cover may mention a generator at several disjuncts.
    The proof uses no freeness or injectivity of its generators. -/
inductive Cover : Pat → List Head → Prop where
  | empty {s} : Cover (.bot s) []
  | app {h ps} : Cover (.app h ps) [h]
  | union {s p q hs ks} : Cover p hs → Cover q ks → Cover (.bin .disj s p q) (hs ++ ks)
  | existsVar {s x p hs} : Cover p hs → Cover (.bind .ex s x p) hs

def Listed (sig : Signature) (hs : List Head) (op : Operation) : Prop :=
  op.head ∈ hs ∧ Profiled sig op

variable {M : Model} {sig : Signature} {σ : SortEnv} {s : KSort}
  {p : Pat} {hs : List Head}

theorem Cover.produces (hm : M.Sorted sig) (form : Cover p hs)
    (ok : p.every (P1.nodeOK sig []) = true) (out : sig.result? p = some s)
    {η : Valuation M} (sorted : η.Sorted sig σ) {z : M.Val} (value : M.denote σ η p z) :
    ∃ f, Listed sig hs f ∧ f.result = s ∧ M.Produces f z := by
  induction form generalizing η with
  | empty =>
    rw [Model.denote] at value
    exact False.elim value
  | @app h ps =>
    obtain ⟨ts, prof, sorts, args, kids⟩ := P1.checked_app ok out
    rw [Model.denote] at value
    obtain ⟨xs, hxs, rel⟩ := value
    have same := Head.subst_ground σ h (sig.sortArgs_ground _ (List.all_eq_true.mp sorts))
    rw [same] at rel
    exact ⟨⟨h, ts, s⟩, ⟨.head _, prof, sorts⟩, rfl,
      xs, hm.args_of_every ps ts kids args η sorted xs hxs, rel⟩
  | @union t p q hs ks _ _ left right =>
    have eq : t = s := Option.some.inj out
    subst t
    obtain ⟨hp, hq, first, second⟩ := P1.checked_bin ok
    rw [Model.denote, Model.binary] at value
    cases value with
    | inl h =>
      obtain ⟨f, listed, result, produced⟩ := left (η := η) first hp sorted h
      exact ⟨f, ⟨List.mem_append_left _ listed.1, listed.2⟩, result, produced⟩
    | inr h =>
      obtain ⟨f, listed, result, produced⟩ := right (η := η) second hq sorted h
      exact ⟨f, ⟨List.mem_append_right _ listed.1, listed.2⟩, result, produced⟩
  | @existsVar t x p hs _ ih =>
    have eq : t = s := Option.some.inj out
    subst t
    obtain ⟨_, hp, child⟩ := P1.checked_bind ok
    rw [Model.denote, Model.quantify] at value
    obtain ⟨v, hv, body⟩ := value
    exact ih (η := η.put x v) child hp (sorted.put (x := x) hv) body

/-- Every carrier element belongs to a listed symbol's image. With an
    empty list this contradicts nonemptiness of a declared sort. -/
theorem noJunk (hm : M.Sorted sig) (form : Cover p hs)
    (ok : p.every (P1.nodeOK sig []) = true) (out : sig.result? p = some s)
    (ax : HoldsAt M sig KSort.var s p) :
    M.NoJunk s (Listed sig hs) (fun _ => False) := by
  intro z hz
  obtain ⟨η, sorted⟩ := Exec.valuation_exists hm KSort.var z
  have ht : M.carrier (s.subst KSort.var) z := by rw [KSort.subst_id]; exact hz
  exact .inr (form.produces hm ok out sorted (ax η sorted z ht))

theorem noJunk_of_axiom (text : Written sig M) {attrs : Attrs}
    (source : Formula.mk [] p attrs ∈ sig.axioms) (form : Cover p hs)
    (ok : p.every (P1.nodeOK sig []) = true) (out : sig.result? p = some s) :
    M.NoJunk s (Listed sig hs) (fun _ => False) :=
  noJunk text.sorted form ok out (holds_at (text.axioms _ source) out (fun _ h => by cases h))

end KoreLean.Written
