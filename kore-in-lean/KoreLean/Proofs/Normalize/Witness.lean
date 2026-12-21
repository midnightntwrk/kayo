import KoreLean.Proofs.Witness
import KoreLean.Proofs.Match.Tree
import KoreLean.Proofs.Normalize.Comparison
import KoreLean.Proofs.WrittenProfiles
import KoreLean.Semantics.Applications

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model} {s : KSort} {x : Var} {p v : Pat}

private theorem typed (check : Checked ctx.sig [] x.ty v) :
    TypedTerms ctx.sig (Witness.assign x v) := by
  intro y q found
  unfold Witness.assign at found
  split at found
  next same =>
    have eq := eq_of_beq same
    subst y
    cases found
    exact check
  · contradiction

mutual
  private theorem through_value (b : Basis ctx M) {ρ : Valuation M}
      (sorted : ρ.Sorted ctx.sig KSort.var) (elem : x.isSet = false) (p q : Pat) {t : KSort}
      (hp : Checked ctx.sig [] t p) (hq : Checked ctx.sig [] t q)
      (ok : Witness.through? ctx.injective x p q = some v) (z : M.Val)
      (l : M.denotes ρ p z) (r : M.denotes ρ q z) : M.denotes ρ v (ρ.elem x) := by
    cases p with
    | var y =>
      rw [Witness.through?] at ok
      split at ok
      next yes =>
        have eq := eq_of_beq (Bool.and_eq_true_iff.mp yes).1
        subst y
        cases ok
        rwa [(Model.elem_iff elem).mp l] at r
      next => contradiction
    | bin op u a c =>
      cases op with
      | conj =>
        have eq : u = t := Option.some.inj hp.1
        subst u
        obtain ⟨ha, hc⟩ := hp.binary
        change M.denotes ρ a z ∧ M.denotes ρ c z at l
        rw [Witness.through?] at ok
        cases left : Witness.through? ctx.injective x a q with
        | none =>
          rw [left] at ok
          exact through_value b sorted elem c q hc hq ok z l.2 r
        | some w =>
          rw [left] at ok
          cases ok
          exact through_value b sorted elem a q ha hq left z l.1 r
      | _ => simp [Witness.through?] at ok
    | app h ps =>
      cases q with
      | app g qs =>
        rw [Witness.through?] at ok
        split at ok
        next yes =>
          obtain ⟨same, mono⟩ := Bool.and_eq_true_iff.mp yes
          have eq := eq_of_beq same
          subst g
          obtain ⟨ts, prof, ground, args, children⟩ := P1.checked_app hp.2 hp.1
          obtain ⟨us, other, _, rest, others⟩ := P1.checked_app hq.2 hq.1
          have sorts : ts = us := congrArg Prod.fst (Option.some.inj (prof.symm.trans other))
          subst us
          rw [Model.denotes, Model.denote, Head.subst_id] at l r
          obtain ⟨xs, lx, hx⟩ := l
          obtain ⟨ys, ry, hy⟩ := r
          have eq := b.injective ⟨h, ts, t⟩ ⟨prof, ground⟩ mono xs ys
            (b.model.args_of_every ps ts children args ρ sorted xs lx)
            (b.model.args_of_every qs ts others rest ρ sorted ys ry) z hx hy
          subst ys
          exact throughArgs_value b sorted elem ps qs children others args rest ok xs lx ry
        next => contradiction
      | _ => simp [Witness.through?] at ok
    | _ => simp [Witness.through?] at ok

  private theorem throughArgs_value (b : Basis ctx M) {ρ : Valuation M}
      (sorted : ρ.Sorted ctx.sig KSort.var) (elem : x.isSet = false) (ps qs : List Pat)
      {ts : List KSort}
      (left : ∀ p ∈ ps, p.every (P1.nodeOK ctx.sig []) = true)
      (right : ∀ q ∈ qs, q.every (P1.nodeOK ctx.sig []) = true)
      (first : P1.argumentsOK ctx.sig ps ts = true) (second : P1.argumentsOK ctx.sig qs ts = true)
      (ok : Witness.throughArgs? ctx.injective x ps qs = some v) (xs : List M.Val)
      (l : M.denoteArgs KSort.var ρ ps xs) (r : M.denoteArgs KSort.var ρ qs xs) :
      M.denotes ρ v (ρ.elem x) := by
    cases ps with
    | nil => simp [Witness.throughArgs?] at ok
    | cons p ps =>
      cases qs with
      | nil => simp [Witness.throughArgs?] at ok
      | cons q qs =>
        cases ts with
        | nil => simp [P1.argumentsOK] at first
        | cons t ts =>
          obtain ⟨hp, tail⟩ := P1.checked_args_cons first
          obtain ⟨hq, rest⟩ := P1.checked_args_cons second
          rw [Model.denoteArgs] at l r
          obtain ⟨a, as', rfl, ha, hs⟩ := l
          obtain ⟨c, cs, eq, hc, ht⟩ := r
          cases eq
          rw [Witness.throughArgs?] at ok
          cases head : Witness.through? ctx.injective x p q with
          | none =>
            rw [head] at ok
            exact throughArgs_value b sorted elem ps qs (fun v h => left v (.tail _ h))
              (fun v h => right v (.tail _ h)) tail rest ok _ hs ht
          | some w =>
            rw [head] at ok
            cases ok
            exact through_value b sorted elem p q ⟨hp, left p (.head _)⟩ ⟨hq, right q (.head _)⟩
              head _ ha hc
end

private theorem meet_value (b : Basis ctx M) {ρ : Valuation M}
    (sorted : ρ.Sorted ctx.sig KSort.var) (elem : x.isSet = false) {p q : Pat} {t : KSort}
    (hp : Checked ctx.sig [] t p) (hq : Checked ctx.sig [] t q)
    (ok : Witness.meet? ctx.injective x p q = some v) (z : M.Val)
    (l : M.denotes ρ p z) (r : M.denotes ρ q z) : M.denotes ρ v (ρ.elem x) := by
  unfold Witness.meet? at ok
  cases first : Witness.through? ctx.injective x p q with
  | none =>
    rw [first] at ok
    exact through_value b sorted elem q p hq hp ok z r l
  | some w =>
    rw [first] at ok
    cases ok
    exact through_value b sorted elem p q hp hq first z l r

/-- Injectivity is a law of the model, so this witness is forced only at
    sorted valuations of a checked body. -/
private theorem injected_value (b : Basis ctx M) (elem : x.isSet = false)
    (closed : v.closed = true) (kind : v.binderKinds = true) {ρ : Valuation M}
    (sorted : ρ.Sorted ctx.sig KSort.var) (p : Pat) {t : KSort} {z : M.Val}
    (hp : Checked ctx.sig [] t p) (ok : Witness.injected? ctx.injective x p = some v)
    (sat : M.denotes ρ p z) : M.denotes ρ v (ρ.elem x) := by
  cases p with
  | cmp op a u l r =>
    cases op with
    | mem =>
      have eq : u = t := Option.some.inj hp.1
      subst u
      obtain ⟨w, hl, hr⟩ := sat.2
      exact meet_value b sorted elem hp.compare.1 hp.compare.2 ok w hl hr
    | eq => simp [Witness.injected?] at ok
  | test op a u body =>
    have eq : u = t := Option.some.inj hp.1
    subst u
    cases op with
    | ceil =>
      cases body with
      | bin o w l r =>
        cases o with
        | conj =>
          have inner := hp.test
          have same : w = a := Option.some.inj inner.1
          subst w
          obtain ⟨y, hl, hr⟩ := sat.2
          exact meet_value b sorted elem inner.binary.1 inner.binary.2 ok y hl hr
        | _ => simp [Witness.injected?] at ok
      | _ => simp [Witness.injected?] at ok
    | floor => simp [Witness.injected?] at ok
  | bin op u l r =>
    cases op with
    | conj =>
      have eq : u = t := Option.some.inj hp.1
      subst u
      obtain ⟨hl, hr⟩ := hp.binary
      change M.denotes ρ l z ∧ M.denotes ρ r z at sat
      rw [Witness.injected?] at ok
      cases left : Witness.injected? ctx.injective x l with
      | none =>
        rw [left] at ok
        exact injected_value b elem closed kind sorted r hr ok sat.2
      | some value =>
        rw [left] at ok
        cases ok
        exact injected_value b elem closed kind sorted l hl left sat.1
    | _ => simp [Witness.injected?] at ok
  | bind op u y body =>
    cases op with
    | ex =>
      have eq : u = t := Option.some.inj hp.1
      subst u
      rw [Witness.injected?] at ok
      split at ok
      · contradiction
      next diff =>
        have ne : x ≠ y := fun eq => diff (beq_of_eq eq.symm)
        obtain ⟨w, inside, member⟩ := sat
        have found := injected_value b elem closed kind (sorted.put inside) body hp.body ok member
        have same : (ρ.put y w).elem x = ρ.elem x := by simp [Valuation.put, ne]
        rw [same] at found
        unfold Model.denotes at found ⊢
        rwa [Model.denote_closed KSort.var (ρ.put y w) ρ kind closed] at found
    | _ => simp [Witness.injected?] at ok
  | _ => simp [Witness.injected?] at ok
termination_by structural p

private theorem eliminate {u : M.Val} {ρ : Valuation M} (elem : x.isSet = false)
    (body : p.binderKinds = true)
    (force : ∀ y, M.carrier (x.ty.subst KSort.var) y → ∀ z, M.denotes (ρ.put x y) p z → y = u)
    (inside : M.carrier (x.ty.subst KSort.var) u)
    (constant : ∀ ξ : Valuation M, M.denotes ξ v = (fun y => y = u)) :
    M.denotes ρ (.bind .ex s x p) = M.denotes ρ (p.subst KSort.var (Witness.assign x v)) := by
  rw [(Witness.assigned (ρ := ρ) elem constant).denotes body]
  funext z
  apply propext
  constructor
  · rintro ⟨y, hy, member⟩
    have eq := force y hy z member
    subst y
    exact member
  · exact fun h => ⟨u, inside, h⟩

open Builtin in
private theorem integer_value (b : Basis ctx M) (elem : x.isSet = false)
    {ρ : Valuation M} {y u z : M.Val} (hy : M.carrier (x.ty.subst KSort.var) y)
    (hu : M.carrier (x.ty.subst KSort.var) u)
    (constant : ∀ ξ : Valuation M, M.denotes ξ v = (fun a => a = u))
    (ok : ctx.integerWitness? x p = some v)
    (sat : M.denotes (ρ.put x y) p z) : y = u := by
  unfold Context.integerWitness? at ok
  split at ok
  next s l t r h a q t' =>
    split at ok
    next guards =>
      obtain ⟨rfl',rfl'',st,sb,di,db,named⟩ := guards
      subst a t'
      cases ok
      obtain ⟨d,decl,hook⟩ := Collections.named_sound named
      obtain ⟨ri⟩ := b.scalars.ints _ st di
      obtain ⟨rb⟩ := b.scalars.bools _ sb db
      have law := b.scalars.comparisons ⟨"INT.eq",fun i j k => k = true ↔ i = j⟩
        (.head _) d _ decl hook _ _ rfl di di db ri ri rb
      rw [KSort.subst_id] at hy hu
      obtain ⟨i,ei⟩ := (ri.carrier _).mp hy
      obtain ⟨j,ej⟩ := (ri.carrier _).mp hu
      have test := (sat.2.2 (rb.encode true)).mpr
        (((Scalar.Spells.printBool true).denotes rb (ρ.put x y) _).mpr rfl)
      obtain ⟨m,n,hm,hn,rel⟩ := Model.app_binary.mp test
      have left : m = y := by simpa [Valuation.put] using (Model.elem_iff elem).mp hm
      change M.denotes (ρ.put x y) _ n at hn
      rw [constant] at hn
      rw [Head.subst_id,left,hn,← ei,← ej] at rel
      obtain ⟨k,graph,ek⟩ := (law i j _).mp rel
      exact ei.symm.trans ((congrArg ri.encode (graph.mp (rb.injective _ _ ek))).trans ej)
    · contradiction
  · contradiction

private theorem forced (b : Basis ctx M) (sep : Separates ctx M)
    (hp : Checked ctx.sig [] s (.bind .ex s x p)) (hit : ctx.witness? x p = some v)
    (elem : x.isSet = false) (closed : v.closed = true) (single : ctx.singleton v = true)
    (check : Checked ctx.sig [] x.ty v) :
    Replaces ctx.sig M s (.bind .ex s x p) (ctx.retain (.bind .ex s x p)
      (ctx.simplify (p.subst KSort.var (Witness.assign x v)))) := by
  apply retain hp
  intro ρ sorted
  have kind := P1.binderKinds_of_nodes check.2
  obtain ⟨u, unique⟩ := b.single ρ sorted v check.2 single
  have inside := (b.sorted sorted check).inside u ((unique u).mpr rfl)
  have constant : ∀ ξ : Valuation M, M.denotes ξ v = (fun y => y = u) :=
    fun ξ => (Model.denote_closed KSort.var ξ ρ kind closed).trans
      (funext fun y => propext (unique y))
  have body := P1.binderKinds_of_nodes hp.body.2
  have reassigned := (typed (ctx := ctx) (x := x) check).substitute hp.body
  have same : M.denotes ρ (.bind .ex s x p) =
      M.denotes ρ (p.subst KSort.var (Witness.assign x v)) := by
    unfold Context.witness? at hit
    cases direct : Witness.forced? x p with
    | some w =>
      rw [direct] at hit
      cases hit
      exact Witness.eliminate elem closed kind body direct inside constant
    | none =>
      rw [direct] at hit
      refine eliminate elem body (fun y hy z member => ?_) inside constant
      cases test : ctx.integerWitness? x p with
      | some a =>
        rw [test] at hit
        cases hit
        exact integer_value b elem hy inside constant test member
      | none =>
        rw [test] at hit
        have value := injected_value b elem closed kind (sorted.put hy) p hp.body hit member
        rw [constant] at value
        simpa [Valuation.put] using value
  exact same.trans ((simplify b sep _ _ reassigned).meaning ρ sorted)

theorem instantiateWitness (b : Basis ctx M) (sep : Separates ctx M) (cap : Nat) :
    Preserves ctx.sig M (ctx.instantiateWitness cap) := by
  intro s a hp
  cases a with
  | bind op t x p =>
    cases op with
    | ex =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      rw [Context.instantiateWitness]
      cases hit : ctx.witness? x p with
      | none => exact .refl hp
      | some v =>
        dsimp only
        split
        next ok =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
          split
          · exact forced b sep hp hit ok.1.1.1.1 ok.1.1.1.2 ok.1.1.2 ⟨ok.1.2, ok.2⟩
          · exact .refl hp
        · exact .refl hp
    | _ => exact .refl hp
  | _ => exact .refl hp

end KoreLean.Exec.Normalize

/-! An equation whose arguments are distinct element variables, with no
premise and a closed right side, applies at one-element arguments even
when they are open: each argument's element is a value of its variable. -/

namespace KoreLean.Exec.Normalize

variable {ctx : Context} {M : Model} {eqn : Equation} {h : Head} {args : List Pat} {q : Pat}

theorem formalVars {ps : List Pat} :
    ∀ {xs : List Var}, ps.mapM Context.formalVar? = some xs → ps = xs.map Pat.var := by
  induction ps with
  | nil =>
    intro xs hit
    simp only [List.mapM_nil, pure, Option.some.injEq] at hit
    subst xs
    simp
  | cons p ps ih =>
    intro xs hit
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq] at hit
    obtain ⟨x, hx, ys, hys, rfl⟩ := hit
    have rest := ih hys
    cases p with
    | var y =>
      simp only [Context.formalVar?, Option.some.injEq] at hx
      subst hx
      simp [rest]
    | _ => simp [Context.formalVar?] at hx

theorem constantCall_spec (hit : ctx.constantCall? h args eqn = some q) :
    h = eqn.head ∧ eqn.premise = none ∧ q = eqn.rhs ∧ eqn.rhs.closed = true ∧
      ∃ xs : List Var, eqn.args = xs.map Pat.var ∧
        xs.length = args.length ∧ xs.Nodup ∧
        ∀ x a, (x, a) ∈ xs.zip args → (x.isSet = true ∨ ctx.singleton a = true) ∧
          ctx.sig.result? a = some x.ty ∧ a.every (P1.nodeOK ctx.sig []) = true := by
  unfold Context.constantCall? at hit
  obtain ⟨xs, vars, rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ok, result⟩ := Written.after_guard rest
  cases Option.some.inj result
  have written := formalVars vars
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨head, none⟩, closed⟩, len⟩, nodup⟩, each⟩ := ok
  refine ⟨head, none, rfl, closed, xs, written, len, nodup, ?_⟩
  intro x a mem
  have := each (x, a) mem
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem args_agree {ρ η : Valuation M} :
    ∀ (xs : List Var) (args : List Pat), xs.length = args.length →
      (∀ x a, (x, a) ∈ xs.zip args → M.denotes η (.var x) = M.denotes ρ a) →
      M.denoteArgs KSort.var η (xs.map Pat.var) = M.denoteArgs KSort.var ρ args
  | [], [], _, _ => rfl
  | x :: xs, a :: args, len, same => by
    have head : M.denote KSort.var η (.var x) = M.denote KSort.var ρ a := same x a (by simp)
    have tail := args_agree xs args (by simpa using len)
      (fun y b hy => same y b (by simp [hy]))
    funext vs
    simp only [List.map_cons, Model.denoteArgs]
    rw [head, tail]
  | [], _ :: _, len, _ => by simp at len
  | _ :: _, [], len, _ => by simp at len

theorem Sorted.putSet {sig : Signature} {ρ : Valuation M} (h : ρ.Sorted sig KSort.var)
    {x : Var} {a : Region M.Val} (inside : Included a (M.carrier x.ty)) :
    (ρ.putSet x a).Sorted sig KSort.var := by
  intro y hy
  refine ⟨(h y hy).1, ?_⟩
  by_cases eq : y = x
  · subst y
    simpa [Valuation.putSet, KSort.subst_id] using inside
  · simpa [Valuation.putSet, eq] using (h y hy).2

/-- An element variable takes the one element of its argument, and a set
    variable takes the argument's whole region. -/
theorem valuation_of_values {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var) :
    ∀ (pairs : List (Var × Pat)), (pairs.map Prod.fst).Nodup →
      (∀ x a, (x, a) ∈ pairs → Included (M.denotes ρ a) (M.carrier x.ty) ∧
        (x.isSet = true ∨ ∃ z, ∀ y, M.denotes ρ a y ↔ y = z)) →
      ∃ η : Valuation M, η.Sorted ctx.sig KSort.var ∧
        ∀ x a, (x, a) ∈ pairs → M.denotes η (.var x) = M.denotes ρ a
  | [], _, _ => ⟨ρ, sorted, fun _ _ h => absurd h List.not_mem_nil⟩
  | (x, a) :: rest, nodup, values => by
    have fresh := (List.nodup_cons.mp nodup)
    obtain ⟨η, sη, agree⟩ := valuation_of_values sorted rest fresh.2
      (fun y b hy => values y b (.tail _ hy))
    obtain ⟨inside, kind⟩ := values x a (.head _)
    have others : ∀ (θ : Valuation M), (∀ y, y ≠ x → M.denotes θ (.var y) = M.denotes η (.var y)) →
        M.denotes θ (.var x) = M.denotes ρ a →
        ∀ y b, (y, b) ∈ (x, a) :: rest → M.denotes θ (.var y) = M.denotes ρ b := by
      intro θ same here y b mem
      rcases List.mem_cons.mp mem with eq | later
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact here
      · have ne : y ≠ x := by
          rintro rfl
          exact fresh.1 (List.mem_map.mpr ⟨(y, b), later, rfl⟩)
        rw [same y ne, agree y b later]
    cases set : x.isSet with
    | true =>
      refine ⟨η.putSet x (M.denotes ρ a), Sorted.putSet sη inside, others _ ?_ ?_⟩
      · intro y ne
        simp [Model.denotes, Model.denote, Valuation.putSet, ne]
      · simp [Model.denotes, Model.denote, Valuation.putSet, set]
    | false =>
      obtain ⟨z, value⟩ := kind.resolve_left (by simp [set])
      have hz : M.carrier x.ty z := inside z ((value z).mpr rfl)
      refine ⟨η.put x z, sη.put (by rw [KSort.subst_id]; exact hz), others _ ?_ ?_⟩
      · intro y ne
        simp [Model.denotes, Model.denote, Valuation.put, ne]
      · funext w
        apply propext
        rw [value w]
        simp [Model.denotes, Model.denote, set, Valuation.put]

theorem heldChoice_mem {sig : Signature} {hits : List ((Nat × Nat × Nat) × Pat)} {v : Pat}
    (chosen : Equation.heldChoice sig hits = .Unique v) : ∃ k, (k, v) ∈ hits := by
  unfold Equation.heldChoice at chosen
  split at chosen
  · contradiction
  dsimp only at chosen
  split at chosen <;> try contradiction
  rename_i found
  cases chosen
  have mem := List.mem_of_find?_eq_some found
  rw [List.mem_eraseDups] at mem
  obtain ⟨⟨k, w⟩, kept, rfl⟩ := List.mem_map.mp mem
  exact ⟨k, (List.mem_filter.mp kept).1⟩

end KoreLean.Exec.Normalize
