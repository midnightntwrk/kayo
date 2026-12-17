import KoreLean.Proofs.Normalize.Basis
import KoreLean.Proofs.ContextApart

namespace KoreLean.Exec.Normalize

open Guards

/-- Separation needs evidence only for two terms of the same sort. -/
def Separates (ctx : Context) (M : Model) : Prop :=
  ∀ s p q, Checked ctx.sig [] s p → Checked ctx.sig [] s q →
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → ApartSound ctx M KSort.var ρ p q

variable {ctx : Context} {M : Model} {s t : KSort} {p q : Pat}

theorem both_meaning (b : Basis ctx M) (sep : Separates ctx M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var)
    (hp : Checked ctx.sig [] s p) (hq : Checked ctx.sig [] s q) (z : M.Val) :
    M.denotes ρ (ctx.both s p q) z ↔ M.denotes ρ p z ∧ M.denotes ρ q z :=
  both_iff (b.sorted sorted hp) (b.sorted sorted hq)
    (sep s p q hp hq ρ sorted) (sep s q p hq hp ρ sorted) z

theorem negative (b : Basis ctx M) (hp : Checked ctx.sig [] s (.un .neg s p)) :
    Replaces ctx.sig M s (.un .neg s p) (neg s p) := by
  have q := Part.negated (b.sort _ _ hp) (Part.self hp.unary)
  refine ⟨q.checked, fun x hx => List.mem_append.mpr (.inl (q.support x hx)), ?_⟩
  intro ρ sorted
  funext z
  exact propext (neg_iff (b.sorted sorted hp.unary) (b.child sorted hp.unary) z).symm

theorem conjunction (b : Basis ctx M) (sep : Separates ctx M)
    (hp : Checked ctx.sig [] s (.bin .conj s p q)) :
    Replaces ctx.sig M s (.bin .conj s p q) (ctx.both s p q) := by
  have out := Part.both ctx (b.sort _ _ hp) (Part.left hp.binary.1 q) (Part.right p hp.binary.2)
  refine ⟨out.checked, out.support, ?_⟩
  intro ρ sorted
  exact funext fun z => propext (both_meaning b sep sorted hp.binary.1 hp.binary.2 z).symm

theorem disjunction (b : Basis ctx M) (hp : Checked ctx.sig [] s (.bin .disj s p q)) :
    Replaces ctx.sig M s (.bin .disj s p q) (disjoin s p q) := by
  have out := Part.disjunction (b.sort _ _ hp) (Part.left hp.binary.1 q) (Part.right p hp.binary.2)
  refine ⟨out.checked, out.support, ?_⟩
  intro ρ sorted
  exact funext fun z => propext
    (disjoin_iff (b.sorted sorted hp.binary.1) (b.sorted sorted hp.binary.2) z).symm

theorem implication (b : Basis ctx M) (hp : Checked ctx.sig [] s (.bin .imp s p q)) :
    Replaces ctx.sig M s (.bin .imp s p q) (disjoin s (neg s p) q) := by
  have ty := b.sort _ _ hp
  have left := Part.negated ty (Part.left hp.binary.1 q)
  have out := Part.disjunction ty left (Part.right p hp.binary.2)
  refine ⟨out.checked, out.support, ?_⟩
  intro ρ sorted
  funext z
  apply propext
  have right := b.sorted sorted hp.binary.2
  change (M.carrier (s.subst KSort.var) z ∧
    (M.denote KSort.var ρ p z → M.denote KSort.var ρ q z)) ↔
    M.denote KSort.var ρ (disjoin s (neg s p) q) z
  rw [disjoin_iff (b.sorted sorted left.checked) right z,
    neg_iff (b.sorted sorted hp.binary.1) (b.child sorted hp.binary.1) z]
  constructor
  · rintro ⟨hz, h⟩
    by_cases yes : M.denote KSort.var ρ p z
    · exact .inr (h yes)
    · exact .inl ⟨hz, yes⟩
  · rintro (⟨hz, no⟩ | has)
    · exact ⟨hz, fun h => False.elim (no h)⟩
    · exact ⟨right.inside z has, fun _ => has⟩

theorem ceiling (b : Basis ctx M) (hp : Checked ctx.sig [] s (.test .ceil t s p)) :
    Replaces ctx.sig M s (.test .ceil t s p) (ctx.defined t s p) := by
  have out := Part.defined ctx (b.sort _ _ hp.test) (b.sort _ _ hp) (Part.self hp.test)
  refine ⟨out.checked, fun x hx => List.mem_append.mpr (.inl (out.support x hx)), ?_⟩
  intro ρ sorted
  exact funext fun z => propext
    (defined_iff (ctx := ctx) (σ := KSort.var) (ρ := ρ) (a := p)
      (b.inhabited ρ sorted p hp.test.2) t s z).symm

theorem exists_body (b : Basis ctx M) {v : Var}
    (hp : Checked ctx.sig [] s (.bind .ex s v p)) (fresh : v ∉ p.freeVars) :
    Replaces ctx.sig M s (.bind .ex s v p) p := by
  refine ⟨hp.body, ?_, ?_⟩
  · intro x hx
    rw [Pat.freeVars_bind, List.mem_filter, bne_iff_ne]
    exact ⟨hx, fun eq => fresh (eq ▸ hx)⟩
  · intro ρ _
    have existsVal := b.model.nonempty v.ty (P1.checked_local hp.2 (.tail _ (.head _)))
    funext z
    apply propext
    rw [Model.denotes, Model.denote, Model.quantify, KSort.subst_id v.ty, Model.denotes]
    have eq := Model.denote_put_of_fresh KSort.var ρ (P1.binderKinds_of_nodes hp.body.2) fresh
    constructor
    · rintro ⟨u, _, hu⟩
      rwa [eq u] at hu
    · intro h
      obtain ⟨u, hu⟩ := existsVal
      exact ⟨u, hu, by rw [eq u]; exact h⟩

end KoreLean.Exec.Normalize

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model} {s t : KSort} {p q : Pat}

theorem token_test (b : Basis ctx M) {answer : Bool}
    (hp : Checked ctx.sig [] t p) (ok : ctx.equalTokens? p q = some answer)
    (ρ : Valuation M) :
    SameRegion (M.denotes ρ p) (M.denotes ρ q) ↔ answer = true := by
  cases p with
  | dv a x =>
    cases q with
    | dv u y =>
      rw [Context.equalTokens?] at ok
      split at ok
      next eq =>
        subst u
        cases hx : ctx.literal? a x with
        | none => simp [hx] at ok
        | some left =>
          cases hy : ctx.literal? a y with
          | none => simp [hx, hy] at ok
          | some right =>
            simp only [hx, hy, Option.some.injEq] at ok
            subst answer
            have ty := P1.checked_local (s := a) hp.2 (.head _)
            simp only [beq_iff_eq, Model.denotes, Model.denote, KSort.subst_id]
            exact b.tokens.agree ty hx hy
      · contradiction
    | _ => contradiction
  | _ => contradiction

theorem membership (b : Basis ctx M) (sep : Separates ctx M)
    (hp : Checked ctx.sig [] s (.cmp .mem t s p q)) :
    Replaces ctx.sig M s (.cmp .mem t s p q) (ctx.defined t s (ctx.both t p q)) := by
  have arg := b.sort _ _ hp.compare.1
  have common := Part.both ctx arg (Part.left hp.compare.1 q) (Part.right p hp.compare.2)
  have result := Part.defined ctx arg (b.sort _ _ hp) common
  refine ⟨result.checked, result.support, ?_⟩
  intro ρ sorted
  funext z
  apply propext
  have witness := b.inhabited ρ sorted _ common.checked.2
  have same := both_meaning b sep sorted hp.compare.1 hp.compare.2
  change (M.carrier (s.subst KSort.var) z ∧ ∃ u, M.denotes ρ p u ∧ M.denotes ρ q u) ↔
    M.denote KSort.var ρ (ctx.defined t s (ctx.both t p q)) z
  rw [defined_iff (σ := KSort.var) (ρ := ρ) witness t s z]
  exact and_congr_right fun _ => exists_congr fun u => (same u).symm

theorem distinct (b : Basis ctx M) (sep : Separates ctx M)
    (hp : Checked ctx.sig [] t p) (hq : Checked ctx.sig [] t q)
    (test : ((ctx.apart p q || ctx.apart q p) && (ctx.inhabited p || ctx.inhabited q)) = true)
    (ρ : Valuation M) (sorted : ρ.Sorted ctx.sig KSort.var) :
    ¬ SameRegion (M.denotes ρ p) (M.denotes ρ q) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true] at test
  intro eq
  have witness : Inhabits (M.denotes ρ p) := by
    rcases test.2 with left | right
    · exact b.inhabited ρ sorted p hp.2 left
    · obtain ⟨z, hz⟩ := b.inhabited ρ sorted q hq.2 right
      exact ⟨z, (eq z).mpr hz⟩
  obtain ⟨z, hz⟩ := witness
  rcases test.1 with left | right
  · exact sep t p q hp hq ρ sorted left z hz ((eq z).mp hz)
  · exact sep t q p hq hp ρ sorted right z ((eq z).mp hz) hz

theorem comparison (b : Basis ctx M) (sep : Separates ctx M) (o : CompareOp)
    (hp : Checked ctx.sig [] s (.cmp o t s p q)) :
    Replaces ctx.sig M s (.cmp o t s p q) (ctx.comparison o t s p q) := by
  cases o with
  | mem => exact membership b sep hp
  | eq =>
    unfold Context.comparison
    rw [ite_eq_right (by decide : ¬ (CompareOp.eq == CompareOp.mem) = true)]
    split
    next same =>
      have eq : p = q := eq_of_beq same
      subst q
      exact to_top b hp (fun _ _ _ hz => ⟨hz, fun _ => Iff.rfl⟩)
    next =>
      split
      next test =>
        apply to_bottom b hp
        rintro ρ hρ ⟨z, _, eq⟩
        exact distinct b sep hp.compare.1 hp.compare.2 test ρ hρ eq
      next =>
        cases ok : ctx.equalTokens? p q with
        | none => exact .refl hp
        | some answer =>
          cases answer with
          | true =>
            exact to_top b hp (fun ρ _ _ hz => ⟨hz, (token_test b hp.compare.1 ok ρ).mpr rfl⟩)
          | false =>
            apply to_bottom b hp
            rintro ρ _ ⟨z, _, eq⟩
            have ne := (token_test b hp.compare.1 ok ρ).mp eq
            contradiction

theorem simplifyRoot (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.simplifyRoot := by
  intro s a hp
  cases a with
  | app h ps => exact applyHead b hp
  | un op t p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    cases op with
    | neg => exact negative b hp
    | next => exact .refl hp
  | bin op t p q =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    cases op with
    | conj => exact conjunction b sep hp
    | disj => exact disjunction b hp
    | imp => exact implication b hp
    | iff | rewrites => exact .refl hp
  | bind op t v p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    cases op with
    | ex =>
      rw [Context.simplifyRoot]
      split
      · exact .refl hp
      next fresh => exact exists_body b hp (fun h => fresh (List.contains_iff_mem.mpr h))
    | all => exact .refl hp
    | nu =>
      cases p with
      | var y =>
        rw [Context.simplifyRoot]
        split
        next ok =>
          simp only [Bool.and_eq_true, beq_iff_eq] at ok
          obtain ⟨⟨set, rfl⟩, rfl⟩ := ok
          apply to_top b hp
          intro ρ _ z hz
          refine ⟨M.carrier (y.ty.subst KSort.var), fun u hu => ⟨hu, ?_⟩, hz⟩
          simp [Model.denote, set, Valuation.putSet, hu]
        · exact .refl hp
      | _ => exact .refl hp
    | mu =>
      cases p with
      | var y =>
        rw [Context.simplifyRoot]
        split
        next ok =>
          simp only [Bool.and_eq_true, beq_iff_eq] at ok
          obtain ⟨⟨set, rfl⟩, rfl⟩ := ok
          apply to_bottom b hp
          rintro ρ _ ⟨z, hz⟩
          apply hz (fun _ => False)
          intro u hu
          simp [Model.denote, set, Valuation.putSet] at hu
        · exact .refl hp
      | _ => exact .refl hp
  | test op a t p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    cases op with
    | ceil => exact ceiling b hp
    | floor => exact .refl hp
  | cmp op a t p q =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    exact comparison b sep op hp
  | _ => exact .refl hp

theorem simplify (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.simplify :=
  (simplifyRoot b sep).bottomUp

theorem separates {x : Request} {w : Frame} {host : Builtin.Host} {std : Standard}
    (valid : P1.Answerable x) (hw : w.Realizes std x)
    (tokens : LiteralFacts (Context.make x host) w.M) :
    Separates (Context.make x host) w.M := by
  intro s p q hp hq ρ sorted
  have ok : Checked w.sig [] s p := by rw [hw.2.1]; exact hp
  have ok' : Checked w.sig [] s q := by rw [hw.2.1]; exact hq
  have hρ : ρ.Sorted w.sig KSort.var := by rw [hw.2.1]; exact sorted
  exact Context.apart_sound valid hw hρ hρ tokens ok.2 ok'.2 ok.1 ok'.1

theorem simplify_default {x : Request} {w : Frame} {std : Standard}
    (valid : P1.Answerable x) (hw : w.Realizes std x)
    (laws : Builtin.defaultPlugin.spec x.signature w.choice w.M) :
    Preserves x.signature w.M (Context.make x Builtin.defaultHost).simplify := by
  have basis := Basis.default_host valid hw laws
  exact simplify basis (separates valid hw basis.tokens)

end KoreLean.Exec.Normalize
