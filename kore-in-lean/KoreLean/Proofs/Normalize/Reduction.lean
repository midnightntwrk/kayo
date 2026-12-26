import KoreLean.Proofs.Normalize.Meter
import KoreLean.Proofs.Match.Solve
import KoreLean.Proofs.Normalize.Algebra
import KoreLean.Proofs.Normalize.Carrier
import KoreLean.Proofs.Match.Tree
import KoreLean.Proofs.Normalize.Witness
import KoreLean.Proofs.Normalize.Scope
import KoreLean.Proofs.Normalize.Ties
import KoreLean.Proofs.Normalize.Logic
import KoreLean.Proofs.Normalize.Split
import KoreLean.Proofs.Normalize.Quantified
import KoreLean.Proofs.Normalize.Clash
import KoreLean.Proofs.Normalize.Residual
import KoreLean.Proofs.Normalize.Total

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model} {eqn : Equation} {h : Head}
  {args : List Pat} {s t r : KSort} {ρ : Valuation M} {q : Pat}
  {check : Pat → Pat} {cap : Nat}

theorem equation_checks (b : Basis ctx M) (sep : Separates ctx M)
    (guarded : Preserves ctx.sig M check)
    (sorted : ρ.Sorted ctx.sig KSort.var)
    (call : Checked ctx.sig [] s (.app eqn.head args))
    (lhs : Checked ctx.sig [] r (.app eqn.head eqn.args))
    (rhs : Checked ctx.sig [] r eqn.rhs)
    (premise : ∀ p, eqn.premise = some p → Checked ctx.sig [] t p) :
    ctx.EquationChecks check ρ eqn args t := by
  have eq : r = s := Option.some.inj (lhs.1.symm.trans call.1)
  subst r
  have typed : ∀ env, env ∈ ctx.callBindings eqn args → Bindings.Typed ctx.sig env :=
    fun _ matchOK => (Context.callBindings_spec matchOK).2.2
  have simple := simplify b sep
  constructor
  · intro env matched
    exact Bindings.Typed.interpreted (typed env matched) b sorted
  · intro env matched p hp _ top
    have check : Checked ctx.sig [] t (Bindings.applyTo env p) :=
      TypedTerms.substitute (typed env matched) (premise p hp)
    have out := guarded _ _ check
    rw [out.meaning ρ sorted]
    intro z hz
    exact top_full (b.sorted sorted out.checked) top (by rw [KSort.subst_id]; exact hz)
  · intro env matched _
    have check : Checked ctx.sig [] s (Bindings.applyTo env eqn.rhs) :=
      TypedTerms.substitute (typed env matched) rhs
    exact ((simple _ _ check).meaning ρ sorted).symm

theorem reduce (b : Basis ctx M) (sep : Separates ctx M)
    (guarded : Preserves ctx.sig M check)
    (call : Checked ctx.sig [] s (.app h args)) (proof : Justified ctx.sig M eqn)
    (hit : ctx.reduceEquation? check cap h args eqn = some q) :
    Replaces ctx.sig M s (.app h args) (ctx.retain (.app h args) q) := by
  obtain ⟨t, r, valid, bound, lhs, rhs, premise⟩ := proof
  have eq := (Context.reduceEquation_spec hit).1
  subst h
  apply retain call
  intro ρ sorted
  exact Context.denotes_reduceEquation sorted bound valid
    (equation_checks b sep guarded sorted call lhs rhs premise) hit

theorem constantCall_meaning (b : Basis ctx M)
    (proof : Justified ctx.sig M eqn) (hit : ctx.constantCall? h args eqn = some q) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      M.denotes ρ (.app h args) = M.denotes ρ q := by
  obtain ⟨_, _, valid, bound, _, _, _⟩ := proof
  obtain ⟨rfl, none, rfl, closed, xs, written, len, nodup, each⟩ := constantCall_spec hit
  intro ρ sorted
  have values : ∀ x a, (x, a) ∈ xs.zip args → Included (M.denotes ρ a) (M.carrier x.ty) ∧
      (x.isSet = true ∨ ∃ z, ∀ y, M.denotes ρ a y ↔ y = z) := by
    intro x a mem
    obtain ⟨kind, ty, nodes⟩ := each x a mem
    have inside : Included (M.denotes ρ a) (M.carrier x.ty) := by
      intro z hz
      simpa only [KSort.subst_id] using (b.sorted sorted ⟨ty, nodes⟩).inside z hz
    exact ⟨inside, kind.imp_right fun single => b.single ρ sorted a nodes single⟩
  obtain ⟨η, sη, agree⟩ := valuation_of_values sorted (xs.zip args)
    (by rw [List.map_fst_zip (Nat.le_of_eq len)]; exact nodup) values
  have law := valid η sη (fun p hp => by rw [none] at hp; contradiction)
  rw [written] at law
  calc M.denotes ρ (.app eqn.head args) = M.denotes η (.app eqn.head (xs.map Pat.var)) := by
        funext z
        simp only [Model.denotes, Model.denote]
        rw [args_agree xs args len agree]
    _ = M.denotes η eqn.rhs := law
    _ = M.denotes ρ eqn.rhs := Model.denote_closed KSort.var η ρ bound.rhs closed

theorem constantCall (b : Basis ctx M) (call : Checked ctx.sig [] s (.app h args))
    (proof : Justified ctx.sig M eqn) (hit : ctx.constantCall? h args eqn = some q) :
    Replaces ctx.sig M s (.app h args) (ctx.retain (.app h args) q) :=
  retain call (constantCall_meaning b proof hit)

/-- A meet selects an actual instantiated equality. Correctness of a
    positive reduction requires the chosen equality. Maximality is a
    separate obligation for deciding all required reductions. -/
theorem overload_origin (hit : ctx.reduceOverload? check cap h args = some q) :
    ∃ entries small eqn, ctx.info.coercions[h.name]? = some entries ∧
      (small,eqn) ∈ entries ∧ ctx.reduceEquation? check cap h args eqn = some q := by
  unfold Context.reduceOverload? at hit
  obtain ⟨entries, found, rest⟩ := Option.bind_eq_some_iff.mp hit
  let f := fun pair : String × Equation =>
    (ctx.reduceEquation? check cap h args pair.2).map (fun rhs => (pair.1,rhs))
  let xs := entries.filterMap f
  change (ctx.overloadMeet? (xs.map Prod.fst)).bind (fun meet => xs.lookup meet) = some q at rest
  obtain ⟨meet, _, picked⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp picked
  have member : (meet,q) ∈ xs := by rw [eq]; exact List.mem_append_right _ (.head _)
  obtain ⟨⟨small,eqn⟩, listed, result⟩ := List.mem_filterMap.mp member
  obtain ⟨rhs, reduced, same⟩ := Option.map_eq_some_iff.mp result
  have value : rhs = q := congrArg Prod.snd same
  subst rhs
  exact ⟨entries, small, eqn, found, listed, reduced⟩

/-- Simplified written arguments denote what the written ones do. -/
theorem tidy (b : Basis ctx M) (sep : Separates ctx M) (proof : Justified ctx.sig M eqn) :
    Justified ctx.sig M (ctx.tidy eqn) := by
  unfold Context.tidy
  split
  · exact proof
  dsimp only
  split
  · rename_i plain
    obtain ⟨t, r, valid, bound, lhs, rhs, premise⟩ := proof
    obtain ⟨ts, profile, sorts, types, children⟩ := P1.checked_app lhs.2 lhs.1
    have rep := (traversal_args (simplifyRoot b sep) eqn.args types children).app eqn.head
      profile sorts
    refine ⟨t, r, ?_, ⟨?_, bound.rhs, bound.premise⟩, rep.checked, rhs, premise⟩
    · intro η sorted holds
      rw [← valid η sorted holds]
      exact (rep.meaning η sorted).symm
    · refine Pat.every_implies (fun q free => ?_) _ plain
      cases q with
      | bind => simp [Context.binderFree] at free
      | _ => rfl
  · exact proof

structure Equations (ctx : Context) (M : Model) : Prop where
  normal : ∀ (n : String) entries, ctx.info.equations[n]? = some entries →
    ∀ eqn ∈ entries, Justified ctx.sig M eqn
  overload : ∀ (n : String) entries, ctx.info.coercions[n]? = some entries →
    ∀ small eqn, (small,eqn) ∈ entries → Justified ctx.sig M eqn
  ties : ∀ e ∈ ctx.info.ties, TieLaw ctx.sig M e
  covers : ∀ s hs, (s, hs) ∈ ctx.info.covers →
    M.NoJunk s (Written.Listed ctx.sig hs) (fun _ => False)

theorem reduce_meaning (b : Basis ctx M) (sep : Separates ctx M)
    (guarded : Preserves ctx.sig M check)
    (call : Checked ctx.sig [] s (.app h args)) (proof : Justified ctx.sig M eqn)
    (hit : ctx.reduceEquation? check cap h args eqn = some q) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      M.denotes ρ (.app h args) = M.denotes ρ q := by
  obtain ⟨t, r, valid, bound, lhs, rhs, premise⟩ := proof
  have eq := (Context.reduceEquation_spec hit).1
  subst h
  intro ρ sorted
  exact Context.denotes_reduceEquation sorted bound valid
    (equation_checks b sep guarded sorted call lhs rhs premise) hit

/-- An indexed equation that applies at a call equates the call with its value. -/
theorem applied_meaning (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (guarded : Preserves ctx.sig M check) {entries : List Equation}
    (found : ctx.info.equations[h.name]? = some entries) (mem : eqn ∈ entries)
    (call : Checked ctx.sig [] s (.app h args))
    (hit : ctx.applyEquation? check cap h args eqn = some q) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      M.denotes ρ (.app h args) = M.denotes ρ q := by
  have proof := eqs.normal _ _ found eqn mem
  unfold Context.applyEquation? at hit
  cases first : ctx.reduceEquation? check cap h args (ctx.tidy eqn) with
  | some r =>
    rw [first] at hit
    cases Option.some.inj hit
    exact reduce_meaning b sep guarded call (tidy b sep proof) first
  | none =>
    rw [first] at hit
    exact constantCall_meaning b proof hit

private theorem uniqueMatch_mem {α β : Type} {key : β → Pat} {rankOf : α → Option Int}
    {xs : List α} {f : α → Option β} {v : β}
    (h : Equation.uniqueMatch key rankOf xs f = .Unique v) :
    ∃ x ∈ xs, f x = some v := by
  suffices ∀ ys acc, Equation.uniqueMatch.go key rankOf f ys acc = .Unique v →
      (∃ x ∈ ys, f x = some v) ∨ (∃ r c, acc = some (v,r,c)) by
    exact (this xs none h).resolve_right (by simp)
  intro ys
  induction ys with
  | nil =>
    rintro (_ | ⟨u,r,c⟩) hit
    · cases hit
    cases c
    · cases hit
      exact .inr ⟨_, _, rfl⟩
    · cases hit
  | cons x ys ih =>
    intro acc hit
    rw [Equation.uniqueMatch.go.eq_def] at hit
    dsimp only at hit
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    split at hit
    · exact Or.imp_left Or.inr (ih _ hit)
    split at hit
    · exact Or.imp_left Or.inr (ih _ hit)
    next u fx =>
      split at hit
      · cases hit
        exact .inl (.inl fx)
      rcases ih _ hit with rest | ⟨r,c,prev⟩
      · exact .inl (.inr rest)
      cases acc with
      | none =>
        cases prev
        exact .inl (.inl fx)
      | some a =>
        obtain ⟨p,t,b⟩ := a
        cases prev
        exact .inr ⟨_, _, rfl⟩

theorem respell (b : Basis ctx M) : Preserves ctx.sig M ctx.respell := by
  intro s raw hp
  unfold Context.respell
  split
  next u t =>
    split
    next a read =>
      split
      next back =>
        apply retain hp
        intro ρ _
        have us : u = s := Option.some.inj hp.1
        subst us
        obtain ⟨x, y, left, right, same⟩ := b.tokens u (b.sort u _ hp) t a a a read (eq_of_beq back)
        have xy : x = y := same.mpr rfl
        funext z
        apply propext
        change M.token (u.subst KSort.var) t z ↔ M.token (u.subst KSort.var) a z
        rw [KSort.subst_id, left z, right z, xy]
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem equationRoot (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (guarded : Preserves ctx.sig M check) :
    Preserves ctx.sig M (ctx.equationRoot check cap) := by
  intro s p hp
  cases p with
  | app h args =>
    rw [Context.equationRoot]
    cases narrow : ctx.reduceOverload? check cap h args with
    | some q =>
      dsimp only
      split
      · exact .refl hp
      obtain ⟨entries, small, eqn, found, mem, hit⟩ := overload_origin narrow
      exact reduce b sep guarded hp (eqs.overload _ _ found small eqn mem) hit
    | none =>
      cases found : ctx.info.equations[h.name]? with
      | none => exact .refl hp
      | some entries =>
        dsimp only
        have apply : ∀ eqn ∈ entries, ∀ q, ctx.applyEquation? check cap h args eqn = some q →
            Replaces ctx.sig M s (.app h args) (ctx.respell (ctx.retain (.app h args) q)) := by
          intro eqn mem q hit
          have rep := retain hp (applied_meaning b sep eqs guarded found mem hp hit)
          exact rep.trans (respell b _ _ rep.checked)
        split
        next q chosen =>
          split
          · exact .refl hp
          split at chosen
          · obtain ⟨eqn, mem, hit⟩ := uniqueMatch_mem chosen
            exact apply eqn (List.mem_filter.mp mem).1 _ hit
          · obtain ⟨k, held⟩ := heldChoice_mem chosen
            obtain ⟨eqn, mem, hit⟩ := List.mem_filterMap.mp held
            obtain ⟨r, hr, same⟩ := Option.map_eq_some_iff.mp hit
            cases same
            exact apply eqn (List.mem_filter.mp mem).1 _ hr
        next => exact .refl hp
        next =>
          split
          · split
            next _ hit =>
              split
              · exact .refl hp
              exact retain hp (splitCall_meaning b guarded
                (fun e mem => eqs.normal _ _ found e (List.mem_filter.mp mem).1) hp hit)
            · exact .refl hp
          · exact .refl hp
  | _ => exact .refl hp

theorem projectGuard (b : Basis ctx M) : Preserves ctx.sig M ctx.projectGuard := by
  intro s p hp
  unfold Context.projectGuard
  split
  next a u t l r =>
    split
    next good =>
      simp only [Bool.and_eq_true, beq_iff_eq] at good
      obtain ⟨⟨⟨rfl, rfl⟩, pred⟩, yes⟩ := good
      have eq := Option.some.inj hp.1
      subst s
      obtain ⟨hl, hr⟩ := hp.test.binary
      apply retain hp
      intro ρ hρ
      funext z
      apply propext
      change (_ ∧ ∃ y, M.denotes ρ l y ∧ M.denotes ρ r y) ↔ M.denotes ρ r z
      constructor
      · rintro ⟨hz, y, _, hy⟩
        exact (predicate_uniform _ hr pred ρ y z ((b.sorted hρ hr).inside y hy) hz).mp hy
      · intro hz
        obtain ⟨y, hy⟩ := b.inhabited ρ hρ _ hl.2 yes
        have inside := (b.sorted hρ hr).inside z hz
        exact ⟨inside, y, hy, (predicate_uniform _ hr pred ρ z y inside
          ((b.sorted hρ hl).inside y hy)).mp hz⟩
    · exact .refl hp
  · exact .refl hp

theorem fuse (basis : Basis ctx M) : Preserves ctx.sig M ctx.fuse := by
  intro s p hp
  unfold Context.fuse
  split
  next u c a b v =>
    split
    next good =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at good
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, ab⟩, bc⟩, ac⟩, left⟩, right⟩, profile⟩, ty⟩, out⟩, nodes⟩, _⟩, _, unique⟩ := good
      have first := basis.below _ _ left
      have second := basis.below _ _ right
      have checked : Checked ctx.sig [] a v := ⟨out, nodes⟩
      apply retain hp
      intro ρ hρ
      have carrier : ∀ x, M.denotes ρ v x → M.carrier a x := by
        intro x hx
        simpa only [KSort.subst_id] using (basis.sorted hρ checked).inside x hx
      funext z
      apply propext
      simp only [Model.denotes, Model.app_unary, Head.subst_id]
      constructor
      · rintro ⟨y, ⟨x, hx, xy⟩, yz⟩
        exact ⟨x, hx, (basis.casts.triangle _ _ _ first second unique ab bc ac x z
          (carrier x hx)).mpr ⟨y, xy, yz⟩⟩
      · rintro ⟨x, hx, xz⟩
        obtain ⟨y, xy, yz⟩ := (basis.casts.triangle _ _ _ first second unique ab bc ac x z
          (carrier x hx)).mp xz
        exact ⟨y, ⟨x, hx, xy⟩, yz⟩
    · exact .refl hp
  · exact .refl hp

theorem collapseOnly (b : Basis ctx M) : Preserves ctx.sig M ctx.collapseOnly := by
  intro s p hp
  unfold Context.collapseOnly
  split
  next h args =>
    split
    · exact .refl hp
    next t out =>
      split
      · exact .refl hp
      next c only =>
        split
        next good =>
          simp only [Bool.and_eq_true] at good
          obtain ⟨⟨_, one⟩, many⟩ := good
          cases Option.some.inj (out.symm.trans hp.1)
          apply retain hp
          intro ρ hρ
          obtain ⟨_, nodes, every⟩ := b.only _ _ only ρ hρ
          obtain ⟨v, hv⟩ := b.single ρ hρ c nodes one
          obtain ⟨z, hz⟩ := b.single ρ hρ _ hp.2 many
          have inside := (b.sorted hρ hp).inside z ((hz z).mpr rfl)
          rw [KSort.subst_id] at inside
          have same : z = v := (hv z).mp (every z inside)
          funext y
          apply propext
          rw [hz y, hv y, same]
        · exact .refl hp
  · exact .refl hp

theorem sharedValue (b : Basis ctx M) : Preserves ctx.sig M ctx.sharedValue := by
  intro s p hp
  unfold Context.sharedValue
  split
  · dsimp only
    split
    next r hit =>
      obtain ⟨⟨n,es⟩,listed,mem⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? hit)
      have src := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp listed
      obtain ⟨mr,test⟩ := List.mem_filter.mp mem
      simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at test
      obtain ⟨⟨⟨nr,_⟩,_⟩,e,me,⟨same,ne⟩,key⟩ := test
      apply retain hp
      intro ρ sorted
      obtain ⟨_,_,le,_,ce,_⟩ := b.equations n es src _ me
      obtain ⟨_,_,lr,_,cr,_⟩ := b.equations n es src _ mr
      rw [← same, ← le ρ sorted (by simp [ne]), ← lr ρ sorted (by simp [nr]),
        ((collapseOnly b).bottomUp _ _ ce).meaning ρ sorted,
        ((collapseOnly b).bottomUp _ _ cr).meaning ρ sorted,key]
    · exact .refl hp
  · exact .refl hp

theorem collapse (b : Basis ctx M) : Preserves ctx.sig M ctx.collapse :=
  (((((((associate b).thenDo (idempotent b true)).thenDo (commute b)).thenDo
    (projectOperand b b.equations)).thenDo (collapseOnly b)).thenDo (generatedValue b)).thenDo (sharedValue b)).thenDo (memberView b)

theorem canonical (b : Basis ctx M) : Preserves ctx.sig M ctx.canonical := by
  intro s p hp
  unfold Context.canonical
  split
  · exact (((associate b).thenDo (idempotent b false)).thenDo (commute b)) _ _ hp
  · exact .refl hp

theorem tied_meaning (eqs : Equations ctx M) {p q : Pat} (same : ctx.tied p q = true) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → M.denotes ρ p = M.denotes ρ q := by
  intro ρ sorted
  unfold Context.tied at same
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at same
  obtain ⟨⟨⟨⟨⟨_, ⟨t, left⟩⟩, leftNodes⟩, ⟨u, right⟩⟩, rightNodes⟩, joined⟩ := same
  have l := Tie.normal eqs.ties (ctx.info.ties.length + 8) t p ⟨left, leftNodes⟩
  have r := Tie.normal eqs.ties (ctx.info.ties.length + 8) u q ⟨right, rightNodes⟩
  rw [l.meaning ρ sorted, r.meaning ρ sorted, joined]

theorem stepsTo_meaning (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    {p q : Pat} (step : ctx.stepsTo p q = true) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → M.denotes ρ p = M.denotes ρ q := by
  intro ρ sorted
  unfold Context.stepsTo at step
  split at step
  next h args =>
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at step
    obtain ⟨⟨⟨t, out⟩, nodes⟩, hit⟩ := step
    split at hit
    next entries found =>
      obtain ⟨e, mem, applied⟩ := List.any_eq_true.mp hit
      exact applied_meaning b sep eqs (simplify b sep) found mem ⟨out, nodes⟩
        (eq_of_beq applied) ρ sorted
    · cases hit
  · cases step

theorem hookValue (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M) :
    Preserves ctx.sig M ctx.hookValue := by
  intro s p hp
  unfold Context.hookValue
  split
  · split
    · dsimp only
      split
      next c hit =>
        have check := List.find?_some hit
        have step := (Bool.and_eq_true_iff.mp check).1
        have typed : ∃ t, Checked ctx.sig [] t c := by
          unfold Context.stepsTo at step
          split at step
          · obtain ⟨⟨out,nodes⟩,_⟩ := (by simpa only [Bool.and_eq_true] using step)
            obtain ⟨t,ty⟩ := Option.isSome_iff_exists.mp out
            exact ⟨t,ty,nodes⟩
          · contradiction
        obtain ⟨t,hc⟩ := typed
        apply retain hp
        intro ρ sorted
        exact (stepsTo_meaning b sep eqs step ρ sorted).symm.trans
          (((simplify b sep) t c hc).meaning ρ sorted)
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem outputSpelling (b : Basis ctx M) : Preserves ctx.sig M ctx.outputSpelling := by
  intro s p hp
  unfold Context.outputSpelling
  split
  · split
    · exact .refl hp
    · exact respell b s _ hp
  · exact respell b s _ hp

theorem respelled_meaning (b : Basis ctx M) {p q : Pat} (same : ctx.respelled p q = true) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → M.denotes ρ p = M.denotes ρ q := by
  intro ρ sorted
  unfold Context.respelled at same
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at same
  obtain ⟨⟨⟨⟨⟨_, ⟨t, left⟩⟩, leftNodes⟩, ⟨u, right⟩⟩, rightNodes⟩, joined⟩ := same
  have l := (respell b).bottomUp t p ⟨left, leftNodes⟩
  have r := (respell b).bottomUp u q ⟨right, rightNodes⟩
  rw [l.meaning ρ sorted, r.meaning ρ sorted, joined]

theorem sameValue_meaning (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    {p q : Pat} (same : ctx.sameValue p q = true) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → M.denotes ρ p = M.denotes ρ q := by
  intro ρ sorted
  unfold Context.sameValue at same
  rcases Bool.or_eq_true_iff.mp same with direct | same
  · rcases Bool.or_eq_true_iff.mp direct with stepped | spelled
    · rcases Bool.or_eq_true_iff.mp stepped with near | back
      · rcases Bool.or_eq_true_iff.mp near with tie | forth
        · exact tied_meaning eqs tie ρ sorted
        · exact stepsTo_meaning b sep eqs forth ρ sorted
      · exact (stepsTo_meaning b sep eqs back ρ sorted).symm
    · exact respelled_meaning b spelled ρ sorted
  obtain ⟨⟨n, entries⟩, listed, hit⟩ := List.any_eq_true.mp same
  obtain ⟨e0, _, ok⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨name, _⟩, ⟨t, out⟩⟩, nodes⟩, forP⟩, forQ⟩ := ok
  have found : ctx.info.equations[e0.head.name]? = some entries := by
    rw [name]
    exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mp listed
  have call : Checked ctx.sig [] t (.app e0.head e0.args) := ⟨out, nodes⟩
  obtain ⟨e1, m1, h1⟩ := List.any_eq_true.mp forP
  obtain ⟨e2, m2, h2⟩ := List.any_eq_true.mp forQ
  rw [beq_iff_eq] at h1 h2
  rw [← applied_meaning b sep eqs (simplify b sep) found m1 call h1 ρ sorted,
    applied_meaning b sep eqs (simplify b sep) found m2 call h2 ρ sorted]

theorem meetValues (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M) :
    Preserves ctx.sig M ctx.meetValues := by
  intro s raw hp
  unfold Context.meetValues
  split
  next a u t l r =>
    split
    next good =>
      simp only [Bool.and_eq_true, beq_iff_eq] at good
      obtain ⟨⟨rfl, inh⟩, same⟩ := good
      have eq := Option.some.inj hp.1
      subst s
      obtain ⟨hl, _⟩ := hp.test.binary
      apply to_top b hp
      intro ρ hρ z hz
      obtain ⟨y, hy⟩ := b.inhabited ρ hρ _ hl.2 inh
      have both : M.denotes ρ r y := by
        rw [← sameValue_meaning b sep eqs same ρ hρ]
        exact hy
      exact ⟨hz, y, hy, both⟩
    · exact .refl hp
  · exact .refl hp

theorem tieRoot (eqs : Equations ctx M) : Preserves ctx.sig M ctx.tieRoot := by
  intro s raw hp
  unfold Context.tieRoot
  split
  next u p t q =>
    split
    next same =>
      apply retain hp
      intro ρ sorted
      have eq := tied_meaning eqs same ρ sorted
      funext z
      apply propext
      change (M.denotes ρ p z ∧ M.carrier (t.subst KSort.var) z ∧ ¬ M.denotes ρ q z) ↔ False
      rw [eq]
      exact ⟨fun h => h.2.2 h.1, False.elim⟩
    · exact .refl hp
  next u p q _ =>
    split
    next same =>
      apply retain hp
      intro ρ sorted
      have eq := tied_meaning eqs (Bool.and_eq_true_iff.mp same).2 ρ sorted
      funext z
      apply propext
      change (M.denotes ρ p z ∧ M.denotes ρ q z) ↔ M.denotes ρ p z
      rw [eq]
      exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    · exact .refl hp
  next h args =>
    split
    · dsimp only
      split
      · apply retain hp
        exact (Tie.normal eqs.ties _ s _ hp).meaning
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

private theorem emptySide_meaning {ρ : Valuation M} {p : Pat} (empty : Context.emptySide p = true) :
    ∀ z, ¬ M.denotes ρ p z := by
  intro z hz
  unfold Context.emptySide at empty
  split at empty
  · exact (show False from hz)
  · exact (show False ∧ _ from hz).1
  · cases empty

private theorem member_holds {η : Valuation M} {p g : Pat} {x : Var} {t : KSort} {v : M.Val}
    (typed : Checked ctx.sig [] t p) (found : Context.memberOf? p = some (x, g))
    (here : η.elem x = v) (elem : x.isSet = false) (inside : M.denotes η g v) :
    Included (M.carrier t) (M.denotes η p) := by
  have var : M.denote KSort.var η (.var x) v := by
    simp [Model.denote, elem, here]
  unfold Context.memberOf? at found
  split at found
  next a r y q =>
    cases Option.some.inj found
    have rt : t = r := (Option.some.inj typed.1).symm
    subst rt
    intro z hz
    change M.carrier (t.subst KSort.var) z ∧
      ∃ w, M.denote KSort.var η (.var x) w ∧ M.denote KSort.var η g w
    exact ⟨by rw [KSort.subst_id]; exact hz, v, var, inside⟩
  next s1 u1 s2 a r y q u2 =>
    cases Option.some.inj found
    have e1 : t = s1 := (Option.some.inj typed.1).symm
    subst e1
    obtain ⟨top1, rest⟩ := typed.binary
    have e2 : t = s2 := (Option.some.inj rest.1).symm
    subst e2
    obtain ⟨mem, top2⟩ := rest.binary
    have e3 : t = r := (Option.some.inj mem.1).symm
    have e4 : t = u1 := (Option.some.inj top1.1).symm
    have e5 : t = u2 := (Option.some.inj top2.1).symm
    subst e3 e4 e5
    intro z hz
    have hz' : M.carrier (t.subst KSort.var) z := by rw [KSort.subst_id]; exact hz
    change M.carrier (t.subst KSort.var) z ∧
      ((M.carrier (t.subst KSort.var) z ∧
        ∃ w, M.denote KSort.var η (.var x) w ∧ M.denote KSort.var η g w) ∧
        M.carrier (t.subst KSort.var) z)
    exact ⟨hz', ⟨hz', v, var, inside⟩, hz'⟩
  · cases found

theorem coversAt (b : Basis ctx M) (eqs : Equations ctx M) {hs}
    (listed : (s,hs) ∈ ctx.coversAt s) :
    M.NoJunk s (Written.Listed ctx.sig hs) (fun _ => False) := by
  unfold Context.coversAt at listed
  split at listed
  next ok =>
    rcases List.mem_cons.mp listed with eq|more
    case inr => exact eqs.covers s hs more
    cases (Prod.mk.inj eq).2
    simp only [Context.generatedCover,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨ctor,gen⟩,active⟩,cover⟩,all⟩ := ok
    have profile (d) (mem : d ∈ ctx.sig.declarations) (mark : Presentation.generator d = true) :
        d.params = [] ∧ ctx.sig.profile? ⟨d.name,[]⟩ = some (d.args,d.result) := by
      have hd := List.all_eq_true.mp all d mem
      simpa [mark] using hd
    obtain ⟨d,mem,yes⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp cover).2
    have g := (Bool.and_eq_true_iff.mp yes).1
    have dec : Declared ctx.sig d (d.operation []) :=
      ⟨mem,by simp [SymbolDecl.operation,(profile d mem g).1],rfl,rfl⟩
    obtain ⟨_,ext,attr⟩ := b.attributes
    have finite := (attr.presentation active _ ⟨d,dec,stableConstructor.sound g _⟩).finite
      (ext.of_selected ctor) (ext.of_selected gen) s cover
    intro z hz
    right
    apply finite z hz (fun t v => t = s → ∃ op, Written.Listed ctx.sig (ctx.generatorList s) op ∧
      op.result = s ∧ M.Produces op v) _ _ rfl
    · exact fun _ _ no eq => False.elim (no (eq.symm ▸ cover))
    · rintro _ ⟨a,src,mark,rfl⟩ xs typed _ v rel (eq : a.result = s)
      have member : Head.mk a.name [] ∈ ctx.generatorList s :=
        List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨src,by simp [mark,eq]⟩,rfl⟩
      exact ⟨_,⟨member,(profile a src mark).2,rfl⟩,eq,xs,typed,rel⟩
  next => exact eqs.covers s hs listed

theorem emptyCall (b : Basis ctx M) (eqs : Equations ctx M) :
    Preserves ctx.sig M ctx.emptyCall := by
  intro s raw hp
  unfold Context.emptyCall
  split
  next h a =>
    split
    next d out eqns _ found =>
      split
      next ok =>
        apply retain hp
        intro ρ sorted
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨argSort, argNodes⟩, covered⟩ := ok
        obtain ⟨⟨d', gens⟩, listed, hit⟩ := List.any_eq_true.mp covered
        simp only [Bool.and_eq_true, beq_iff_eq] at hit
        obtain ⟨same, all⟩ := hit
        cases same
        funext w
        apply propext
        refine ⟨fun hw => ?_, False.elim⟩
        change ∃ xs, M.denoteArgs KSort.var ρ [a] xs ∧ M.rel (h.subst KSort.var) xs w at hw
        obtain ⟨xs, ⟨v, vs, rfl, hv, nil⟩, rel⟩ := hw
        cases (show vs = [] from nil)
        have inD := b.model.of_every a d argNodes argSort ρ sorted v hv
        rcases coversAt b eqs listed v inD with junk | ⟨op, ⟨member, profiled⟩, _, ys, typedArgs, produced⟩
        · exact junk
        obtain ⟨e, mem, shape⟩ := List.any_eq_true.mp (List.all_eq_true.mp all op.head member)
        obtain ⟨t, _, valid, _, _, _, premise⟩ := eqs.normal h.name eqns found e mem
        unfold Context.emptyAt at shape
        simp only [Bool.and_eq_true, beq_iff_eq] at shape
        obtain ⟨⟨headEq, emptyRhs⟩, shape⟩ := shape
        have carried : ∀ x : Var, x.ty = d → M.carrier (x.ty.subst KSort.var) v := by
          intro x xt
          rw [xt, KSort.subst_id]
          exact inD
        split at shape
        next x y g formal bound =>
          obtain ⟨prem, hprem, memb⟩ := Option.bind_eq_some_iff.mp bound
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at shape
          obtain ⟨⟨⟨⟨xy, notSet⟩, xty⟩, gc⟩, cprof⟩ := shape
          cases xy
          have args : op.args = [] :=
            (Prod.mk.inj (Option.some.inj (profiled.1.symm.trans cprof))).1
          rw [args] at typedArgs
          cases ys with
          | cons _ _ => exact typedArgs.elim
          | nil =>
            have sortedη := sorted.put (x := x) (v := v) (carried x xty)
            have here : (ρ.put x v).elem x = v := by simp [Valuation.put]
            have inside : M.denotes (ρ.put x v) (.app g []) v := by
              change ∃ xs, M.denoteArgs KSort.var (ρ.put x v) [] xs ∧
                M.rel (g.subst KSort.var) xs v
              exact ⟨[], rfl, by rw [Head.subst_id, gc]; exact produced⟩
            have eq := valid (ρ.put x v) sortedη fun p hp => by
              rw [hprem] at hp
              cases hp
              exact member_holds (premise prem hprem) memb here notSet inside
            have lhs : M.denotes (ρ.put x v) (.app e.head e.args) w := by
              rw [formal, headEq]
              change ∃ xs, M.denoteArgs KSort.var (ρ.put x v) [.var x] xs ∧
                M.rel (h.subst KSort.var) xs w
              exact ⟨[v], ⟨v, [], rfl, by simp [Model.denote, notSet, here], rfl⟩, rel⟩
            rw [eq] at lhs
            exact emptySide_meaning emptyRhs w lhs
        next x y g z formal bound =>
          obtain ⟨prem, hprem, memb⟩ := Option.bind_eq_some_iff.mp bound
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne, ne_eq] at shape
          obtain ⟨⟨⟨⟨⟨⟨xy, notSet⟩, xty⟩, gc⟩, zx⟩, zElem⟩, cprof⟩ := shape
          cases xy
          have args : op.args = [z.ty] :=
            (Prod.mk.inj (Option.some.inj (profiled.1.symm.trans cprof))).1
          rw [args] at typedArgs
          cases ys with
          | nil => exact typedArgs.elim
          | cons arg rest =>
            cases rest with
            | cons _ _ => exact typedArgs.2.elim
            | nil =>
              have typedArg : M.carrier (z.ty.subst KSort.var) arg := by
                rw [KSort.subst_id]
                exact typedArgs.1
              have sortedη := (sorted.put (x := x) (v := v) (carried x xty)).put (x := z)
                (v := arg) typedArg
              have xz : (x == z) = false := beq_eq_false_iff_ne.mpr fun eq => zx eq.symm
              have here : ((ρ.put x v).put z arg).elem x = v := by
                simp only [Valuation.put, xz, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
              have there : ((ρ.put x v).put z arg).elem z = arg := by simp [Valuation.put]
              have inside : M.denotes ((ρ.put x v).put z arg) (.app g [.var z]) v := by
                change ∃ xs, M.denoteArgs KSort.var ((ρ.put x v).put z arg) [.var z] xs ∧
                  M.rel (g.subst KSort.var) xs v
                exact ⟨[arg], ⟨arg, [], rfl, by simp [Model.denote, zElem, there], rfl⟩,
                  by rw [Head.subst_id, gc]; exact produced⟩
              have eq := valid ((ρ.put x v).put z arg) sortedη fun p hp => by
                rw [hprem] at hp
                cases hp
                exact member_holds (premise prem hprem) memb here notSet inside
              have lhs : M.denotes ((ρ.put x v).put z arg) (.app e.head e.args) w := by
                rw [formal, headEq]
                change ∃ xs, M.denoteArgs KSort.var ((ρ.put x v).put z arg) [.var x] xs ∧
                  M.rel (h.subst KSort.var) xs w
                exact ⟨[v], ⟨v, [], rfl, by simp [Model.denote, notSet, here], rfl⟩, rel⟩
              rw [eq] at lhs
              exact emptySide_meaning emptyRhs w lhs
        · cases shape
      · exact .refl hp
    · exact .refl hp
  · exact .refl hp

theorem definedValue (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M) :
    Preserves ctx.sig M ctx.definedValue := by
  intro s raw hp
  unfold Context.definedValue
  split
  next a u h c =>
    split
    next ok =>
      unfold Context.valueOf at ok
      obtain ⟨p, _, shape⟩ := List.any_eq_true.mp ok
      simp only [Bool.and_eq_true] at shape
      obtain ⟨⟨inh, nodes⟩, reached⟩ := shape
      have us : u = s := Option.some.inj hp.1
      subst us
      apply retain hp
      intro ρ sorted
      obtain ⟨v, hv⟩ := b.inhabited ρ sorted _ nodes inh
      have same : M.denotes ρ p = M.denotes ρ (.app h [c]) := by
        rcases Bool.or_eq_true_iff.mp reached with direct | chain
        · exact stepsTo_meaning b sep eqs direct ρ sorted
        · obtain ⟨r, _, both⟩ := List.any_eq_true.mp chain
          obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp both
          exact (stepsTo_meaning b sep eqs first ρ sorted).trans
            (stepsTo_meaning b sep eqs second ρ sorted)
      rw [same] at hv
      funext z
      apply propext
      change (M.carrier (u.subst KSort.var) z ∧ Inhabits (M.denotes ρ (.app h [c]))) ↔
        M.carrier (u.subst KSort.var) z
      exact ⟨fun found => found.1, fun found => ⟨found, v, hv⟩⟩
    · exact .refl hp
  · exact .refl hp

theorem ownDefined (b : Basis ctx M) : Preserves ctx.sig M ctx.ownDefined := by
  intro s raw hp
  unfold Context.ownDefined
  split
  next u p a t q =>
    split
    next stands =>
      have eq : u = s := Option.some.inj hp.1
      subst u
      apply retain hp
      intro ρ sorted
      funext z
      apply propext
      constructor
      · exact And.left
      · intro value
        have typed : Checked ctx.sig [] t (.test .ceil a t q) := ⟨rfl, hp.binary.2.2⟩
        have sort : t = s := Option.some.inj (typed.1.symm.trans hp.binary.2.1)
        exact ⟨value, by rw [sort]; exact (b.sorted sorted hp.binary.1).inside z value,
          standsIn_alive p stands ⟨z, value⟩⟩
    · exact .refl hp
  · exact .refl hp

theorem meetArgument (b : Basis ctx M) : Preserves ctx.sig M ctx.meetArgument := by
  intro s raw hp
  unfold Context.meetArgument
  split
  next a t u h p g q =>
    split
    next w found =>
      split at found
      next ok =>
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        obtain ⟨⟨⟨same, _⟩, mono⟩, total⟩ := ok
        subst g
        have eq : t = s := Option.some.inj hp.1
        subst t
        have sort : u = a := Option.some.inj hp.test.1
        subst u
        obtain ⟨hl, hr⟩ := hp.test.binary
        apply retain hp
        intro ρ sorted
        funext z
        apply propext
        change M.carrier (s.subst KSort.var) z ∧
            Inhabits (M.denote KSort.var ρ (.bin .conj a (.app h [p]) (.app h [q]))) ↔
          M.carrier (s.subst KSort.var) z ∧ Inhabits (M.denote KSort.var ρ (.bin .conj w p q))
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨y, l, r⟩
          obtain ⟨ts, prof, ground, typed, children⟩ := P1.checked_app hl.2 hl.1
          obtain ⟨us, other, _, rest, others⟩ := P1.checked_app hr.2 hr.1
          have sorts : ts = us := congrArg Prod.fst (Option.some.inj (prof.symm.trans other))
          subst us
          rw [Model.denote, Head.subst_id] at l r
          obtain ⟨xs, lx, hx⟩ := l
          obtain ⟨ys, ry, hy⟩ := r
          have eq := b.injective ⟨h, ts, a⟩ ⟨prof, ground⟩ mono xs ys
            (b.model.args_of_every [p] ts children typed ρ sorted xs lx)
            (b.model.args_of_every [q] ts others rest ρ sorted ys ry) y hx hy
          subst ys
          rw [Model.denoteArgs] at lx ry
          obtain ⟨v, tail, rfl, hv, _⟩ := lx
          obtain ⟨v', tail', eq, hv', _⟩ := ry
          have same : v = v' := List.head_eq_of_cons_eq eq
          subst v'
          exact ⟨v, hv, hv'⟩
        · rintro ⟨v, hv, hv'⟩
          obtain ⟨y, rel⟩ := total_at b sorted hl total hv
          exact ⟨y, Model.app_unary.mpr ⟨v, hv, rel⟩, Model.app_unary.mpr ⟨v, hv', rel⟩⟩
      · exact absurd found (by simp)
    · exact .refl hp
  · exact .refl hp

theorem definedArgument (b : Basis ctx M) : Preserves ctx.sig M ctx.definedArgument := by
  intro s raw hp
  unfold Context.definedArgument
  split
  next a t h p =>
    split
    next w found =>
      split at found
      next total =>
        have eq : t = s := Option.some.inj hp.1
        subst t
        apply retain hp
        intro ρ sorted
        funext z
        apply propext
        change M.carrier (s.subst KSort.var) z ∧ Inhabits (M.denote KSort.var ρ (.app h [p])) ↔
          M.carrier (s.subst KSort.var) z ∧ Inhabits (M.denote KSort.var ρ p)
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨v, hv, _⟩ := Model.app_unary.mp hy
          exact ⟨v, hv⟩
        · exact total_unary b sorted hp.test total
      · exact absurd found (by simp)
    · exact .refl hp
  · exact .refl hp

theorem pass (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (guarded : Preserves ctx.sig M check) (limit : Nat) :
    Preserves ctx.sig M (ctx.normalizePass check limit) :=
  let facts := (((hookValue b sep eqs).thenDo (closedMember b)).thenDo
    (excludedValue b)).thenDo (boundedConstant b sep)
  let facts := ((facts.thenDo (sortValue b)).thenDo (fixedCall b)).thenDo (twinEquality b)
  let spelling := (((facts.thenDo (counterexample b sep)).thenDo
    (contractIdentity b)).thenDo (canonical b)).thenDo (outputSpelling b)
  let logic := ((((spelling.thenDo (logicRoot b)).thenDo (emptyAll b)).thenDo
    (simplifyRoot b sep)).thenDo (fuse b)).thenDo (projectGuard b)
  let meets := (((logic.thenDo (imageMeet b (fuse b))).thenDo (meetValues b sep eqs)).thenDo
    (meetEmpty b sep)).thenDo (absorb b)
  let witnesses := ((meets.thenDo (instantiateWitness b sep limit)).thenDo
    (ownValue b)).thenDo (constantWitness b sep limit)
  let equations := ((witnesses.thenDo (openWitness b sep limit)).thenDo
    narrowScope).thenDo (equationRoot (cap := limit) b sep eqs guarded)
  let calls := ((equations.thenDo (dropArgument b sep limit)).thenDo
    (liftTest b)).thenDo (tieRoot eqs)
  let values := (((calls.thenDo (constantImage b)).thenDo (emptyCall b eqs)).thenDo
    (definedValue b sep eqs)).thenDo (ownDefined b)
  ((values.thenDo (meetArgument b)).thenDo (definedArgument b)).bottomUp

theorem rounds {sig : Signature} {step : Pat → Pat} (sound : Preserves sig M step)
    (limit n : Nat) :
    Preserves sig M (fun p => (iterate step limit n p).term) := by
  intro s p hp
  induction n generalizing p with
  | zero => exact .refl hp
  | succ n ih =>
    dsimp only
    rw [iterate]
    dsimp only
    split
    · exact .refl hp
    · split
      · exact .refl hp
      · have one := sound s p hp
        exact one.trans (ih _ one.checked)

theorem guardDepth (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (limits : Limits) (limit depth : Nat) :
    Preserves ctx.sig M (ctx.checkGuard limits limit depth) := by
  induction depth with
  | zero => exact simplify b sep
  | succ n ih => exact rounds (pass b sep eqs ih limit) limit limits.guardPasses

theorem normalizeWith (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (limits : Limits) :
    Preserves ctx.sig M (fun p => (ctx.normalizeWith limits p).term) := by
  intro s p hp
  let limit := p.nodeCount + limits.extraNodes
  have guarded := guardDepth b sep eqs limits limit limits.guardDepth
  exact rounds (pass b sep eqs guarded limit) limit limits.passes s p hp

theorem through (b : Basis ctx M) (targets : List (KSort × KSort)) :
    Preserves ctx.sig M (ctx.through targets) := by
  intro s p hp
  unfold Context.through
  split
  next =>
    split
    · exact .refl hp
    next =>
      dsimp only
      split
      next good =>
        simp only [Bool.and_eq_true, beq_iff_eq] at good
        apply retain hp
        intro ρ hρ
        have inv := (fuse b s _ ⟨good.1.2.trans hp.1, good.2⟩).meaning ρ hρ
        rw [good.1.1.2] at inv
        exact inv.symm
      · exact .refl hp
  · exact .refl hp

variable {known : List Pat}

def ReadyValues (ctx : Context) (known : List Pat) := ∀ p ∈ known, ctx.readyValue p = true

theorem storedChild (prior : ReadyValues ctx known) {p : Pat}
    (ok : known.any (ctx.storedChild p) = true) : ctx.readyValue p = true := by
  obtain ⟨v,mem,hit⟩ := List.any_eq_true.mp ok
  have hv := prior v mem
  cases v <;> try contradiction
  next h ps =>
    obtain ⟨child,miss⟩ := Bool.and_eq_true_iff.mp hit
    have entry := List.contains_iff_mem.mp child
    simp only [Context.readyValue, Bool.and_eq_true, Context.singleton, Context.hostSingleton,
      Option.isNone_iff_eq_none.mp miss, Bool.false_and, Bool.or_false] at hv
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Pat.closed_app_children hv.1.1 p entry, List.all_eq_true.mp hv.1.2.2 p entry⟩,
      ((Pat.every_app_iff _ _ _).mp hv.2).2 p entry⟩

private theorem readyApp (fn : ctx.functional h = true)
    {ps : List Pat} (node : P1.nodeOK ctx.sig [] (.app h ps) = true)
    (children : ReadyValues ctx ps) : ctx.readyValue (.app h ps) = true := by
  simp only [ReadyValues, Context.readyValue, Bool.and_eq_true] at children
  simp only [Context.readyValue, Bool.and_eq_true, Pat.every_app_iff]
  refine ⟨⟨?_, ?_⟩, node, fun q mem => (children q mem).2⟩
  · rw [Pat.closed, List.isEmpty_iff, Pat.freeVars_app, List.eq_nil_iff_forall_not_mem]
    intro x hx
    obtain ⟨_,hm,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    rw [List.isEmpty_iff.mp (children q hq).1.1] at hx
    exact List.not_mem_nil hx
  · rw [Context.singleton, fn, Bool.true_and]
    exact Bool.or_eq_true_iff.mpr (.inl (List.all_eq_true.mpr fun q mem => (children q mem).1.2))

private theorem readyApp_children {ps : List Pat}
    (miss : Builtin.call? ctx.sig h ps = none)
    (ready : ctx.readyValue (.app h ps) = true) : ReadyValues ctx ps := by
  simp only [Context.readyValue, Bool.and_eq_true, Context.singleton, Context.hostSingleton,
    miss, Bool.false_and, Bool.or_false, Pat.every_app_iff] at ready
  intro q mem
  simp only [Context.readyValue, Bool.and_eq_true]
  exact ⟨⟨Pat.closed_app_children ready.1.1 q mem,
    List.all_eq_true.mp ready.1.2.2 q mem⟩, ready.2.2 q mem⟩

private theorem storedChild_checks (prior : ReadyValues ctx known) {p : Pat}
    (hit : known.any (Context.appChild p) = true) :
    p.closed = true ∧ p.every (P1.nodeOK ctx.sig []) = true := by
  obtain ⟨parent, mem, hit⟩ := List.any_eq_true.mp hit
  have ready := prior parent mem
  cases parent <;> try contradiction
  next h ps =>
    have child := List.contains_iff_mem.mp hit
    simp only [Context.readyValue, Bool.and_eq_true, Pat.every_app_iff] at ready
    exact ⟨Pat.closed_app_children ready.1.1 p child, ready.2.2 p child⟩

theorem checkedValueWith_eq_readyValue (prior : ReadyValues ctx known) (reuseHooks : Bool)
    (p : Pat) : ctx.checkedValueWith reuseHooks known p = ctx.readyValue p := by
  by_cases hit : (known.contains p || known.any (ctx.storedChild p)) = true
  · have ready : ctx.readyValue p = true := by
      rcases Bool.or_eq_true_iff.mp hit with mem | child
      · exact prior p (List.contains_iff_mem.mp mem)
      · exact storedChild prior child
    cases p <;> simp only [Context.checkedValueWith, hit, Bool.true_or, ready]
  have miss := Bool.eq_false_iff.mpr hit
  by_cases child : (reuseHooks && known.any (Context.appChild p)) = true
  · obtain ⟨closed, nodes⟩ := storedChild_checks prior (Bool.and_eq_true_iff.mp child).2
    have same : ctx.readyValue p = ctx.singleton p := by simp [Context.readyValue, closed, nodes]
    cases p <;> simp only [Context.checkedValueWith, miss, Bool.false_or, child, ↓reduceIte, same]
  have noChild := Bool.eq_false_iff.mpr child
  cases p <;> rw [Context.checkedValueWith.eq_def, miss, Bool.false_or, noChild,
    ite_eq_right Bool.false_ne_true]
  case app h ps =>
    dsimp only
    split
    next ok =>
      obtain ⟨fn,node⟩ := Bool.and_eq_true_iff.mp ok
      have children : ps.all (ctx.checkedValueWith reuseHooks known) = ps.all ctx.readyValue := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro all q mem
          rw [← checkedValueWith_eq_readyValue prior reuseHooks q]
          exact all q mem
        · intro all q mem
          rw [checkedValueWith_eq_readyValue prior reuseHooks q]
          exact all q mem
      rw [children]
      split
      next no =>
        exact Bool.eq_iff_iff.mpr ⟨fun ok => readyApp fn node (List.all_eq_true.mp ok),
          fun ok => List.all_eq_true.mpr (readyApp_children (Option.isNone_iff_eq_none.mp no) ok)⟩
      · apply Bool.or_eq_right_iff_imp.mpr
        intro good
        exact readyApp fn node (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2)
    · rfl
termination_by sizeOf p
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem mem
    subst_vars
    simp_wf
    omega

theorem checkedGroundValue_eq_checkedValue (prior : ReadyValues ctx known) (p : Pat) :
    ctx.checkedGroundValue known p = ctx.checkedValue known p :=
  (checkedValueWith_eq_readyValue prior true p).trans (checkedValueWith_eq_readyValue prior false p).symm

theorem reuseValue (prior : ReadyValues ctx known) (p : Pat)
    (ok : ctx.checkedValue known p = true) : ctx.readyValue p = true :=
  (checkedValueWith_eq_readyValue prior false p).symm.trans ok

theorem checkedValue (prior : ReadyValues ctx known) {p : Pat} (ok : ctx.checkedValue known p = true) :
    p.closed = true ∧ ctx.singleton p = true ∧ p.every (P1.nodeOK ctx.sig []) = true := by
  have ready := reuseValue prior p ok
  simp only [Context.readyValue,Bool.and_eq_true] at ready
  exact ⟨ready.1.1,ready.1.2,ready.2⟩

private theorem groundLeaf (b : Basis ctx M) (safe : Preserves ctx.sig M check)
    (sorted : ρ.Sorted ctx.sig KSort.var) {p : Pat} (hp : Checked ctx.sig [] t p)
    (ok : isTop (check p) = true) : Included (M.carrier t) (M.denotes ρ p) := by
  have rep := safe _ _ hp
  rw [rep.meaning ρ sorted]
  intro z hz
  exact top_full (b.sorted sorted rep.checked) ok (by rw [KSort.subst_id]; exact hz)

private theorem groundAll (b : Basis ctx M) (safe : Preserves ctx.sig M check)
    (sorted : ρ.Sorted ctx.sig KSort.var) (p : Pat) (hp : Checked ctx.sig [] t p)
    (ok : Context.groundAll check p = true) : Included (M.carrier t) (M.denotes ρ p) := by
  cases p with
  | bin op s p q =>
    cases op with
    | conj =>
      have eq : s = t := Option.some.inj hp.1
      subst s
      rw [Context.groundAll, Bool.and_eq_true] at ok
      exact fun _ hz => ⟨groundLeaf b safe sorted hp.binary.1 ok.1 _ hz,
        groundAll b safe sorted q hp.binary.2 ok.2 _ hz⟩
    | _ => exact groundLeaf b safe sorted hp ok
  | _ => exact groundLeaf b safe sorted hp ok
termination_by structural p

section
variable {recur : Context.GroundFrame → Pat → Pat} {done known : Context.GroundFrame}

private theorem expose (prior : ReadyValues ctx known.values) (p : Pat) :
    ReadyValues ctx (ctx.expose known p).values := by
  cases p <;> try exact prior
  case app h ps =>
    simp only [Context.expose]
    split
    next ok =>
      obtain ⟨mem,miss⟩ := Bool.and_eq_true_iff.mp ok
      intro q hq
      rcases List.mem_append.mp hq with child | old
      · exact storedChild prior (List.any_eq_true.mpr
          ⟨.app h ps, List.contains_iff_mem.mp mem, Bool.and_eq_true_iff.mpr
            ⟨List.contains_iff_mem.mpr child, miss⟩⟩)
      · exact prior _ old
    · exact prior

private theorem unpack {known : Context.GroundFrame} (prior : ReadyValues ctx known.values) (pats args : List Pat) :
    ReadyValues ctx (ctx.unpack known pats args).values := by
  rw [Context.unpack.eq_def]
  split
  · exact unpack (unpack (expose prior _) _ _) _ _
  · exact unpack prior _ _
  · exact prior
termination_by sizeOf pats

/-- Proposals are untrusted. Check each binding, reconstruct the call and
    require the entire instantiated premise, including priority guards. -/
theorem groundCall (b : Basis ctx M) (prior : ReadyValues ctx known.values)
    (safe : ∀ ds, ReadyValues ctx ds.values → Preserves ctx.sig M (recur ds))
    (call : Checked ctx.sig [] s (.app h args)) (proof : Justified ctx.sig M eqn)
    (hit : ctx.groundCall known recur cap h args eqn = some (done,q)) :
    ReadyValues ctx done.values ∧ Replaces ctx.sig M s (.app h args) q := by
  unfold Context.groundCall at hit
  obtain ⟨_, step⟩ := Written.after_guard hit
  obtain ⟨_, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_, step⟩ := Written.after_guard step
  obtain ⟨env, _, step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨same, step⟩ := Written.after_guard step
  obtain ⟨ok, step⟩ := Written.after_guard step
  obtain ⟨accepted, step⟩ := Written.after_guard step
  obtain ⟨out, ret⟩ := Written.after_guard step
  cases Option.some.inj ret
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  have opened := unpack prior eqn.args args
  simp only [checkedGroundValue_eq_checkedValue opened] at ok
  have ready : ReadyValues ctx (env.map Prod.snd) := by
    intro p mem
    obtain ⟨pair,h,rfl⟩ := List.mem_map.mp mem
    exact reuseValue opened _ (ok pair h).2
  refine ⟨ready,?_⟩
  have sub : Match.Substitution ctx env := by
    constructor <;> intro x v hv <;>
      obtain ⟨before,after,eq,_⟩ := List.lookup_eq_some_iff.mp hv <;>
      have hx := ok (x,v) (by rw [eq]; exact List.mem_append_right _ (.head _))
    · exact ⟨hx.1.2, (checkedValue opened hx.2).2.2⟩
    · have info := checkedValue opened hx.2
      exact ⟨hx.1.1, info.2.1, info.1⟩
  obtain ⟨t, r, valid, bound, lhs, rhs, premise⟩ := proof
  have typed := TypedTerms.substitute sub.typed lhs
  dsimp only at same
  rw [eq_of_beq same] at typed
  have sr : s = r := Option.some.inj (call.1.symm.trans typed.1)
  subst r
  refine ⟨TypedTerms.substitute sub.typed rhs, ?_, ?_⟩
  · intro x hx
    have closed := (Pat.closed_subst_iff sub.checked.closed eqn.rhs).mpr fun y hy =>
      Option.isSome_iff_ne_none.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp out).2 y hy)
    have empty := List.isEmpty_iff.mp closed
    rw [empty] at hx
    contradiction
  intro ρ sorted
  obtain ⟨η,sη,assigned⟩ := sub.assign b sorted
  have prem : ∀ p, eqn.premise = some p → Included (M.carrier t) (M.denotes η p) := by
    intro p hp
    rw [hp, Context.groundPremise] at accepted
    have checked := TypedTerms.substitute sub.typed (premise p hp)
    rw [← assigned.denotes (bound.premise p hp)]
    exact groundAll b (safe _ ready) sorted _ checked (Bool.and_eq_true_iff.mp accepted).2
  have left := assigned.denotes bound.lhs
  rw [eq_of_beq same] at left
  exact left.trans ((valid η sη prem).trans (assigned.denotes bound.rhs).symm)

theorem descend {f : Pat → Pat} (safe : Preserves ctx.sig M f) :
    Preserves ctx.sig M (Context.descend f) := by
  intro s p hp
  cases p with
  | app h args =>
    obtain ⟨ts, profile, sorts, types, children⟩ := P1.checked_app hp.2 hp.1
    suffices ReplacedArgs ctx.sig M ts args (args.map f) from this.app h profile sorts
    clear hp profile
    induction args generalizing ts with
    | nil => exact ⟨types, children, fun _ h => h, fun _ _ => rfl⟩
    | cons p ps ih =>
      cases ts with
      | nil => simp [P1.argumentsOK] at types
      | cons t ts =>
        obtain ⟨head, rest⟩ := P1.checked_args_cons types
        exact ReplacedArgs.cons (safe t p ⟨head, children _ (.head _)⟩)
          (ih ts rest (fun _ h => children _ (.tail _ h)))
  | bind b t v p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    exact (safe _ p hp.body).binder b v hp
  | un op t p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    exact Replaces.unary op hp (safe _ p hp.unary)
  | bin op t p q =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    rw [Context.descend]
    apply Replaces.binary op hp (safe _ p hp.binary.1)
    split
    · exact .refl hp.binary.2
    · exact safe _ q hp.binary.2
  | test op a t p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    exact Replaces.test op hp (safe _ p hp.test)
  | cmp op a t p q =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    exact Replaces.compare op hp (safe _ p hp.compare.1) (safe _ q hp.compare.2)
  | _ => exact .refl hp

theorem groundRoot (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (prior : ReadyValues ctx known.values)
    (safe : ∀ ds, ReadyValues ctx ds.values → Preserves ctx.sig M (recur ds)) (cap : Nat) :
    Preserves ctx.sig M (ctx.groundRoot known recur cap) := by
  intro s p hp
  have regular := simplifyRoot b sep
  cases p with
  | app h args =>
    have fallback := (regular.thenDo (fuse b)) _ _ hp
    have host : Replaces ctx.sig M s (.app h args) (ctx.groundHost (.app h args)) := by
      unfold Context.groundHost
      dsimp only
      split
      · exact fallback.trans (simplify b sep _ _ fallback.checked)
      · exact fallback
    rw [Context.groundRoot]
    dsimp only
    split
    · exact host
    split
    next entries lookup =>
      split
      next ds q found =>
        obtain ⟨e,mem,hit⟩ := uniqueMatch_mem found
        obtain ⟨rd,rep⟩ := groundCall b prior safe hp (eqs.normal _ _ lookup e mem) hit
        have spelling := respell b _ _ rep.checked
        exact rep.trans (spelling.trans (safe ds rd _ _ spelling.checked))
      · exact .refl hp
    · exact .refl hp
  | cmp op a t p q =>
    cases op with
    | eq => exact regular _ _ hp
    | mem =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      rw [Context.groundRoot]
      split
      next hit =>
        obtain ⟨eq,one⟩ := Bool.and_eq_true_iff.mp hit
        have := eq_of_beq eq
        subst q
        apply to_top b hp
        intro ρ sorted z hz
        rcases Bool.or_eq_true_iff.mp one with stored | one
        · have full := prior _ (List.contains_iff_mem.mp stored)
          obtain ⟨v,hv⟩ := b.single ρ sorted p hp.compare.1.2
            (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp full).1).2
          exact ⟨hz,v,(hv v).mpr rfl,(hv v).mpr rfl⟩
        obtain ⟨v, hv⟩ := b.inhabited ρ sorted p hp.compare.1.2 one
        exact ⟨hz, v, hv, hv⟩
      split
      · split
        next hit =>
          apply to_bottom b hp
          rintro ρ sorted ⟨_, _, z, l, r⟩
          exact hostEmpty_sound b sep sorted (Bool.and_eq_true_iff.mp hit).2 z r l
        · exact regular _ _ hp
      · simpa using regular _ _ hp
  | _ => exact regular _ _ hp

end

variable {recur : List Pat → Pat → Pat}

open Builtin.Collections.Meet (Joint)

theorem memberships (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {s : KSort} {p : Pat} (hp : Checked ctx.sig [] s p)
    {z : M.Val} (hz : M.denotes ρ p z) : Joint M ρ (ctx.memberships p) := by
  intro g hg
  unfold Context.memberships at hg
  split at hg
  next a l r =>
    have eq : a = s := Option.some.inj hp.1
    subst a
    rcases List.mem_append.mp hg with left | right
    · exact memberships b sorted hp.binary.1 hz.1 g left
    · exact memberships b sorted hp.binary.2 hz.2 g right
  next a t q p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    obtain rfl := List.mem_singleton.mp hg
    obtain ⟨_,v,l,r⟩ := hz
    have rep : Replaces ctx.sig M a q (ctx.castView p q) := by
      unfold Context.castView
      dsimp only
      split
      · exact .refl hp.compare.1
      · exact (through b _).bottomUp _ _ hp.compare.1
    exact ⟨v, r, (congrFun (rep.meaning ρ sorted) v).mp l⟩
  · contradiction
termination_by p

/-- An exclusion can use the solver only in its exhaustive direction.
    Every valuation satisfying the memberships has to falsify the guard. -/
theorem denyCase (b : Basis ctx M) (sep : Separates ctx M)
    (safe : ∀ ds, ReadyValues ctx ds → Preserves ctx.sig M (recur ds)) {p : Pat}
    (hp : Checked ctx.sig [] s p) (hit : ctx.denyCase recur cap p = some t) :
    Replaces ctx.sig M s p (.bot t) := by
  unfold Context.denyCase at hit
  split at hit
  next a cond rest =>
    split at hit
    next ok =>
      cases hit
      have eq : t = s := Option.some.inj hp.1
      subst t
      unfold Context.excluded at ok
      split at ok
      · contradiction
      obtain ⟨checks,found⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨_,checks⟩ := Bool.and_eq_true_iff.mp checks
      cases sol : ctx.solve 512 [] (ctx.relevant cond rest) with
      | none => simp [sol] at found
      | some outs =>
        rw [sol,Option.any_some,List.all_eq_true] at found
        have opened : ∀ g ∈ ctx.relevant cond rest, Match.Open ctx g := by
          intro g hg
          have ok := List.all_eq_true.mp checks g hg
          simp only [Context.goalOK, Bool.and_eq_true, beq_iff_eq] at ok
          exact ⟨⟨ok.1.1.1.1, ok.1.1.1.2⟩, ⟨ok.1.1.2, ok.1.2⟩, ok.2⟩
        have all := Match.solve b sep b.injective 512 [] _ _ (.empty ctx) opened sol
        apply to_bottom b hp
        rintro ρ sorted ⟨z, hc, hr⟩
        obtain ⟨env,mem,fit⟩ := all.force ρ sorted (.nil ρ)
          (fun g hg => memberships b sorted hp.binary.2 hr g (List.mem_filter.mp hg).1)
        have stuck := (Bool.and_eq_true_iff.mp (found env mem)).2
        have checked := TypedTerms.substitute (all.ok env mem).typed hp.binary.1
        have ready : ReadyValues ctx (cond.freeVars.filterMap (fun x => env.lookup x)) := by
          intro v hv
          obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp hv
          obtain ⟨_,one,closed⟩ := (all.ok env mem).checked x v hx
          exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closed,one⟩,
            ((all.ok env mem).typed x v hx).2⟩
        have rep := safe _ ready _ _ checked
        have eq := fit.assigned.denotes (P1.binderKinds_of_nodes hp.binary.1.2)
        have h := (congrFun (eq.symm.trans (rep.meaning ρ sorted)) z).mp hc
        exact bot_empty stuck z h
    · contradiction
  · contradiction

/-- Evaluating the condition alone replaces the conditional. -/
theorem branchTested {f : Pat → Pat} (safe : Preserves ctx.sig M f) {g : Head} {a l r : Pat}
    (hp : Checked ctx.sig [] s (.app g [a,l,r])) :
    Replaces ctx.sig M s (.app g [a,l,r]) (.app g [f a,l,r]) := by
  obtain ⟨ts, profile, sorts, types, children⟩ := P1.checked_app hp.2 hp.1
  cases ts with
  | nil => first | contradiction | simp [P1.argumentsOK] at types
  | cons t ts =>
    obtain ⟨head,rest⟩ := P1.checked_args_cons types
    have first := safe t a ⟨head, children _ (.head _)⟩
    have tail : ReplacedArgs ctx.sig M ts [l,r] [l,r] :=
      ⟨rest,fun _ mem => children _ (.tail _ mem),fun _ h => h,fun _ _ => rfl⟩
    exact (ReplacedArgs.cons first tail).app g profile sorts

theorem chooseBranch (b : Basis ctx M) (sep : Separates ctx M)
    {f : Pat → Pat} (safe : Preserves ctx.sig M f) {p : Pat}
    (hp : Checked ctx.sig [] s p) (hit : ctx.chooseBranch f p = .selected q) :
    Replaces ctx.sig M s p q := by
  unfold Context.chooseBranch at hit
  split at hit
  next h a l r =>
    split at hit
    next =>
      dsimp only at hit
      split at hit
      · contradiction
      next =>
        cases hit
        have rep := branchTested safe hp
        exact rep.trans (simplifyRoot b sep _ _ rep.checked)
    · contradiction
  · contradiction

/-- A residual conditional differs from the written one in its condition only. -/
theorem residualBranch {f : Pat → Pat} (safe : Preserves ctx.sig M f) {p : Pat}
    (hp : Checked ctx.sig [] s p) (hit : ctx.chooseBranch f p = .residual q) :
    Replaces ctx.sig M s p q := by
  unfold Context.chooseBranch at hit
  split at hit
  next h a l r =>
    split at hit
    next =>
      dsimp only at hit
      split at hit
      next =>
        cases hit
        exact branchTested safe hp
      · contradiction
    · contradiction
  · contradiction

theorem groundBranch (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    {f : Context.GroundFn} {ds : Context.GroundFrame}
    (safe : ∀ parent ds, ReadyValues ctx ds.values → Preserves ctx.sig M (f parent ds))
    (ready : ReadyValues ctx ds.values) (d : Bool) (parent : Option Head) {p : Pat}
    (hp : Checked ctx.sig [] s p) (attempt : Context.BranchAttempt)
    (hit : ctx.chooseBranch (f none ds) p = attempt) :
    Replaces ctx.sig M s p (ctx.groundBranch cap f d parent ds p attempt) := by
  cases attempt with
  | selected q =>
    have rep := chooseBranch b sep (safe none ds ready) hp hit
    exact rep.trans (safe none ds ready _ _ rep.checked)
  | residual q =>
    have rep := residualBranch (safe none ds ready) hp hit
    rw [Context.groundBranch]
    split
    · exact rep
    · exact rep.trans (groundRoot b sep eqs ready (safe none) cap _ _ rep.checked)
  | ordinary =>
    have sub := descend (ctx := ctx) (safe (ctx.spineHead p) ds ready) _ _ hp
    rw [Context.groundBranch]
    dsimp only
    split
    · exact sub
    · exact sub.trans (groundRoot b sep eqs ready (safe none) cap _ _ sub.checked)

theorem GroundPass.sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    {n : Nat} {f : Context.GroundFn} (pass : GroundPass ctx cap n f)
    (parent : Option Head) (ds : Context.GroundFrame) (ready : ReadyValues ctx ds.values) :
    Preserves ctx.sig M (f parent ds) := by
  induction pass generalizing parent ds with
  | zero => exact fun _ _ hp => .refl hp
  | step prev step ih =>
    intro s p hp
    rcases step parent ds p with same | ⟨d, eq⟩
    · rw [same]; exact .refl hp
    rw [eq, Context.groundStep]
    split
    · exact .refl hp
    split
    next _ hit =>
      refine denyCase b sep (fun vs rv => ih none {ds with values := vs ++ ds.values} ?_) hp hit
      exact fun p h => (List.mem_append.mp h).elim (rv p) (ready p)
    exact groundBranch b sep eqs ih ready d parent hp _ rfl

theorem groundEval (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (cap n : Nat) (parent : Option Head) (ds : Context.GroundFrame) (ready : ReadyValues ctx ds.values) :
    Preserves ctx.sig M (ctx.groundEval cap n parent ds) := by
  apply GroundPass.sound b sep eqs (n := n) (cap := cap) _ parent ds ready
  induction n with
  | zero => exact .zero
  | succ n ih => exact .step ih (fun _ _ _ => .inr ⟨false, rfl⟩)

theorem groundRounds (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (cap depth rounds : Nat) : Preserves ctx.sig M (ctx.groundRounds cap depth rounds) := by
  induction rounds with
  | zero => exact fun _ _ hp => .refl hp
  | succ n ih =>
    intro s p hp
    rw [Context.groundRounds]
    dsimp only
    split
    · exact .refl hp
    · have rep := groundEval b sep eqs cap depth none {} (by simp [ReadyValues]) _ _ hp
      exact rep.trans (ih _ _ rep.checked)

theorem groundEvalM_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (cap n : Nat) (parent : Option Head) (ds : Context.GroundFrame) (ready : ReadyValues ctx ds.values)
    {a a' : Context.GroundAllowance} {s : KSort} {p q : Pat}
    (hp : Checked ctx.sig [] s p) (h : Returns (ctx.groundEvalM cap n parent ds p) a q a') :
    Replaces ctx.sig M s p q := by
  obtain ⟨_, pass, refines⟩ := groundEvalM_refines ctx cap n
  rw [((refines parent ds p).returns h).1]
  exact pass.sound b sep eqs parent ds ready _ _ hp

theorem groundRoundsM_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (cap depth rounds : Nat) {a a' : Context.GroundAllowance} {s : KSort} {p q : Pat}
    (hp : Checked ctx.sig [] s p)
    (h : Returns (ctx.groundRoundsM cap depth rounds p) a q a') :
    Replaces ctx.sig M s p q := by
  refine (groundRoundsM_refines (P := Replaces ctx.sig M s p) (.refl hp) ?_ h).1
  intro f pass r rep
  exact rep.trans (pass.sound b sep eqs none {} (by simp [ReadyValues]) _ _ rep.checked)

/-- Only a stable outcome carries a term. A conflict and an ended
    allowance each leave the pattern as written. -/
theorem groundOutcome (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    {s : KSort} {p q : Pat} (hp : Checked ctx.sig [] s p)
    (h : ctx.groundOutcome p = .stable q) :
    Replaces ctx.sig M s p q := by
  unfold Context.groundOutcome at h
  dsimp only at h
  split at h
  next _ _ ok =>
    cases h
    exact groundRoundsM_sound b sep eqs _ _ _ hp ok
  · contradiction
  · contradiction

theorem normalizeChecked (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    {s : KSort} {p q : Pat} (hp : Checked ctx.sig [] s p)
    (h : ctx.normalizeChecked p = some q) :
    Replaces ctx.sig M s p q := by
  unfold Context.normalizeChecked at h
  split at h
  · split at h
    · unfold Context.groundChecked at h
      dsimp only at h
      split at h
      next _ _ ok =>
        cases Option.some.inj h
        exact groundRoundsM_sound b sep eqs _ _ _ hp ok
      · contradiction
    · cases Option.some.inj h; exact .refl hp
  split at h
  · cases Option.some.inj h; exact .refl hp
  dsimp only at h
  split at h
  · cases Option.some.inj h; exact normalizeWith b sep eqs {} s p hp
  · cases h

theorem normalize (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M) :
    Preserves ctx.sig M ctx.normalize := by
  intro s p hp
  unfold Context.normalize
  cases h : ctx.normalizeChecked p with
  | none => exact .refl hp
  | some q => exact normalizeChecked b sep eqs hp h

end KoreLean.Exec.Normalize
