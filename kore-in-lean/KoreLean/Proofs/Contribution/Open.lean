import KoreLean.Proofs.Contribution.Revise

namespace KoreLean.Exec

open Bindings

variable {M : Model} {η μ : Valuation M}

mutual
  theorem matchOpen_extends (env : Bindings) (p q : Pat) (out : Bindings)
      (hit : matchOpen env p q = some out) : Extends out env := by
    cases p with
    | var x =>
      rw [matchOpen] at hit
      cases old : env.lookup x with
      | none =>
        rw [old] at hit
        have eq : (x, q) :: env = out := Option.some.inj hit
        subst out
        exact Extends.cons old q
      | some v =>
        rw [old] at hit
        change (if v == q then some env else none) = some out at hit
        split at hit
        · cases hit
          exact Extends.refl _
        · contradiction
    | app h ps =>
      cases q with
      | app g qs =>
        rw [matchOpen] at hit
        split at hit
        · exact matchOpenArgs_extends env ps qs out hit
        · contradiction
      | _ => simp [matchOpen] at hit
    | _ => simp [matchOpen] at hit

  theorem matchOpenArgs_extends (env : Bindings) (ps qs : List Pat) (out : Bindings)
      (hit : matchOpenArgs env ps qs = some out) : Extends out env := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact Extends.refl _
      | cons _ _ => simp [matchOpenArgs] at hit
    | cons p ps =>
      cases qs with
      | nil => simp [matchOpenArgs] at hit
      | cons q qs =>
        rw [matchOpenArgs] at hit
        cases first : matchOpen env p q with
        | none =>
          rw [first] at hit
          contradiction
        | some mid =>
          rw [first] at hit
          exact (matchOpenArgs_extends mid ps qs out hit).trans
            (matchOpen_extends env p q mid first)
end

mutual
  theorem matchOpen_sound (θ env : Bindings) (p q : Pat) (out : Bindings)
      (hit : matchOpen env p q = some out) (ext : Extends θ out)
      (good : ∀ x t, θ.lookup x = some t →
        x.isSet = false ∧ ∀ a, M.denotes η t a → a = μ.elem x) :
      ∀ z, M.denotes η q z → M.denotes μ p z := by
    cases p with
    | var x =>
      have found : out.lookup x = some q := by
        rw [matchOpen] at hit
        cases old : env.lookup x with
        | none =>
          rw [old] at hit
          have eq : (x, q) :: env = out := Option.some.inj hit
          subst out
          exact List.lookup_cons_self
        | some v =>
          rw [old] at hit
          change (if v == q then some env else none) = some out at hit
          split at hit
          next same =>
            have eq := eq_of_beq same
            subst v
            cases hit
            exact old
          · contradiction
      obtain ⟨elem, value⟩ := good x q (ext x q found)
      intro z hz
      have eq := value z hz
      simp only [Model.denotes, Model.denote, elem]
      exact eq
    | app h ps =>
      cases q with
      | app g qs =>
        rw [matchOpen] at hit
        split at hit
        next same =>
          have eq := eq_of_beq same
          subst g
          intro z hz
          rw [Model.denotes, Model.denote] at hz ⊢
          obtain ⟨xs, args, rel⟩ := hz
          exact ⟨xs, matchOpenArgs_sound θ env ps qs out hit ext good xs args, rel⟩
        · contradiction
      | _ => simp [matchOpen] at hit
    | _ => simp [matchOpen] at hit

  theorem matchOpenArgs_sound (θ env : Bindings) (ps qs : List Pat) (out : Bindings)
      (hit : matchOpenArgs env ps qs = some out) (ext : Extends θ out)
      (good : ∀ x t, θ.lookup x = some t →
        x.isSet = false ∧ ∀ a, M.denotes η t a → a = μ.elem x) :
      ∀ xs, M.denoteArgs KSort.var η qs xs → M.denoteArgs KSort.var μ ps xs := by
    cases ps with
    | nil =>
      cases qs with
      | nil => exact fun _ h => h
      | cons _ _ => simp [matchOpenArgs] at hit
    | cons p ps =>
      cases qs with
      | nil => simp [matchOpenArgs] at hit
      | cons q qs =>
        rw [matchOpenArgs] at hit
        cases first : matchOpen env p q with
        | none =>
          rw [first] at hit
          contradiction
        | some mid =>
          rw [first] at hit
          have later := matchOpenArgs_extends mid ps qs out hit
          intro xs args
          rw [Model.denoteArgs] at args ⊢
          obtain ⟨a, tail, eq, ha, ht⟩ := args
          exact ⟨a, tail, eq, matchOpen_sound θ env p q mid first (ext.trans later) good a ha,
            matchOpenArgs_sound θ mid ps qs out hit ext good tail ht⟩
end

mutual
  /-- A match of a left side built from injective symbols gives each
      variable a value of the term the source writes for it. -/
  theorem matchOpen_forces {ctx : Context} (b : Normalize.Basis ctx M)
      (inj : Match.Decomposes ctx M) {s : KSort} (env : Bindings) (p q : Pat) (out : Bindings)
      (hit : matchOpen env p q = some out) (stiff : ctx.rigid p = true)
      (hp : Guards.Checked ctx.sig [] s p) (hq : Guards.Checked ctx.sig [] s q)
      (hμ : μ.Sorted ctx.sig KSort.var) (hη : η.Sorted ctx.sig KSort.var)
      (z : M.Val) (left : M.denotes μ p z) (right : M.denotes η q z)
      (old : ∀ x t, env.lookup x = some t → x.isSet = false → M.denotes η t (μ.elem x)) :
      ∀ x t, out.lookup x = some t → x.isSet = false → M.denotes η t (μ.elem x) := by
    cases p with
    | var x =>
      rw [matchOpen] at hit
      cases seen : env.lookup x with
      | none =>
        rw [seen] at hit
        have eq : (x, q) :: env = out := Option.some.inj hit
        subst out
        intro y t found elem
        rw [List.lookup_cons] at found
        split at found
        next same =>
          have eq := eq_of_beq same
          subst y
          cases found
          simp only [Model.denotes, Model.denote, elem] at left
          rw [← left]
          exact right
        · exact old y t found elem
      | some v =>
        rw [seen] at hit
        change (if v == q then some env else none) = some out at hit
        split at hit
        · cases hit
          exact old
        · contradiction
    | app h ps =>
      cases q with
      | app g qs =>
        rw [matchOpen] at hit
        split at hit
        next same =>
          have eq := eq_of_beq same
          subst g
          obtain ⟨mono, parts⟩ := (Pat.every_app_iff _ h ps).mp stiff
          obtain ⟨ts, typed, pair⟩ := aligned hp hq
          rw [Model.denotes, Model.denote, Head.subst_id] at left right
          obtain ⟨xs, a, u⟩ := left
          obtain ⟨ys, c, v⟩ := right
          have eq := inj _ typed mono xs ys
            (b.model.args_of_every ps ts pair.first pair.left μ hμ xs a)
            (b.model.args_of_every qs ts pair.second pair.right η hη ys c) z u v
          subst ys
          exact matchOpenArgs_forces b inj env ps qs out hit parts pair hμ hη xs a c old
        · contradiction
      | _ => simp [matchOpen] at hit
    | _ => simp [matchOpen] at hit

  theorem matchOpenArgs_forces {ctx : Context} (b : Normalize.Basis ctx M)
      (inj : Match.Decomposes ctx M) {ts : List KSort} (env : Bindings) (ps qs : List Pat)
      (out : Bindings) (hit : matchOpenArgs env ps qs = some out)
      (stiff : ∀ p ∈ ps, ctx.rigid p = true) (pair : Aligned ctx.sig ts ps qs)
      (hμ : μ.Sorted ctx.sig KSort.var) (hη : η.Sorted ctx.sig KSort.var)
      (xs : List M.Val) (left : M.denoteArgs KSort.var μ ps xs)
      (right : M.denoteArgs KSort.var η qs xs)
      (old : ∀ x t, env.lookup x = some t → x.isSet = false → M.denotes η t (μ.elem x)) :
      ∀ x t, out.lookup x = some t → x.isSet = false → M.denotes η t (μ.elem x) := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact old
      | cons _ _ => simp [matchOpenArgs] at hit
    | cons p ps =>
      cases qs with
      | nil => simp [matchOpenArgs] at hit
      | cons q qs =>
        rw [matchOpenArgs] at hit
        cases first : matchOpen env p q with
        | none =>
          rw [first] at hit
          contradiction
        | some mid =>
          rw [first] at hit
          obtain ⟨t, rest, _, hp, hq, tail⟩ := pair.cons
          rw [Model.denoteArgs] at left right
          obtain ⟨a, as, rfl, ha, hs⟩ := left
          obtain ⟨c, cs, eq, hc, ht⟩ := right
          cases eq
          exact matchOpenArgs_forces b inj mid ps qs out hit
            (fun r h => stiff r (.tail _ h)) tail hμ hη as hs ht
            (matchOpen_forces b inj env p q mid first (stiff p (.head _)) hp hq hμ hη a ha hc old)
end

theorem lookup_mem {θ : Bindings} {x : Var} {t : Pat} (h : θ.lookup x = some t) :
    (x, t) ∈ θ := by
  induction θ with
  | nil => contradiction
  | cons b rest ih =>
    obtain ⟨y, v⟩ := b
    by_cases eq : x = y
    · subst y
      rw [List.lookup_cons_self] at h
      cases h
      exact .head _
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr eq] at h
      exact .tail _ (ih h)

def Valuation.mix (F : List Var) (η ν : Valuation M) : Valuation M :=
  ⟨fun x => if x ∈ F then η.elem x else ν.elem x,
    fun x => if x ∈ F then η.sets x else ν.sets x⟩

variable {F : List Var} {ν : Valuation M} {sig : Signature} {σ : SortEnv}

theorem mix_sorted (hη : η.Sorted sig σ) (hν : ν.Sorted sig σ) :
    (Valuation.mix F η ν).Sorted sig σ := by
  intro x hx
  by_cases h : x ∈ F
  · simpa [Valuation.mix, h] using hη x hx
  · simpa [Valuation.mix, h] using hν x hx

theorem mix_inside {p : Pat} (kind : p.binderKinds = true) (inc : ∀ x ∈ p.freeVars, x ∈ F) :
    M.denotes (Valuation.mix F η ν) p = M.denotes η p := by
  apply Model.coincidence KSort.var _ _ p kind
  intro x hx
  have mem := inc x hx
  simp [Valuation.SameAt, Valuation.mix, mem]

theorem mix_outside {p : Pat} (kind : p.binderKinds = true) (out : ∀ x ∈ p.freeVars, x ∉ F) :
    M.denotes (Valuation.mix F η ν) p = M.denotes ν p := by
  apply Model.coincidence KSort.var _ _ p kind
  intro x hx
  have miss := out x hx
  simp [Valuation.SameAt, Valuation.mix, miss]

namespace Contribution

open Guards Normalize

variable {ctx : Context} {s : KSort} {lhs view : Pat}

theorem openInstance_spec (b : Basis ctx M) (sorted : η.Sorted ctx.sig KSort.var)
    (hit : ctx.openInstance lhs view = true) :
    ∀ z, M.denotes η view z →
      ∃ μ : Valuation M, μ.Sorted ctx.sig KSort.var ∧ M.denotes μ lhs z := by
  classical
  unfold Context.openInstance at hit
  cases found : matchOpen [] lhs view with
  | none => simp [found] at hit
  | some θ =>
    simp only [found] at hit
    have each : ∀ x t, θ.lookup x = some t →
        x.isSet = false ∧ ctx.atMostOne t = true ∧ Checked ctx.sig [] x.ty t := by
      intro x t h
      have ok := List.all_eq_true.mp hit (x, t) (lookup_mem h)
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
      exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩
    let val : Var → M.Val := fun x =>
      match θ.lookup x with
      | some t => if h : ∃ a, M.denotes η t a then Classical.choose h else η.elem x
      | none => η.elem x
    have chosen : ∀ x t, θ.lookup x = some t → ∀ alive : ∃ a, M.denotes η t a,
        val x = Classical.choose alive := by
      intro x t h alive
      simp only [val, h, alive, ↓reduceDIte]
    have good : ∀ x t, θ.lookup x = some t →
        x.isSet = false ∧ ∀ a, M.denotes η t a → a = (⟨val, η.sets⟩ : Valuation M).elem x := by
      intro x t h
      obtain ⟨elem, one, typed⟩ := each x t h
      refine ⟨elem, fun a ha => ?_⟩
      have alive : ∃ a, M.denotes η t a := ⟨a, ha⟩
      change a = val x
      rw [chosen x t h alive]
      exact b.atMostOne sorted typed one a _ ha (Classical.choose_spec alive)
    refine fun z hz => ⟨⟨val, η.sets⟩, ?_,
      matchOpen_sound θ [] lhs view θ found (Extends.refl _) good z hz⟩
    intro x hx
    have old := sorted x hx
    refine ⟨?_, old.2⟩
    change M.carrier (x.ty.subst KSort.var) (val x)
    cases h : θ.lookup x with
    | none =>
      have eq : val x = η.elem x := by simp only [val, h]
      rw [eq]
      exact old.1
    | some t =>
      by_cases alive : ∃ a, M.denotes η t a
      · rw [chosen x t h alive]
        exact (b.sorted sorted (each x t h).2.2).inside _ (Classical.choose_spec alive)
      · have eq : val x = η.elem x := by simp only [val, h, alive, ↓reduceDIte]
        rw [eq]
        exact old.1

variable {w : Frame} {η : Valuation w.M} {p src : Pat} {r : Schemas.Instance} {c : Contribution}

theorem Base.meets (d : Base ctx w η p src r)
    (apart : r.freeVars.any src.freeVars.contains = false) {z : w.M.Val}
    (hz : w.M.denotes η src z) (applies : Sweep.AppliesAt w r.Fits r.sort r.source z) :
    ∃ ν : Valuation w.M, ν.Sorted ctx.sig KSort.var ∧ w.M.denotes ν src z ∧
      w.M.denotes ν r.lhs z ∧ Allows w ν r.blocker := by
  obtain ⟨ν, hν, left, blocks⟩ := d.applies.mp applies
  have out : ∀ x ∈ r.freeVars, x ∉ src.freeVars := fun x hx mem =>
    List.any_eq_false.mp apart x hx (List.contains_iff_mem.mpr mem)
  have srcEq := mix_inside (η := η) (ν := ν) (F := src.freeVars)
    (P1.binderKinds_of_nodes d.scope.2) (fun _ h => h)
  have lhsEq := mix_outside (η := η) (ν := ν) (F := src.freeVars)
    (P1.binderKinds_of_nodes d.left.2)
    (fun x hx => out x (List.mem_append_left _ (List.mem_append_left _ hx)))
  have preEq := mix_outside (η := η) (ν := ν) (F := src.freeVars)
    (P1.binderKinds_of_nodes d.pre.2) (fun x hx => out x (List.mem_append_right _ hx))
  refine ⟨Valuation.mix src.freeVars η ν, mix_sorted d.sorted hν, ?_, ?_, ?_⟩
  · rw [srcEq]
    exact hz
  · rw [lhsEq]
    exact left
  · unfold Allows
    rw [preEq]
    exact blocks

theorem Base.opened (d : Base ctx w η p src r) (guards : Context.GuardSound ctx w.M)
    (hit : ctx.openContribution src r = some c) :
    Sweep.Share w r.sort η p r.source r.Fits c := by
  have normal := d.norm _ _ d.left
  have view := d.viewOf (ctx.normalize r.lhs) d.scope
  simp only [Context.openContribution] at hit
  split at hit
  · contradiction
  next clash =>
    have apart : r.freeVars.any src.freeVars.contains = false := by simpa using clash
    split at hit
    next skip =>
      cases hit
      apply d.empty
      intro z hz app
      obtain ⟨ν, hν, here, left, _⟩ := d.meets apart hz app
      rw [normal.meaning ν hν] at left
      simp only [Bool.or_eq_true] at skip
      rcases skip with ((dead | sep) | sep) | denied
      · exact bot_empty dead z here
      · rw [view.meaning ν hν] at here
        exact d.sep _ _ _ normal.checked view.checked ν hν sep z left here
      · rw [view.meaning ν hν] at here
        have parts := split_spec _ normal.checked
        exact d.sep _ _ _ view.checked parts.base ν hν sep z here
          ((parts.meaning _ _ ν z).mp left).1
      · exact guards _ denied ν hν z left
    next =>
      cases gate : ctx.blocker r.sort (ctx.normalize r.blocker) with
      | error err => simp [gate] at hit
      | ok g =>
        simp only [gate] at hit
        have normPre := d.norm _ _ d.pre
        have normRhs := d.norm _ _ d.right
        obtain ⟨guardPart, guardMeaning⟩ := d.blocker normPre.checked gate
        have hd : Part ctx.sig r.sort (vars r) (ctx.normalize r.lhs) :=
          widen (Part.self normal.checked)
            (fun x h => List.mem_append_left _ (List.mem_append_left _ (normal.support x h)))
        have hg : Part ctx.sig r.sort (vars r) g :=
          widen guardPart (fun x h => List.mem_append_right _ (normPre.support x h))
        have pa := Part.both ctx d.ty hd hg
        have exactAt : ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var → ∀ z,
            w.M.denotes η src z →
            (w.M.denotes ρ (ctx.both r.sort (ctx.normalize r.lhs) g) z ↔
              w.M.denotes ρ r.lhs z ∧ Allows w ρ r.blocker) := by
          intro ρ hρ z hz
          rw [both_meaning d.basis d.sep hρ hd.checked hg.checked z, guardMeaning ρ hρ z hz,
            ← normal.meaning ρ hρ]
          unfold Allows
          rw [normPre.meaning ρ hρ]
        have guard : ∀ z, w.M.denotes η src z →
            (w.M.denotes η (close r.sort (ctx.both r.sort (ctx.normalize r.lhs) g)) z ↔
              Sweep.AppliesAt w r.Fits r.sort r.source z) := by
          intro z hz
          rw [closed_iff d.sorted pa d.elems, d.applies]
          exact exists_congr fun ν => and_congr_right fun hν => exactAt ν hν z hz
        have image : ∀ y, Sweep.ImageAt w r.Fits r.sort (w.M.denotes η p) r.source y ↔
            ∃ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var ∧ w.M.denotes ρ r.rhs y ∧
              ∃ x, w.M.denotes η src x ∧ w.M.denotes ρ r.lhs x ∧ Allows w ρ r.blocker := by
          intro y
          constructor
          · rintro ⟨x, σ, ν, rem, _, fits, matched, rhs⟩
            have pre := beforeEnsures_includes r.source.post σ ν r.source.rhs y rhs
            obtain ⟨μ, hμ, left, obs⟩ := d.unpack fits matched
            exact ⟨μ, hμ, obs.rhs y rhs, x, (d.rem x).mpr rem, left,
              .inr ⟨y, obs.blocker y pre⟩⟩
          · rintro ⟨ρ, hρ, rhs, x, hx, left, blocks⟩
            obtain ⟨μ, matched, obs⟩ := d.toMatch hρ left
            unfold Allows at blocks
            rw [← obs.blocker] at blocks
            rw [← obs.rhs] at rhs
            exact ⟨x, _, μ, (d.rem x).mp hx, ⟨_, μ, r.fits_env, matched, blocks⟩, r.fits_env,
              matched, rhs⟩
        split at hit
        next dead =>
          cases hit
          apply d.empty
          intro z hz app
          obtain ⟨ν, hν, here, left, blocks⟩ := d.meets apart hz app
          exact bot_empty dead z ((both_meaning d.basis d.sep hν d.scope pa.checked z).mpr
            ⟨here, (exactAt ν hν z hz).mpr ⟨left, blocks⟩⟩)
        next =>
          have unique : ctx.atMostOne (ctx.normalize r.rhs) = true → ∀ x σ ν,
              w.M.denotes η p x → w.Enabled r.sort r.source x →
              r.Fits σ → w.MatchAt r.sort r.source σ ν x →
              AtMostOne (w.M.denote σ ν r.source.rhs) := by
            intro one x σ ν _ _ fits matched
            obtain ⟨μ, hμ, _, obs⟩ := d.unpack fits matched
            have single := d.basis.atMostOne hμ normRhs.checked one
            rw [← normRhs.meaning μ hμ] at single
            exact fun y z hy hz => single y z (obs.rhs y hy) (obs.rhs z hz)
          obtain ⟨state, _, meaning⟩ := peel_spec d.sorts src d.scope
          have seen := d.viewOf (ctx.normalize r.lhs) state
          have every : isTop g = true →
              ctx.openInstance (ctx.normalize r.lhs)
                (ctx.matchView (ctx.normalize r.lhs) (peel src).1) = true →
              ∀ z, w.M.denotes η src z →
                w.M.denotes η (close r.sort (ctx.both r.sort (ctx.normalize r.lhs) g)) z := by
            intro full found z hz
            have inside := (d.basis.sorted d.sorted d.scope).inside z hz
            have at_ := ((meaning z).mp hz).1
            rw [seen.meaning η d.sorted] at at_
            obtain ⟨μ, hμ, holds⟩ := openInstance_spec d.basis d.sorted found z at_
            exact (closed_iff d.sorted pa d.elems z).mpr ⟨μ, hμ,
              (both_meaning d.basis d.sep hμ hd.checked hg.checked z).mpr
                ⟨holds, top_full (d.basis.sorted hμ hg.checked) full inside⟩⟩
          split at hit
          next =>
            unfold Context.openSuccessor at hit
            dsimp only at hit
            cases found : matchOpen [] (ctx.normalize r.lhs)
                (ctx.matchView (ctx.normalize r.lhs) (peel src).1) with
            | none => simp [found] at hit
            | some θ =>
              simp only [found] at hit
              split at hit
              next good =>
                cases hit
                simp only [Bool.and_eq_true] at good
                obtain ⟨⟨⟨⟨⟨full, inst⟩, stiff⟩, plain⟩, one⟩, bound⟩ := good
                have each : ∀ x t, θ.lookup x = some t →
                    x.isSet = false ∧ ctx.atMostOne t = true ∧ Checked ctx.sig [] x.ty t := by
                  intro x t h
                  have listed := inst
                  unfold Context.openInstance at listed
                  simp only [found] at listed
                  have ok := List.all_eq_true.mp listed (x, t) (lookup_mem h)
                  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
                  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩
                have fixedR : ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var → ∀ x,
                    w.M.denotes η src x → w.M.denotes ρ r.lhs x →
                    w.M.denotes ρ r.rhs = w.M.denotes η
                      ((ctx.normalize r.rhs).subst KSort.var fun v => θ.lookup v) := by
                  intro ρ hρ x hx left
                  have at_ := ((meaning x).mp hx).1
                  rw [seen.meaning η d.sorted] at at_
                  rw [normal.meaning ρ hρ] at left
                  have forces := matchOpen_forces d.basis d.inj [] _ _ θ found stiff
                    normal.checked seen.checked hρ d.sorted x left at_
                    (fun _ _ h => by simp at h)
                  rw [normRhs.meaning ρ hρ]
                  refine (denote_plug _ _ plain fun v hv => ?_).symm
                  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp bound v hv)
                  obtain ⟨elem, single, typed⟩ := each v t ht
                  refine ⟨t, ht, funext fun a => propext ?_⟩
                  simp only [Model.denote, elem]
                  constructor
                  · exact fun ha => d.basis.atMostOne d.sorted typed single a _ ha
                      (forces v t ht elem)
                  · rintro rfl
                    exact forces v t ht elem
                obtain ⟨target, alive⟩ := d.consumed (TypedTerms.substitute
                  (fun x t h => (each x t h).2.2) normRhs.checked)
                refine ⟨?_, ?_, ?_, ?_, unique one⟩
                · rw [d.sig]
                  exact d.scope
                · rw [d.sig]
                  exact target
                · intro z rem
                  have hz := (d.rem z).mpr rem
                  exact ⟨fun _ => (guard z hz).mp (every full inst z hz), fun _ => hz⟩
                · intro y
                  rw [image y, alive y]
                  constructor
                  · rintro ⟨hy, x, hx⟩
                    obtain ⟨ρ, hρ, at_⟩ := (closed_iff d.sorted pa d.elems x).mp
                      (every full inst x hx)
                    obtain ⟨left, blocks⟩ := (exactAt ρ hρ x hx).mp at_
                    exact ⟨ρ, hρ, by rw [fixedR ρ hρ x hx left]; exact hy, x, hx, left, blocks⟩
                  · rintro ⟨ρ, hρ, rhs, x, hx, left, _⟩
                    rw [fixedR ρ hρ x hx left] at rhs
                    exact ⟨rhs, x, hx⟩
              · contradiction
          next fine =>
            have ok : (ctx.normalize r.rhs).closed = true ∧
                ctx.atMostOne (ctx.normalize r.rhs) = true := by simpa using fine
            have fixedR : ∀ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var →
                w.M.denotes μ r.rhs = w.M.denotes η (ctx.normalize r.rhs) := fun μ hμ =>
              (normRhs.meaning μ hμ).trans (Model.denote_closed KSort.var μ η
                (P1.binderKinds_of_nodes normRhs.checked.2) ok.1)
            have whole : ∀ y, Sweep.ImageAt w r.Fits r.sort (w.M.denotes η p) r.source y ↔
                w.M.denotes η (ctx.normalize r.rhs) y ∧ ∃ x, w.M.denotes η src x ∧
                  w.M.denotes η (close r.sort (ctx.both r.sort (ctx.normalize r.lhs) g)) x := by
              intro y
              rw [image y]
              constructor
              · rintro ⟨ρ, hρ, rhs, x, hx, left, blocks⟩
                rw [fixedR ρ hρ] at rhs
                exact ⟨rhs, x, hx, (closed_iff d.sorted pa d.elems x).mpr
                  ⟨ρ, hρ, (exactAt ρ hρ x hx).mpr ⟨left, blocks⟩⟩⟩
              · rintro ⟨hy, x, hx, held⟩
                obtain ⟨ρ, hρ, at_⟩ := (closed_iff d.sorted pa d.elems x).mp held
                obtain ⟨left, blocks⟩ := (exactAt ρ hρ x hx).mp at_
                exact ⟨ρ, hρ, by rw [fixedR ρ hρ]; exact hy, x, hx, left, blocks⟩
            have unique := unique ok.2
            have bound := close_domain d.ty pa d.elems
            split at hit
            next inst =>
              cases hit
              obtain ⟨full, found⟩ := Bool.and_eq_true_iff.mp inst
              have every := every full found
              obtain ⟨target, alive⟩ := d.consumed normRhs.checked
              refine ⟨?_, ?_, ?_, ?_, unique⟩
              · rw [d.sig]
                exact d.scope
              · rw [d.sig]
                exact target
              · intro z rem
                have hz := (d.rem z).mpr rem
                exact ⟨fun _ => (guard z hz).mp (every z hz), fun _ => hz⟩
              · intro y
                rw [whole y, alive y]
                exact ⟨fun ⟨hy, x, hx⟩ => ⟨hy, x, hx, every x hx⟩,
                  fun ⟨hy, x, hx, _⟩ => ⟨hy, x, hx⟩⟩
            next =>
              cases hit
              unfold Context.openImage
              dsimp only
              split
              next carry =>
                have one := (Bool.and_eq_true_iff.mp carry).2
                obtain ⟨state, cuts, meaning⟩ := peel_spec d.sorts src d.scope
                obtain ⟨base, at_⟩ := reach_spec d.basis d.sep d.ty state normRhs.checked
                  bound.checked
                obtain ⟨part, carried⟩ := carried_spec d.basis d.sep d.ty state _ _ cuts base
                refine ⟨?_, ?_, fun z rem => guard z ((d.rem z).mpr rem), ?_, unique⟩
                · rw [d.sig]
                  exact bound.checked
                · rw [d.sig]
                  exact part
                · intro y
                  rw [whole y]
                  change w.M.denotes η (ctx.carried r.sort (peel src).1 (peel src).2 _) y ↔ _
                  rw [carried η d.sorted y, at_ η d.sorted y]
                  constructor
                  · rintro ⟨⟨hy, x, hx, held⟩, free⟩
                    exact ⟨hy, x, (d.cuts one x hx).mp free, held⟩
                  · rintro ⟨hy, x, hx, held⟩
                    have hs := ((meaning x).mp hx).1
                    exact ⟨⟨hy, x, hs, held⟩, (d.cuts one x hs).mpr hx⟩
              next =>
                obtain ⟨checked, at_⟩ := reach_spec d.basis d.sep d.ty d.scope normRhs.checked
                  bound.checked
                refine ⟨?_, ?_, fun z rem => guard z ((d.rem z).mpr rem), ?_, unique⟩
                · rw [d.sig]
                  exact bound.checked
                · rw [d.sig]
                  exact checked
                · intro y
                  rw [whole y]
                  exact at_ η d.sorted y

theorem Base.row (d : Base ctx w η p src r) (law : w.Lawful) (guards : Context.GuardSound ctx w.M)
    (hit : ctx.contributeRow src r = .ok c) : Sweep.Share w r.sort η p r.source r.Fits c := by
  have updated := d.revised law
  simp only [Context.contributeRow] at hit
  split at hit
  next closed =>
    have setup : Setup ctx w η p src (ctx.revise src r) := ⟨updated, List.isEmpty_iff.mp closed⟩
    have view := setup.comparisonView law
    simp only [Context.groundRow] at hit
    split at hit
    · contradiction
    next a found =>
      have share := view.contribution law guards found
      cases hit
      split
      next same =>
        refine ⟨by rw [d.sig]; exact d.scope, share.target, ?_, share.image, share.unique⟩
        intro z rem
        have guard := share.guard z rem
        rw [eq_of_beq same] at guard
        exact ((d.rem z).trans (view.rem z).symm).trans guard
      · exact share
  next =>
    cases found : ctx.openContribution src (ctx.revise src r) with
    | none => simp [found] at hit
    | some out =>
      simp only [found, Except.ok.injEq] at hit
      subst c
      exact updated.opened guards found

end Contribution
end KoreLean.Exec
