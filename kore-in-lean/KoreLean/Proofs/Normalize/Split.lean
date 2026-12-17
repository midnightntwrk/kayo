import KoreLean.Proofs.Match.Tree
import KoreLean.Proofs.Normalize.Witness
import KoreLean.Proofs.Closing

namespace KoreLean.Exec.Normalize

open Guards Context

variable {ctx : Context} {M : Model} {eqn : Equation} {h : Head}
  {s t : KSort} {ρ : Valuation M} {z : M.Val} {check : Pat → Pat}

def Justified (sig : Signature) (M : Model) (eqn : Equation) : Prop :=
  ∃ t s, eqn.ValidAt sig M t ∧ eqn.Bound ∧
    Checked sig [] s (.app eqn.head eqn.args) ∧ Checked sig [] s eqn.rhs ∧
    (∀ p, eqn.premise = some p → Checked sig [] t p)

theorem conjuncts_iff (p : Pat) :
    M.denotes ρ p z ↔ ∀ c ∈ EquationOrder.conjuncts p, M.denotes ρ c z := by
  induction p using EquationOrder.conjuncts.induct with
  | case1 t a b iha ihb =>
    rw [EquationOrder.conjuncts]
    change M.denotes ρ a z ∧ M.denotes ρ b z ↔ _
    rw [iha, ihb]
    constructor
    · rintro ⟨l, r⟩ c mem
      rcases List.mem_append.mp mem with inL | inR
      · exact l c inL
      · exact r c inR
    · intro all
      exact ⟨fun c hc => all c (List.mem_append_left _ hc),
        fun c hc => all c (List.mem_append_right _ hc)⟩
  | case2 p other =>
    rw [EquationOrder.conjuncts]
    · simp
    · exact other

theorem conjAll_iff (hz : M.carrier (s.subst KSort.var) z) (cs : List Pat) :
    M.denotes ρ (EquationOrder.conjAll s cs) z ↔ ∀ c ∈ cs, M.denotes ρ c z := by
  induction cs with
  | nil => exact ⟨fun _ _ mem => False.elim (List.not_mem_nil mem), fun _ => hz⟩
  | cons c cs ih =>
    cases cs with
    | nil => simp [EquationOrder.conjAll]
    | cons d ds =>
      change M.denotes ρ c z ∧ M.denotes ρ (EquationOrder.conjAll s (d :: ds)) z ↔ _
      rw [ih]
      simp

theorem disjAll_iff (ps : List Pat) :
    M.denotes ρ (disjAll s ps) z ↔ ∃ p ∈ ps, M.denotes ρ p z := by
  induction ps with
  | nil => exact ⟨fun no => False.elim no, fun ⟨_, mem, _⟩ => False.elim (List.not_mem_nil mem)⟩
  | cons p ps ih =>
    cases ps with
    | nil => simp [disjAll]
    | cons d ds =>
      change M.denotes ρ p z ∨ M.denotes ρ (disjAll s (d :: ds)) z ↔ _
      rw [ih]
      simp

/-- The known conditions as they read at one element. -/
def _root_.KoreLean.Exec.Context.Known.At (k : Known) (ρ : Valuation M) (z : M.Val) : Prop :=
  (∀ c ∈ k.yes, M.denotes ρ c z) ∧ ∀ c ∈ k.no, ¬ M.denotes ρ c z

theorem _root_.KoreLean.Exec.Context.Known.holds_sound {k : Known} (known : k.At ρ z) (hz : M.carrier (s.subst KSort.var) z)
    {c : Pat} (ok : k.holds s c = true) : M.denotes ρ c z := by
  unfold Known.holds at ok
  split at ok
  next u =>
    rw [eq_of_beq ok]
    exact hz
  next u p =>
    rcases Bool.or_eq_true_iff.mp ok with denied | listed
    · obtain ⟨sort, mem⟩ := Bool.and_eq_true_iff.mp denied
      rw [eq_of_beq sort]
      exact ⟨hz, known.2 p (List.contains_iff_mem.mp mem)⟩
    · exact known.1 _ (List.contains_iff_mem.mp listed)
  next => exact known.1 _ (List.contains_iff_mem.mp ok)

theorem _root_.KoreLean.Exec.Context.Known.deny_sound {k : Known} (known : k.At ρ z) (hz : M.carrier (s.subst KSort.var) z)
    {r : Pat} (fails : ¬ M.denotes ρ r z) : (k.deny s r).At ρ z := by
  unfold Known.deny
  split
  next u p =>
    split
    next sort =>
      refine ⟨fun c mem => ?_, known.2⟩
      rcases List.mem_cons.mp mem with rfl | old
      · apply Classical.byContradiction
        intro no
        rw [eq_of_beq sort] at fails
        exact fails ⟨hz, no⟩
      · exact known.1 c old
    next =>
      refine ⟨known.1, fun c mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | old
      · exact fails
      · exact known.2 c old
  next =>
    refine ⟨known.1, fun c mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | old
    · exact fails
    · exact known.2 c old

theorem kept_iff {k : Known} (known : k.At ρ z) (hz : M.carrier (s.subst KSort.var) z)
    (q : Pat) :
    M.denotes ρ (EquationOrder.conjAll s ((EquationOrder.conjuncts q).filter (!k.holds s ·))) z ↔
      M.denotes ρ q z := by
  rw [conjAll_iff hz, conjuncts_iff q]
  constructor
  · intro kept c mem
    cases held : k.holds s c with
    | true => exact Known.holds_sound known hz held
    | false => exact kept c (List.mem_filter.mpr ⟨mem, by rw [held]; rfl⟩)
  · intro all c mem
    exact all c (List.mem_filter.mp mem).1

theorem discharge_holds {k : Known} (known : k.At ρ z) (hz : M.carrier (s.subst KSort.var) z)
    {q : Pat} (out : discharge s k q = .holds) : M.denotes ρ q z := by
  unfold discharge at out
  dsimp only at out
  split at out
  · cases out
  · split at out
    next empty =>
      rw [← kept_iff known hz q, List.isEmpty_iff.mp empty]
      exact hz
    · split at out <;> cases out

theorem discharge_left {k : Known} (known : k.At ρ z) (hz : M.carrier (s.subst KSort.var) z)
    {q r : Pat} (out : discharge s k q = .left r) : M.denotes ρ r z ↔ M.denotes ρ q z := by
  unfold discharge at out
  dsimp only at out
  split at out
  · cases out
  · split at out
    · cases out
    · split at out
      · cases out
      · cases out
        exact kept_iff known hz q

mutual
  theorem standsIn_alive {q : Pat} {ρ : Valuation M} (p : Pat)
      (ok : Context.standsIn q p = true) (live : Inhabits (M.denotes ρ p)) :
      Inhabits (M.denotes ρ q) := by
    unfold Context.standsIn at ok
    split at ok
    next h ps =>
      rcases Bool.or_eq_true_iff.mp ok with same | arg
      · rw [← eq_of_beq same]
        exact live
      · obtain ⟨z, hz⟩ := live
        rw [Model.denotes, Model.denote] at hz
        obtain ⟨vs, inputs, _⟩ := hz
        exact standsInArgs_alive ps arg inputs
    next =>
      rw [← eq_of_beq ok]
      exact live

  theorem standsInArgs_alive {q : Pat} {ρ : Valuation M} (ps : List Pat)
      {vs : List M.Val} (ok : Context.standsInArgs q ps = true)
      (live : M.denoteArgs KSort.var ρ ps vs) : Inhabits (M.denotes ρ q) := by
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [Model.denoteArgs] at live
      obtain ⟨v, tail, _, hv, rest⟩ := live
      rw [Context.standsInArgs, Bool.or_eq_true] at ok
      exact ok.elim (fun h => standsIn_alive p h ⟨v, hv⟩)
        (fun h => standsInArgs_alive ps h rest)
end

/-- A predicate read at another sort holds there wherever it holds at
    its own. -/
theorem resort_iff {a : KSort} {y : M.Val} (hz : M.carrier (s.subst KSort.var) z)
    (hy : M.carrier (a.subst KSort.var) y) :
    ∀ q : Pat, Checked ctx.sig [] a q → resortable q = true →
      (M.denotes ρ (resort s q) z ↔ M.denotes ρ q y)
  | .top t, hq, _ => by
    have eq : t = a := Option.some.inj hq.1
    subst t
    exact ⟨fun _ => hy, fun _ => hz⟩
  | .bot _, _, _ => Iff.rfl
  | .test o u t p, hq, _ => by
    have eq : t = a := Option.some.inj hq.1
    subst t
    exact ⟨fun ⟨_, holds⟩ => ⟨hy, holds⟩, fun ⟨_, holds⟩ => ⟨hz, holds⟩⟩
  | .cmp o u t p q, hq, _ => by
    have eq : t = a := Option.some.inj hq.1
    subst t
    exact ⟨fun ⟨_, holds⟩ => ⟨hy, holds⟩, fun ⟨_, holds⟩ => ⟨hz, holds⟩⟩
  | .un .neg t p, hq, ok => by
    have eq : t = a := Option.some.inj hq.1
    subst t
    have inner := resort_iff hz hy p hq.unary ok
    exact ⟨fun ⟨_, no⟩ => ⟨hy, fun yes => no (inner.mpr yes)⟩,
      fun ⟨_, no⟩ => ⟨hz, fun yes => no (inner.mp yes)⟩⟩
  | .bin .conj t p q, hq, ok => by
    have eq : t = a := Option.some.inj hq.1
    subst t
    obtain ⟨hp, hq⟩ := hq.binary
    obtain ⟨okp, okq⟩ := Bool.and_eq_true_iff.mp ok
    have left := resort_iff hz hy p hp okp
    have right := resort_iff hz hy q hq okq
    exact ⟨fun ⟨x, w⟩ => ⟨left.mp x, right.mp w⟩, fun ⟨x, w⟩ => ⟨left.mpr x, right.mpr w⟩⟩
  | .un .next _ _, _, ok | .bin .disj _ _ _, _, ok | .bin .imp _ _ _, _, ok
  | .bin .iff _ _ _, _, ok | .bin .rewrites _ _ _, _, ok | .var _, _, ok | .lit _, _, ok
  | .app _ _, _, ok | .bind _ _ _ _, _, ok | .dv _ _, _, ok => by simp [resortable] at ok

theorem meet_spec {c : Pat} {u a : KSort} {p v : Pat} (found : termMeet? c = some (u,a,p,v)) :
    ∃ t, c = .test .ceil u a (.bin .conj t p v) := by
  unfold termMeet? at found
  split at found
  · cases found
    exact ⟨_, rfl⟩
  · cases found

theorem firstMeet_spec {u a : KSort} {p v : Pat} :
    ∀ {cs rest : List Pat}, firstMeet cs = some (u,a,p,v,rest) →
      ∃ t, ∀ c, c ∈ cs ↔ c = .test .ceil u a (.bin .conj t p v) ∨ c ∈ rest
  | [], _, found => by cases found
  | c :: cs, rest, found => by
    rw [firstMeet] at found
    cases first : termMeet? c with
    | some hit =>
      obtain ⟨u', a', p', v'⟩ := hit
      rw [first] at found
      cases found
      obtain ⟨t, rfl⟩ := meet_spec first
      exact ⟨t, fun _ => List.mem_cons⟩
    | none =>
      rw [first] at found
      obtain ⟨⟨u', a', p', v', tail⟩, inner, eq⟩ := Option.map_eq_some_iff.mp found
      cases eq
      obtain ⟨t, mem⟩ := firstMeet_spec inner
      refine ⟨t, fun d => ?_⟩
      rw [List.mem_cons, List.mem_cons, mem d]
      exact ⟨fun h => h.elim (fun e => .inr (.inl e)) (fun h => h.elim .inl (fun m => .inr (.inr m))),
        fun h => h.elim (fun e => .inr (.inl e)) (fun h => h.elim .inl (fun m => .inr (.inr m)))⟩

theorem absorbed_holds {a : KSort} {p v c : Pat} {y : M.Val} (hit : absorbed p v c = true)
    (hc : Checked ctx.sig [] a c) (hy : M.carrier (a.subst KSort.var) y)
    (lp : Inhabits (M.denotes ρ p)) (lv : Inhabits (M.denotes ρ v)) : M.denotes ρ c y := by
  unfold absorbed at hit
  split at hit
  next k t q =>
    have eq : t = a := Option.some.inj hc.1
    subst t
    exact ⟨hy, (Bool.or_eq_true_iff.mp hit).elim (fun h => standsIn_alive p h lp)
      (fun h => standsIn_alive v h lv)⟩
  next => cases hit

/-- Some element meets every condition exactly where some element of the
    first meet's sort is in the meet beside the others. -/
theorem meetBase_iff (b : Basis ctx M) {a u : KSort} {φ ψ : Pat}
    (found : ctx.meetBase a φ = some (u,ψ)) (sorted : ρ.Sorted ctx.sig KSort.var) :
    Inhabits (M.denotes ρ φ) ↔ Inhabits (M.denotes ρ ψ) := by
  unfold Context.meetBase at found
  split at found
  next u' t p v rest first =>
    split at found
    next ok =>
      cases found
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Context.lawTyped] at ok
      obtain ⟨⟨⟨⟨ta, okA⟩, rp, np⟩, rv, nv⟩, others⟩ := ok
      subst ta
      obtain ⟨k, mem⟩ := firstMeet_spec first
      have hp : Checked ctx.sig [] u p := Checked.of_patternOK rp np
      have hv : Checked ctx.sig [] u v := Checked.of_patternOK rv nv
      have typed : ∀ c ∈ rest, Checked ctx.sig [] t c := fun c m =>
        Checked.of_patternOK (others c m).2.1 (others c m).2.2
      obtain ⟨y0, hy0⟩ := b.model.nonempty t okA
      have hy0 : M.carrier (t.subst KSort.var) y0 := by rw [KSort.subst_id]; exact hy0
      constructor
      · rintro ⟨y, hy⟩
        have all := (conjuncts_iff φ).mp hy
        obtain ⟨_, w, hpw, hvw⟩ := all _ ((mem _).mpr (.inl rfl))
        have hw := (b.sorted sorted hp).inside w hpw
        refine ⟨w, hpw, (conjAll_iff hw _).mpr fun c mc => ?_⟩
        rcases List.mem_cons.mp mc with rfl | mc
        · exact hvw
        · obtain ⟨d, md, rfl⟩ := List.mem_map.mp mc
          have dr := (List.mem_filter.mp md).1
          have dy := all d ((mem d).mpr (.inr dr))
          exact (resort_iff hw ((b.sorted sorted (typed d dr)).inside y dy) d (typed d dr)
            (others d dr).1).mpr dy
      · rintro ⟨w, hpw, more⟩
        have hw := (b.sorted sorted hp).inside w hpw
        have all := (conjAll_iff hw _).mp more
        have hvw := all v (.head _)
        refine ⟨y0, (conjuncts_iff φ).mpr fun c mc => ?_⟩
        rcases (mem c).mp mc with rfl | mr
        · exact ⟨hy0, w, hpw, hvw⟩
        · cases gone : absorbed p v c with
          | true => exact absorbed_holds gone (typed c mr) hy0 ⟨w, hpw⟩ ⟨w, hvw⟩
          | false =>
            exact (resort_iff hw hy0 c (typed c mr) (others c mr).1).mp
              (all _ (.tail _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨mr, by rw [gone]; rfl⟩, rfl⟩)))
    · cases found
  · cases found

theorem meetBody_iff (b : Basis ctx M) {a : KSort} (φ : Pat) :
    ∀ u ψ, ctx.meetBody a φ = some (u,ψ) → ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      (Inhabits (M.denotes ρ φ) ↔ Inhabits (M.denotes ρ ψ)) := by
  fun_induction Context.meetBody ctx a φ with
  | case1 t x φ ih =>
    intro u ψ found ρ sorted
    obtain ⟨⟨u', ψ'⟩, inner, eq⟩ := Option.map_eq_some_iff.mp found
    cases eq
    constructor
    · rintro ⟨z, v, hv, hz⟩
      obtain ⟨w, hw⟩ := (ih u ψ' inner (ρ.put x v) (sorted.put hv)).mp ⟨z, hz⟩
      exact ⟨w, v, hv, hw⟩
    · rintro ⟨w, v, hv, hw⟩
      obtain ⟨z, hz⟩ := (ih u ψ' inner (ρ.put x v) (sorted.put hv)).mpr ⟨w, hw⟩
      exact ⟨z, v, hv, hz⟩
  | case2 φ _ =>
    intro u ψ found ρ sorted
    exact meetBase_iff b found sorted

theorem beside_spec {call a c o : Pat} (found : beside? call a c = some o) :
    (a = call ∧ c = o) ∨ (a = o ∧ c = call) := by
  unfold beside? at found
  split at found
  next first =>
    cases found
    exact .inl ⟨eq_of_beq first, rfl⟩
  next =>
    split at found
    next second =>
      cases found
      exact .inr ⟨rfl, eq_of_beq second⟩
    next => cases found

theorem witnessCore_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {u k : KSort}
    {x : Var} {a c d e ψ : Pat} (found : ctx.witnessCore u x a c k d e = some ψ) :
    (∃ r v, M.carrier (x.ty.subst KSort.var) v ∧ M.denotes (ρ.put x v) a r ∧
      M.denotes (ρ.put x v) c r ∧ M.carrier (k.subst KSort.var) r ∧
        ∃ q, M.denotes (ρ.put x v) d q ∧ M.denotes (ρ.put x v) e q) ↔
      Inhabits (M.denotes ρ ψ) := by
  unfold Context.witnessCore at found
  split at found
  next h y g w =>
    split at found
    next o other =>
      split at found
      next ok =>
        cases found
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Context.lawTyped] at ok
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, nx⟩, rfl⟩, closedW⟩, closedO⟩, one⟩, rc, nc⟩, rw', nw⟩, ra, na⟩,
          ro, no⟩ := ok
        have hcall : Checked ctx.sig [] k (.app g [.var y]) := Checked.of_patternOK rc nc
        have hw : Checked ctx.sig [] k (.app g [w]) := Checked.of_patternOK rw' nw
        have harg : Checked ctx.sig [] y.ty w := Checked.of_patternOK ra na
        have ho : Checked ctx.sig [] k o := Checked.of_patternOK ro no
        have fixedW : ∀ v, M.denotes (ρ.put y v) (.app g [w]) = M.denotes ρ (.app g [w]) :=
          fun v => Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes hw.2) closedW
        have fixedO : ∀ v, M.denotes (ρ.put y v) o = M.denotes ρ o :=
          fun v => Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes ho.2) closedO
        constructor
        · rintro ⟨r, v, hv, ha, hc, _, q, hd, he⟩
          have same : q = r := by
            have unique := b.atMostOne (sorted.put hv) hcall one
            rcases beside_spec other with ⟨rfl, _⟩ | ⟨_, rfl⟩
            · exact unique q r hd ha
            · exact unique q r he ha
          subst same
          have ho' : M.denotes (ρ.put y v) o q := by
            rcases beside_spec other with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact he
            · exact hd
          rw [fixedW v] at hc
          rw [fixedO v] at ho'
          exact ⟨q, hc, ho'⟩
        · rintro ⟨r, hc, ho'⟩
          obtain ⟨v, hv, rel⟩ := Model.app_unary.mp hc
          have car := (b.sorted sorted harg).inside v hv
          have call : M.denotes (ρ.put y v) (.app g [.var y]) r :=
            Model.app_unary.mpr ⟨v, by simp [Model.denote, nx, Valuation.put], rel⟩
          have inside := (b.sorted sorted hw).inside r hc
          refine ⟨r, v, car, call, by rw [fixedW v]; exact hc, inside, r, ?_⟩
          rcases beside_spec other with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨call, by rw [fixedO v]; exact ho'⟩
          · exact ⟨by rw [fixedO v]; exact ho', call⟩
      · cases found
    · cases found
  · cases found

theorem witnessed_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {u : KSort}
    (ψ : Pat) :
    Inhabits (M.denotes ρ ((ctx.witnessed u ψ).getD ψ)) ↔ Inhabits (M.denotes ρ ψ) := by
  cases found : ctx.witnessed u ψ with
  | none => exact Iff.rfl
  | some r =>
    unfold Context.witnessed at found
    split at found
    next t x a c j k d e =>
      symm
      split at found
      next r' first =>
        cases found
        refine Iff.trans ?_ (witnessCore_iff b sorted first)
        exact ⟨fun ⟨z, v, hv, ha, hc, hk, q, hq⟩ => ⟨z, v, hv, ha, hc, hk, q, hq⟩,
          fun ⟨z, v, hv, ha, hc, hk, q, hq⟩ => ⟨z, v, hv, ha, hc, hk, q, hq⟩⟩
      next =>
        refine Iff.trans ?_ (witnessCore_iff b sorted found)
        exact ⟨fun ⟨z, v, hv, ha, hc, hk, q, hq⟩ => ⟨z, v, hv, hc, ha, hk, q, hq⟩,
          fun ⟨z, v, hv, hc, ha, hk, q, hq⟩ => ⟨z, v, hv, ha, hc, hk, q, hq⟩⟩
    · cases found

theorem writtenMeet_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) (q : Pat)
    (z : M.Val) : M.denotes ρ (ctx.writtenMeet s q) z ↔ M.denotes ρ q z := by
  unfold Context.writtenMeet
  split
  next a t body =>
    split
    next u ψ found =>
      dsimp only
      split
      · have same := (meetBody_iff b body u ψ found ρ sorted).trans
          (witnessed_iff b sorted (u := u) ψ).symm
        exact ⟨fun ⟨hz, live⟩ => ⟨hz, same.mpr live⟩, fun ⟨hz, live⟩ => ⟨hz, same.mp live⟩⟩
      · exact Iff.rfl
    · exact Iff.rfl
  · exact Iff.rfl

theorem writtenMeet_checked {q : Pat} (hq : Checked ctx.sig [] s q) :
    Checked ctx.sig [] s (ctx.writtenMeet s q) := by
  unfold Context.writtenMeet
  split
  · split
    · dsimp only
      split
      next ok =>
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        exact ok
      · exact hq
    · exact hq
  · exact hq

theorem wrap_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {q : Pat}
    (hq : Checked ctx.sig [] s q) (hz : M.carrier (s.subst KSort.var) z) :
    M.denotes ρ (ctx.wrap s q) z ↔ M.denotes ρ q z := by
  unfold Context.wrap
  split
  next u x p =>
    split
    next ok =>
      obtain ⟨_, pred⟩ := Bool.and_eq_true_iff.mp ok
      refine (writtenMeet_iff b sorted _ z).trans ?_
      constructor
      · rintro ⟨_, y, hy⟩
        exact (predicate_uniform _ hq (by simpa [predicate] using pred) ρ y z
          ((b.sorted sorted hq).inside y hy) hz).mp hy
      · exact fun holds => ⟨hz, z, holds⟩
    · exact Iff.rfl
  · exact Iff.rfl

theorem present_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (hz : M.carrier (s.subst KSort.var) z) :
    ∀ q : Pat, Checked ctx.sig [] s q → (M.denotes ρ (ctx.present s q) z ↔ M.denotes ρ q z)
  | .bin .conj u a c, hq => by
    have eq : u = s := Option.some.inj hq.1
    subst u
    obtain ⟨ha, hc⟩ := hq.binary
    change M.denotes ρ (ctx.present s a) z ∧ M.denotes ρ (ctx.present s c) z ↔
      M.denotes ρ a z ∧ M.denotes ρ c z
    rw [present_iff b sorted hz a ha, present_iff b sorted hz c hc]
  | .un .neg u a, hq => by
    have eq : u = s := Option.some.inj hq.1
    subst u
    change (M.carrier (s.subst KSort.var) z ∧ ¬ M.denotes ρ (ctx.present s a) z) ↔
      (M.carrier (s.subst KSort.var) z ∧ ¬ M.denotes ρ a z)
    rw [present_iff b sorted hz a hq.unary]
  | .bin .disj _ _ _, hq | .bin .imp _ _ _, hq | .bin .iff _ _ _, hq
  | .bin .rewrites _ _ _, hq | .un .next _ _, hq | .var _, hq | .lit _, hq | .app _ _, hq
  | .top _, hq | .bot _, hq | .bind _ _ _ _, hq | .test _ _ _ _, hq | .cmp _ _ _ _ _, hq
  | .dv _ _, hq => wrap_iff b sorted hq hz

theorem branch_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {rhs q : Pat}
    (hr : Checked ctx.sig [] s rhs) (hq : Checked ctx.sig [] s q) :
    M.denotes ρ (ctx.branch s rhs q) z ↔ M.denotes ρ rhs z ∧ M.denotes ρ q z := by
  unfold Context.branch
  split
  next top =>
    exact ⟨fun value => ⟨value, top_full (b.sorted sorted hq) top
      ((b.sorted sorted hr).inside z value)⟩, And.left⟩
  next =>
    change M.denotes ρ rhs z ∧ M.denotes ρ (ctx.present s q) z ↔ _
    constructor
    · rintro ⟨value, cond⟩
      exact ⟨value, (present_iff b sorted ((b.sorted sorted hr).inside z value) q hq).mp cond⟩
    · rintro ⟨value, cond⟩
      exact ⟨value, (present_iff b sorted ((b.sorted sorted hr).inside z value) q hq).mpr cond⟩

private theorem formal_spec {env : Bindings} {p : Pat} {x : Var}
    (hit : Context.formal? env p = some x) :
    p = .var x ∧ x.isSet = false ∧ env.lookup x = none := by
  unfold Context.formal? at hit
  split at hit
  next y =>
    split at hit
    next ok =>
      cases hit
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at ok
      exact ⟨rfl, ok.1, ok.2⟩
    · cases hit
  · cases hit

/-- A bound formal reads its argument, the other written arguments are
    listed with theirs, and equal readings give equal argument tuples. -/
theorem bindFormals_spec {ps vs : List Pat} {env out : Bindings} {rest : List (Pat × Pat)}
    (hit : Context.bindFormals ps vs env = some (out, rest)) :
    (∀ x v, env.lookup x = some v → out.lookup x = some v) ∧
    (∀ x v, out.lookup x = some v → env.lookup x = some v ∨ (x.isSet = false ∧ v ∈ vs)) ∧
    (∀ p v, (p, v) ∈ rest → p ∈ ps ∧ v ∈ vs) ∧
    (∀ η ρ : Valuation M,
      (∀ x v, out.lookup x = some v → M.denotes η (.var x) = M.denotes ρ v) →
      (∀ p v, (p, v) ∈ rest → M.denotes η p = M.denotes ρ v) →
      M.denoteArgs KSort.var η ps = M.denoteArgs KSort.var ρ vs) := by
  induction ps generalizing vs env out rest with
  | nil =>
    cases vs with
    | nil =>
      cases Option.some.inj hit
      exact ⟨fun _ _ found => found, fun _ _ found => .inl found,
        fun _ _ mem => False.elim (List.not_mem_nil mem), fun _ _ _ _ => rfl⟩
    | cons _ _ => cases hit
  | cons p ps ih =>
    cases vs with
    | nil => cases hit
    | cons v vs =>
      rw [Context.bindFormals] at hit
      cases formal : Context.formal? env p with
      | some x =>
        rw [formal] at hit
        obtain ⟨rfl, elem, fresh⟩ := formal_spec formal
        obtain ⟨keeps, origin, listed, same⟩ := ih hit
        have here : out.lookup x = some v := keeps x v (by simp [List.lookup])
        refine ⟨fun y w found => keeps y w ?_, fun y w found => ?_, fun q w mem => ?_,
          fun η ρ bound met => ?_⟩
        · have ne : (y == x) = false := by
            cases eq : y == x with
            | false => rfl
            | true =>
              rw [eq_of_beq eq, fresh] at found
              cases found
          simp [List.lookup, ne, found]
        · rcases origin y w found with first | ⟨kind, mem⟩
          · cases eq : y == x with
            | true =>
              simp only [List.lookup, eq] at first
              cases first
              exact .inr ⟨by rw [eq_of_beq eq]; exact elem, .head _⟩
            | false =>
              simp only [List.lookup, eq] at first
              exact .inl first
          · exact .inr ⟨kind, .tail _ mem⟩
        · obtain ⟨inPs, inVs⟩ := listed q w mem
          exact ⟨.tail _ inPs, .tail _ inVs⟩
        · have head : M.denote KSort.var η (.var x) = M.denote KSort.var ρ v := bound x v here
          have tail := same η ρ bound met
          funext xs
          simp only [Model.denoteArgs]
          rw [head, tail]
      | none =>
        rw [formal] at hit
        obtain ⟨⟨out', rest'⟩, inner, eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq
        obtain ⟨keeps, origin, listed, same⟩ := ih inner
        refine ⟨keeps, fun y w found => ?_, fun q w mem => ?_, fun η ρ bound met => ?_⟩
        · rcases origin y w found with first | ⟨kind, mem⟩
          · exact .inl first
          · exact .inr ⟨kind, .tail _ mem⟩
        · rcases List.mem_cons.mp mem with eq | old
          · cases eq
            exact ⟨.head _, .head _⟩
          · obtain ⟨inPs, inVs⟩ := listed q w old
            exact ⟨.tail _ inPs, .tail _ inVs⟩
        · have head : M.denote KSort.var η p = M.denote KSort.var ρ v := met p v (.head _)
          have tail := same η ρ bound (fun q w mem => met q w (.tail _ mem))
          funext xs
          simp only [Model.denoteArgs]
          rw [head, tail]

theorem meets_spec {θ : Var → Option Pat} {rest : List (Pat × Pat)} {tests : List Pat}
    (hit : ctx.meets s θ rest = some tests) :
    ∀ p v, (p, v) ∈ rest → ∃ a, .cmp .mem a s v (p.subst KSort.var θ) ∈ tests ∧
      Checked ctx.sig [] a (p.subst KSort.var θ) ∧ ctx.atMostOne (p.subst KSort.var θ) = true := by
  induction rest generalizing tests with
  | nil => exact fun _ _ mem => False.elim (List.not_mem_nil mem)
  | cons pair rest ih =>
    rw [Context.meets] at hit
    obtain ⟨a, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨ok, hit⟩ := Written.after_guard hit
    obtain ⟨tail, inner, hit⟩ := Option.bind_eq_some_iff.mp hit
    cases Option.some.inj hit
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    intro p v mem
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
      exact ⟨a, .head _, ⟨ok.1.1, ok.2⟩, ok.1.2⟩
    · obtain ⟨c, listed, facts⟩ := ih inner p v old
      exact ⟨c, .tail _ listed, facts⟩

private theorem lookup_mem {env : Bindings} {x : Var} {v : Pat}
    (found : env.lookup x = some v) : (x, v) ∈ env := by
  induction env with
  | nil => cases found
  | cons pair env ih =>
    obtain ⟨y, w⟩ := pair
    cases eq : x == y with
    | true =>
      simp only [List.lookup, eq] at found
      cases found
      rw [eq_of_beq eq]
      exact .head _
    | false =>
      simp only [List.lookup, eq] at found
      exact .tail _ (ih found)

theorem applicability_spec {vals : List Pat} {test value : Pat}
    (hit : ctx.applicability? s eqn vals = some (test, value)) :
    ∃ env rest tests,
      Context.bindFormals eqn.args vals [] = some (env, rest) ∧
      (∀ v ∈ vals, (v.closed = true ∧ ctx.singleton v = true) ∧
        v.every (P1.nodeOK ctx.sig []) = true) ∧
      (∀ pair ∈ env, ctx.sig.result? pair.2 = some pair.1.ty) ∧
      value = eqn.rhs.subst KSort.var (fun x => env.lookup x) ∧ value.closed = true ∧
      ctx.meets s (fun x => env.lookup x) rest = some tests ∧
      (predicate ((eqn.premise.map (·.subst KSort.var fun x => env.lookup x)).getD (.top s)) = true ∧
        ctx.sig.result? ((eqn.premise.map (·.subst KSort.var fun x => env.lookup x)).getD (.top s)) =
          some s) ∧
      (∃ xs, test = bindList s xs (EquationOrder.conjAll s (tests ++
        [(eqn.premise.map (·.subst KSort.var fun x => env.lookup x)).getD (.top s)]))) ∧
      Checked ctx.sig [] s test := by
  unfold Context.applicability? at hit
  obtain ⟨valsOK, hit⟩ := Written.after_guard hit
  obtain ⟨⟨env, rest⟩, formals, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨types, hit⟩ := Written.after_guard hit
  obtain ⟨closed, hit⟩ := Written.after_guard hit
  obtain ⟨tests, met, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨premiseOK, hit⟩ := Written.after_guard hit
  obtain ⟨ok, hit⟩ := Written.after_guard hit
  cases Option.some.inj hit
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at valsOK types premiseOK ok
  exact ⟨env, rest, tests, formals, valsOK, types, rfl, closed, met, premiseOK, ⟨_, rfl⟩, ok⟩

theorem applicability_checked {vals : List Pat} {test value : Pat}
    (hit : ctx.applicability? s eqn vals = some (test, value)) :
    Checked ctx.sig [] s test := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ok⟩ := applicability_spec hit
  exact ok

private theorem env_facts (M : Model) {vals : List Pat} {env : Bindings} {rest : List (Pat × Pat)}
    (formals : Context.bindFormals eqn.args vals [] = some (env, rest))
    (valsOK : ∀ v ∈ vals, (v.closed = true ∧ ctx.singleton v = true) ∧
      v.every (P1.nodeOK ctx.sig []) = true)
    (types : ∀ pair ∈ env, ctx.sig.result? pair.2 = some pair.1.ty) :
    (∀ x v, env.lookup x = some v → x.isSet = false ∧ v ∈ vals) ∧
      Bindings.Checked ctx.singleton env ∧ Bindings.Typed ctx.sig env := by
  obtain ⟨_, origin, _, _⟩ := bindFormals_spec (M := M) formals
  have fromVals : ∀ x v, env.lookup x = some v → x.isSet = false ∧ v ∈ vals := by
    intro x v found
    rcases origin x v found with none | facts
    · cases none
    · exact facts
  exact ⟨fromVals, fun x v found =>
    ⟨(fromVals x v found).1, (valsOK v (fromVals x v found).2).1.2,
      (valsOK v (fromVals x v found).2).1.1⟩, fun x v found =>
    ⟨types (x, v) (lookup_mem found), (valsOK v (fromVals x v found).2).2⟩⟩

theorem applicability_value (M : Model) (rhs : Checked ctx.sig [] s eqn.rhs) {vals : List Pat}
    {test value : Pat} (hit : ctx.applicability? s eqn vals = some (test, value)) :
    Checked ctx.sig [] s value := by
  obtain ⟨env, rest, tests, formals, valsOK, types, rfl, _⟩ := applicability_spec hit
  exact TypedTerms.substitute (env_facts M formals valsOK types).2.2 rhs

/-- Where the test holds the equation is valid at a valuation that reads
    its arguments as the values of the call. -/
theorem applicability_sound (b : Basis ctx M) (valid : eqn.ValidAt ctx.sig M t) (bound : eqn.Bound)
    (lhs : Checked ctx.sig [] s (.app eqn.head eqn.args)) (rhs : Checked ctx.sig [] s eqn.rhs)
    (premise : ∀ p, eqn.premise = some p → Checked ctx.sig [] t p)
    {vals : List Pat} {test value : Pat}
    (hit : ctx.applicability? s eqn vals = some (test, value))
    (sorted : ρ.Sorted ctx.sig KSort.var) (holds : M.denotes ρ test z) :
    M.denotes ρ (.app eqn.head vals) = M.denotes ρ value := by
  have valueOK := applicability_value M rhs hit
  obtain ⟨env, rest, tests, formals, valsOK, types, rfl, closed, met, premiseOK, ⟨xs, rfl⟩,
    checked⟩ := applicability_spec hit
  obtain ⟨fromVals, envChecked, envTyped⟩ := env_facts M formals valsOK types
  obtain ⟨keeps, origin, listed, same⟩ := bindFormals_spec (M := M) formals
  have hz : M.carrier (s.subst KSort.var) z := (b.sorted sorted checked).inside z holds
  obtain ⟨ν, sν, body⟩ := bind_elim (s := s) sorted holds
  have conj := (conjAll_iff hz _).mp body
  obtain ⟨η, sη, terms⟩ := envChecked.valuation sν (envTyped.interpreted b sν)
  have fixed : ∀ v ∈ vals, M.denotes ν v = M.denotes ρ v := fun v mem =>
    Model.denote_closed KSort.var ν ρ (ctx.singleton_binderKinds v (valsOK v mem).1.2)
      (valsOK v mem).1.1
  obtain ⟨ts, _, _, _, children⟩ := P1.checked_app lhs.2 lhs.1
  have premises : ∀ p, eqn.premise = some p → Included (M.carrier t) (M.denotes η p) := by
    intro p hp y hy
    rw [hp] at premiseOK
    change predicate (p.subst KSort.var fun x => env.lookup x) = true ∧
      ctx.sig.result? (p.subst KSort.var fun x => env.lookup x) = some s at premiseOK
    have typed : Checked ctx.sig [] t (p.subst KSort.var fun x => env.lookup x) :=
      TypedTerms.substitute envTyped (premise p hp)
    have eq : t = s := Option.some.inj (typed.1.symm.trans premiseOK.2)
    subst t
    have here : M.denotes ν (p.subst KSort.var fun x => env.lookup x) z := by
      apply conj
      rw [hp]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    rw [← terms.denotes (bound.premise p hp)]
    exact (predicate_uniform _ typed premiseOK.1 ν z y hz
      (by rw [KSort.subst_id]; exact hy)).mp here
  have law := valid η sη premises
  have right : M.denotes η eqn.rhs =
      M.denotes ρ (eqn.rhs.subst KSort.var fun x => env.lookup x) := by
    rw [← terms.denotes bound.rhs]
    exact Model.denote_closed KSort.var ν ρ (P1.binderKinds_of_nodes valueOK.2) closed
  have args : M.denoteArgs KSort.var η eqn.args = M.denoteArgs KSort.var ρ vals := by
    apply same η ρ
    · intro x v found
      have read := terms.denotes (p := .var x) rfl
      rw [Pat.subst, found] at read
      rw [← read]
      exact fixed v (fromVals x v found).2
    · intro p v mem
      obtain ⟨inArgs, inVals⟩ := listed p v mem
      obtain ⟨a, test, typed, one⟩ := meets_spec met p v mem
      obtain ⟨_, w, hv, hq⟩ := conj _ (List.mem_append_left _ test)
      obtain ⟨u, single⟩ := b.single ν sν v (valsOK v inVals).2 (valsOK v inVals).1.2
      have most := b.atMostOne sν typed one
      rw [← terms.denotes (P1.binderKinds_of_nodes (children p inArgs)), ← fixed v inVals]
      funext y
      apply propext
      constructor
      · intro hy
        rw [most y w hy hq]
        exact hv
      · intro hy
        have eq : y = w := ((single y).mp hy).trans ((single w).mp hv).symm
        rw [eq]
        exact hq
  calc M.denotes ρ (.app eqn.head vals) = M.denotes η (.app eqn.head eqn.args) := by
        funext y
        simp only [Model.denotes, Model.denote]
        rw [args]
    _ = M.denotes η eqn.rhs := law
    _ = _ := right

/-- Every branch is inside the call, and the call is inside the branches
    wherever the known conditions read as recorded. -/
theorem splitWalk_sound (b : Basis ctx M) (guarded : Preserves ctx.sig M check)
    {vals : List Pat} (call : Checked ctx.sig [] s (.app h vals))
    (sorted : ρ.Sorted ctx.sig KSort.var) :
    ∀ (es : List Equation) (known : Known) (acc out : List Pat),
      (∀ e ∈ es, e.head = h ∧ Justified ctx.sig M e) →
      ctx.splitWalk check s vals es known acc = some out →
      (∀ br ∈ acc, br ∈ out) ∧
      (∀ br ∈ out, br ∈ acc ∨ ∀ z, M.denotes ρ br z → M.denotes ρ (.app h vals) z) ∧
      (∀ z, known.At ρ z → M.denotes ρ (.app h vals) z → ∃ br ∈ out, M.denotes ρ br z) := by
  intro es
  induction es with
  | nil => exact fun _ _ _ _ walk => by cases walk
  | cons e es ih =>
    intro known acc out proofs walk
    obtain ⟨head, t, r, valid, bound, lhs, rhs, premise⟩ := proofs e (.head _)
    subst h
    have eq : r = s := Option.some.inj (lhs.1.symm.trans call.1)
    subst r
    have later : ∀ e' ∈ es, e'.head = e.head ∧ Justified ctx.sig M e' :=
      fun e' mem => proofs e' (.tail _ mem)
    rw [Context.splitWalk] at walk
    cases app : ctx.applicability? s e vals with
    | none =>
      rw [app] at walk
      cases walk
    | some pair =>
      obtain ⟨a, value⟩ := pair
      rw [app] at walk
      dsimp only at walk
      have rep := guarded s a (applicability_checked app)
      have applies : ∀ z, M.denotes ρ (check a) z →
          M.denotes ρ (.app e.head vals) = M.denotes ρ value := by
        intro z cond
        rw [← rep.meaning ρ sorted] at cond
        exact applicability_sound b valid bound lhs rhs premise app sorted cond
      have valueOK := applicability_value M rhs app
      have shape := fun z => branch_iff (z := z) b sorted valueOK rep.checked
      have inside : ∀ z, M.denotes ρ (ctx.branch s value (check a)) z →
          M.denotes ρ (.app e.head vals) z := by
        intro z holds
        obtain ⟨hv, cond⟩ := (shape z).mp holds
        rw [applies z cond]
        exact hv
      have enters : ∀ z, M.denotes ρ (.app e.head vals) z → M.denotes ρ (check a) z →
          M.denotes ρ (ctx.branch s value (check a)) z := by
        intro z hc cond
        rw [applies z cond] at hc
        exact (shape z).mpr ⟨hc, cond⟩
      cases outcome : discharge s known (check a) with
      | fails =>
        rw [outcome] at walk
        exact ih known acc out later walk
      | holds =>
        rw [outcome] at walk
        cases Option.some.inj walk
        refine ⟨fun br mem => List.mem_append_left _ mem, fun br mem => ?_, fun z facts hc => ?_⟩
        · rcases List.mem_append.mp mem with old | new
          · exact .inl old
          · rw [List.mem_singleton.mp new]
            exact .inr inside
        · have hz := (b.sorted sorted call).inside z hc
          exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl),
            enters z hc (discharge_holds facts hz outcome)⟩
      | left r =>
        rw [outcome] at walk
        obtain ⟨keeps, sound, covers⟩ := ih _ _ out later walk
        refine ⟨fun br mem => keeps br (List.mem_append_left _ mem), fun br mem => ?_,
          fun z facts hc => ?_⟩
        · rcases sound br mem with listed | ok
          · rcases List.mem_append.mp listed with old | new
            · exact .inl old
            · rw [List.mem_singleton.mp new]
              exact .inr inside
          · exact .inr ok
        · have hz := (b.sorted sorted call).inside z hc
          by_cases cond : M.denotes ρ r z
          · exact ⟨_, keeps _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),
              enters z hc ((discharge_left facts hz outcome).mp cond)⟩
          · exact covers z (Known.deny_sound facts hz cond) hc

/-- A split call denotes what the call does. -/
theorem splitCall_meaning (b : Basis ctx M) (guarded : Preserves ctx.sig M check)
    {args : List Pat} {eqns : List Equation} {q : Pat}
    (proofs : ∀ e ∈ eqns, Justified ctx.sig M e)
    (call : Checked ctx.sig [] s (.app h args))
    (hit : ctx.splitCall check h args eqns = some q) :
    ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      M.denotes ρ (.app h args) = M.denotes ρ q := by
  unfold Context.splitCall at hit
  obtain ⟨u, result, hit⟩ := Option.bind_eq_some_iff.mp hit
  have eq : u = s := Option.some.inj (result.symm.trans call.1)
  subst u
  obtain ⟨heads, hit⟩ := Written.after_guard hit
  obtain ⟨branches, walk, hit⟩ := Option.bind_eq_some_iff.mp hit
  cases Option.some.inj hit
  intro ρ sorted
  obtain ⟨_, sound, covers⟩ := splitWalk_sound b guarded call sorted eqns {} [] branches
    (fun e mem => ⟨eq_of_beq (List.all_eq_true.mp heads e mem), proofs e mem⟩) walk
  funext z
  apply propext
  rw [disjAll_iff]
  constructor
  · exact covers z ⟨fun _ mem => False.elim (List.not_mem_nil mem),
      fun _ mem => False.elim (List.not_mem_nil mem)⟩
  · rintro ⟨br, mem, holds⟩
    rcases sound br mem with none | ok
    · exact False.elim (List.not_mem_nil none)
    · exact ok z holds

end KoreLean.Exec.Normalize
