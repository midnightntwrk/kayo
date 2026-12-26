import KoreLean.Proofs.Normalize.Reduction
import KoreLean.Interpreter.Step

namespace KoreLean.Exec.Normalize

open Guards Context

variable {ctx : Context} {M : Model} {h : Head} {a s : KSort} {ρ : Valuation M} {z : M.Val}
  {check : Pat → Pat}

theorem arrange_iff (hz : M.carrier (s.subst KSort.var) z) :
    ∀ q : Pat, Checked ctx.sig [] s q → (M.denotes ρ (arrange q) z ↔ M.denotes ρ q z)
  | .cmp .eq u t l r, _ => by
    rw [arrange]
    split
    · exact ⟨fun ⟨inside, same⟩ => ⟨inside, fun y => (same y).symm⟩,
        fun ⟨inside, same⟩ => ⟨inside, fun y => (same y).symm⟩⟩
    · exact Iff.rfl
  | .un .neg t p, hq => by
    have eq : t = s := Option.some.inj hq.1
    subst t
    have inner := arrange_iff hz p hq.unary
    exact ⟨fun ⟨inside, no⟩ => ⟨inside, fun yes => no (inner.mpr yes)⟩,
      fun ⟨inside, no⟩ => ⟨inside, fun yes => no (inner.mp yes)⟩⟩
  | .bin .conj t l r, hq => by
    have eq : t = s := Option.some.inj hq.1
    subst t
    obtain ⟨hl, hr⟩ := hq.binary
    have left := arrange_iff hz l hl
    have right := arrange_iff hz r hr
    have whole : M.denotes ρ (.bin .conj s (arrange l) (arrange r)) z ↔ _ := conjuncts_iff _
    rw [arrange, conjAll_iff hz]
    constructor
    · intro all
      obtain ⟨x, y⟩ := whole.mpr fun c mem => all c (List.mem_mergeSort.mpr mem)
      exact ⟨left.mp x, right.mp y⟩
    · rintro ⟨x, y⟩ c mem
      exact whole.mp ⟨left.mpr x, right.mpr y⟩ c (List.mem_mergeSort.mp mem)
  | .cmp .mem _ _ _ _, _ | .un .next _ _, _ | .bin .disj _ _ _, _ | .bin .imp _ _ _, _
  | .bin .iff _ _ _, _ | .bin .rewrites _ _ _, _ | .var _, _ | .lit _, _ | .app _ _, _
  | .top _, _ | .bot _, _ | .bind _ _ _ _, _ | .test _ _ _ _, _ | .dv _ _, _ => Iff.rfl

theorem arranged_iff (hz : M.carrier (s.subst KSort.var) z) {q : Pat}
    (hq : Checked ctx.sig [] s q) :
    M.denotes ρ (ctx.arranged s q) z ↔ M.denotes ρ q z := by
  unfold Context.arranged
  dsimp only
  split
  · exact arrange_iff hz q hq
  · exact Iff.rfl

theorem arranged_checked {q : Pat} (hq : Checked ctx.sig [] s q) :
    Checked ctx.sig [] s (ctx.arranged s q) := by
  unfold Context.arranged
  dsimp only
  split
  next ok =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ok
  · exact hq

theorem dischargeWith_left {k : Known} (known : k.At ρ z)
    (hz : M.carrier (s.subst KSort.var) z) {q r : Pat}
    (out : ctx.dischargeWith s k q = .left r) : M.denotes ρ r z ↔ M.denotes ρ q z := by
  unfold Context.dischargeWith at out
  dsimp only at out
  split at out
  · cases out
  · split at out
    · cases out
    · split at out
      · cases out
      · cases out
        exact kept_iff known hz q

theorem _root_.KoreLean.Exec.Context.Known.accept_sound {k : Known} (known : k.At ρ z)
    {r : Pat} (holds : M.denotes ρ r z) : (k.accept r).At ρ z :=
  ⟨fun c mem => (List.mem_append.mp mem).elim ((conjuncts_iff r).mp holds c) (known.1 c),
    known.2⟩

theorem path_holds {k : Known} (known : k.At ρ z) (hz : M.carrier (s.subst KSort.var) z)
    (n : Nat) : ∀ x ∈ k.path s n, M.denotes ρ x z := by
  intro x mem
  unfold Known.path at mem
  obtain ⟨c, inside, rfl⟩ := List.mem_map.mp mem
  exact ⟨hz, known.2 c (List.mem_of_mem_take (List.mem_reverse.mp inside))⟩

theorem beside_elim (hz : M.carrier (s.subst KSort.var) z) {c : Pat} {more : List Pat}
    (holds : M.denotes ρ (ctx.beside s c more) z) : M.denotes ρ c z := by
  unfold Context.beside at holds
  dsimp only at holds
  split at holds
  · exact (conjuncts_iff c).mpr fun x mem =>
      (conjAll_iff hz _).mp holds x (List.mem_append_right _ mem)
  · exact holds

theorem beside_intro (hz : M.carrier (s.subst KSort.var) z) {c : Pat} {more : List Pat}
    (holds : M.denotes ρ c z) (all : ∀ m ∈ more, M.denotes ρ m z) :
    M.denotes ρ (ctx.beside s c more) z := by
  unfold Context.beside
  dsimp only
  split
  · refine (conjAll_iff hz _).mpr fun x mem => ?_
    rcases List.mem_append.mp mem with extra | own
    · exact all x (List.mem_filter.mp (List.mem_eraseDups.mp extra)).1
    · exact (conjuncts_iff c).mp holds x own
  · exact holds

theorem beside_checked {c : Pat} {more : List Pat} (hc : Checked ctx.sig [] s c) :
    Checked ctx.sig [] s (ctx.beside s c more) := by
  unfold Context.beside
  dsimp only
  split
  next ok =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨ok.1.2, ok.2⟩
  · exact hc

theorem caseTest_spec {vals : List Pat} {e : Equation} {c rhs : Pat}
    (hit : ctx.caseTest? check a s vals e = some (c, rhs)) :
    ∃ test, ctx.applicability? a e vals = some (test, rhs) ∧
      resortable (check test) = true ∧ Checked ctx.sig [] s (resort s (check test)) ∧
      c = ctx.writtenMeet s (ctx.arranged s (resort s (check test))) := by
  unfold Context.caseTest? at hit
  split at hit
  · cases hit
  next test value app =>
    dsimp only at hit
    split at hit
    next ok =>
      cases hit
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨test, app, ok.1.1, ⟨ok.1.2, ok.2⟩, rfl⟩
    · cases hit

/-- Where the condition of a case holds, the call is its value. -/
theorem caseTest_sound (b : Basis ctx M) (guarded : Preserves ctx.sig M check)
    {vals : List Pat} (call : Checked ctx.sig [] a (.app h vals))
    (sorted : ρ.Sorted ctx.sig KSort.var) {e : Equation} (head : e.head = h)
    (proof : Justified ctx.sig M e) {c rhs : Pat}
    (hit : ctx.caseTest? check a s vals e = some (c, rhs)) :
    Checked ctx.sig [] s c ∧ Checked ctx.sig [] a rhs ∧ rhs.closed = true ∧
      ∀ z, M.carrier (s.subst KSort.var) z → M.denotes ρ c z →
        M.denotes ρ (.app h vals) = M.denotes ρ rhs := by
  obtain ⟨test, app, shape, typed, rfl⟩ := caseTest_spec hit
  obtain ⟨t, r, valid, bound, lhs, rhsOK, premise⟩ := proof
  subst h
  have eq : r = a := Option.some.inj (lhs.1.symm.trans call.1)
  subst r
  have valueOK := applicability_value M rhsOK app
  have rep := guarded a test (applicability_checked app)
  obtain ⟨_, _, _, _, _, _, value, closed, _⟩ := applicability_spec app
  refine ⟨writtenMeet_checked (arranged_checked typed), valueOK, closed, fun z hz holds => ?_⟩
  have plain := (arranged_iff hz typed).mp
    ((writtenMeet_iff b sorted _ z).mp holds)
  by_cases some : ∃ y, M.carrier (a.subst KSort.var) y
  · obtain ⟨y, hy⟩ := some
    have cond := (resort_iff hz hy _ rep.checked shape).mp plain
    rw [← rep.meaning ρ sorted] at cond
    exact applicability_sound b valid bound lhs rhsOK premise app sorted cond
  · funext y
    apply propext
    exact ⟨fun hy => False.elim (some ⟨y, (b.sorted sorted call).inside y hy⟩),
      fun hy => False.elim (some ⟨y, (b.sorted sorted valueOK).inside y hy⟩)⟩

/-- Two values apart, one of them inhabited, are not both the call. -/
theorem exclusions_hold (b : Basis ctx M) (sep : Separates ctx M)
    (guarded : Preserves ctx.sig M check) {vals : List Pat}
    (call : Checked ctx.sig [] a (.app h vals)) (sorted : ρ.Sorted ctx.sig KSort.var)
    {known : Known} {rhs : Pat} (facts : known.At ρ z) (hz : M.carrier (s.subst KSort.var) z)
    (value : Checked ctx.sig [] a rhs)
    (same : M.denotes ρ (.app h vals) = M.denotes ρ rhs) :
    ∀ es : List Equation, (∀ e ∈ es, e.head = h ∧ Justified ctx.sig M e) →
      ∀ x ∈ ctx.exclusions check a s vals known rhs es, M.denotes ρ x z := by
  intro es
  induction es with
  | nil => exact fun _ _ mem => False.elim (List.not_mem_nil mem)
  | cons e es ih =>
    intro proofs x mem
    have later := ih fun e' m => proofs e' (.tail _ m)
    rw [Context.exclusions] at mem
    split at mem
    next c other hit =>
      split at mem
      next ok =>
        split at mem
        next left undecided =>
          rcases List.mem_cons.mp mem with rfl | old
          · obtain ⟨_, otherOK, _, applies⟩ := caseTest_sound (ρ := ρ) b guarded call sorted
              (proofs e (.head _)).1 (proofs e (.head _)).2 hit
            refine ⟨hz, fun holds => ?_⟩
            have cond := (dischargeWith_left facts hz undecided).mp holds
            have eq : M.denotes ρ rhs = M.denotes ρ other := same.symm.trans (applies z hz cond)
            simp only [Bool.and_eq_true, Bool.or_eq_true] at ok
            have witness : ∃ y, M.denotes ρ rhs y := by
              rcases ok.2 with mine | theirs
              · exact b.inhabited ρ sorted rhs value.2 mine
              · obtain ⟨y, hy⟩ := b.inhabited ρ sorted other otherOK.2 theirs
                exact ⟨y, by rw [eq]; exact hy⟩
            obtain ⟨y, hy⟩ := witness
            have hy' : M.denotes ρ other y := by rw [← eq]; exact hy
            rcases ok.1 with mine | theirs
            · exact sep a rhs other value otherOK ρ sorted mine y hy hy'
            · exact sep a other rhs otherOK value ρ sorted theirs y hy' hy
          · exact later x old
        · exact later x mem
      · exact later x mem
    · exact later x mem

/-- A value the call takes under its condition. -/
def Case (ctx : Context) (M : Model) (ρ : Valuation M) (a s : KSort) (call : Pat)
    (br : Pat × Pat) : Prop :=
  Checked ctx.sig [] a br.1 ∧ br.1.closed = true ∧ Checked ctx.sig [] s br.2 ∧
    ∀ z, M.carrier (s.subst KSort.var) z → M.denotes ρ br.2 z →
      M.denotes ρ call = M.denotes ρ br.1

/-- Every case is sound, and wherever the known conditions read as
    recorded some case holds or every condition met has failed. -/
theorem caseWalk_sound (b : Basis ctx M) (sep : Separates ctx M)
    (guarded : Preserves ctx.sig M check) {vals : List Pat}
    (call : Checked ctx.sig [] a (.app h vals)) (sorted : ρ.Sorted ctx.sig KSort.var)
    (old : Known) :
    ∀ (es : List Equation) (known : Known) (acc out : List (Pat × Pat)) (rest : Pat),
      (∀ e ∈ es, e.head = h ∧ Justified ctx.sig M e) →
      ctx.caseWalk check a s vals old es known acc = some (out, rest) →
      (∀ br ∈ acc, br ∈ out) ∧
      (∀ br ∈ out, br ∈ acc ∨ Case ctx M ρ a s (.app h vals) br) ∧
      Checked ctx.sig [] s rest ∧
      (∀ z, M.carrier (s.subst KSort.var) z → known.At ρ z →
        (∃ br ∈ out, M.denotes ρ br.2 z) ∨ M.denotes ρ rest z) := by
  intro es
  induction es with
  | nil =>
    intro known acc out rest _ walk
    rw [Context.caseWalk] at walk
    dsimp only at walk
    split at walk
    next ok =>
      cases walk
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      exact ⟨fun _ mem => mem, fun _ mem => .inl mem, ⟨ok.1.2, ok.2⟩,
        fun z hz facts => .inr ((conjAll_iff hz _).mpr (path_holds facts hz _))⟩
    · cases walk
  | cons e es ih =>
    intro known acc out rest proofs walk
    obtain ⟨head, proof⟩ := proofs e (.head _)
    have later : ∀ e' ∈ es, e'.head = h ∧ Justified ctx.sig M e' :=
      fun e' mem => proofs e' (.tail _ mem)
    rw [Context.caseWalk] at walk
    cases test : ctx.caseTest? check a s vals e with
    | none =>
      rw [test] at walk
      cases walk
    | some pair =>
      obtain ⟨c, rhs⟩ := pair
      rw [test] at walk
      dsimp only at walk
      obtain ⟨condOK, valueOK, closed, applies⟩ :=
        caseTest_sound (ρ := ρ) b guarded call sorted head proof test
      cases outcome : ctx.dischargeWith s known c with
      | fails =>
        rw [outcome] at walk
        exact ih known acc out rest later walk
      | holds =>
        rw [outcome] at walk
        cases walk
      | left r =>
        rw [outcome] at walk
        obtain ⟨keeps, sound, restOK, covers⟩ := ih _ _ out rest later walk
        refine ⟨fun br mem => keeps br (List.mem_append_left _ mem), fun br mem => ?_, restOK,
          fun z hz facts => ?_⟩
        · rcases sound br mem with listed | ok
          · rcases List.mem_append.mp listed with before | new
            · exact .inl before
            · rw [List.mem_singleton.mp new]
              exact .inr ⟨valueOK, closed, beside_checked condOK,
                fun z hz holds => applies z hz (beside_elim hz holds)⟩
          · exact .inr ok
        · by_cases cond : M.denotes ρ r z
          · have whole := (dischargeWith_left facts hz outcome).mp cond
            refine .inl ⟨_, keeps _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)), ?_⟩
            apply beside_intro hz whole
            intro m mem
            rcases List.mem_append.mp mem with onPath | excluded
            · exact path_holds facts hz _ m onPath
            · exact exclusions_hold b sep guarded call sorted (Known.accept_sound facts cond) hz
                valueOK (applies z hz whole) es later m excluded
          · exact covers z hz (Known.deny_sound facts hz cond)

theorem knownOf_at (conds : List Pat) (all : ∀ c ∈ conds, M.denotes ρ c z) :
    (knownOf conds).At ρ z := by
  induction conds with
  | nil =>
    exact ⟨fun _ m => False.elim (List.not_mem_nil m), fun _ m => False.elim (List.not_mem_nil m)⟩
  | cons c cs ih =>
    have rest := ih fun x m => all x (.tail _ m)
    have here := all c (.head _)
    have plain : (Known.mk (c :: (knownOf cs).yes) (knownOf cs).no).At ρ z := by
      refine ⟨fun x m => ?_, rest.2⟩
      rcases List.mem_cons.mp m with rfl | before
      · exact here
      · exact rest.1 x before
    cases c with
    | un op t q =>
      cases op with
      | neg =>
        refine ⟨rest.1, fun x m => ?_⟩
        rcases List.mem_cons.mp m with rfl | before
        · exact here.2
        · exact rest.2 x before
      | next => exact plain
    | _ => exact plain

theorem stuckCases_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (guarded : Preserves ctx.sig M check) (sorted : ρ.Sorted ctx.sig KSort.var)
    {conds : List Pat} {call rest : Pat} {found : List (Pat × Pat)}
    (hit : ctx.stuckCases? check s conds call = some (found, rest)) :
    ∃ a, Checked ctx.sig [] a call ∧ call.closed = true ∧
      (∀ br ∈ found, Case ctx M ρ a s call br) ∧ Checked ctx.sig [] s rest ∧
      ∀ z, M.carrier (s.subst KSort.var) z → (∀ c ∈ conds, M.denotes ρ c z) →
        (∃ br ∈ found, M.denotes ρ br.2 z) ∨ M.denotes ρ rest z := by
  cases call with
  | app h args =>
    rw [Context.stuckCases?] at hit
    cases listed : ctx.info.equations[h.name]? with
    | none =>
      rw [listed] at hit
      cases hit
    | some eqns =>
      cases result : ctx.sig.result? (.app h args) with
      | none =>
        rw [listed, result] at hit
        cases hit
      | some a =>
        rw [listed, result] at hit
        dsimp only at hit
        split at hit
        next ok =>
          simp only [Bool.and_eq_true, List.all_eq_true] at ok
          have call : Checked ctx.sig [] a (.app h args) := ⟨result, ok.2⟩
          have proofs : ∀ e ∈ ctx.caseOrder check a s args (eqns.filter (ctx.directed h)),
              e.head = h ∧ Justified ctx.sig M e := by
            intro e mem
            unfold Context.caseOrder at mem
            obtain ⟨pair, ordered, rfl⟩ := List.mem_map.mp mem
            obtain ⟨e', inside, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp ordered)
            exact ⟨eq_of_beq (ok.1.1.2 e' inside),
              eqs.normal _ _ listed e' (List.mem_filter.mp inside).1⟩
          obtain ⟨_, sound, restOK, covers⟩ := caseWalk_sound (ρ := ρ) b sep guarded call sorted
            (knownOf conds) _ _ [] found rest proofs hit
          exact ⟨a, call, ok.1.2, fun br mem => (sound br mem).resolve_left List.not_mem_nil,
            restOK, fun z hz all => covers z hz (knownOf_at conds all)⟩
        · cases hit
  | _ => simp [Context.stuckCases?] at hit

theorem stateCases_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {state : Pat} {conds : List Pat} {call rest : Pat}
    {found : List (Pat × Pat)}
    (hit : ctx.stateCases? s state conds call = some (found, rest)) :
    ∃ a, Checked ctx.sig [] a call ∧ call.closed = true ∧
      (∀ br ∈ found, Case ctx M ρ a s call br) ∧ Checked ctx.sig [] s rest ∧
      ∀ z, M.carrier (s.subst KSort.var) z → (∀ c ∈ conds, M.denotes ρ c z) →
        (∃ br ∈ found, M.denotes ρ br.2 z) ∨ M.denotes ρ rest z :=
  stuckCases_sound b sep eqs (guardDepth b sep eqs _ _ _) sorted hit

/-- A closed term read as another that denotes the same. -/
theorem swap_meaning {t v base : Pat} (ht : Checked ctx.sig [] a t)
    (hv : Checked ctx.sig [] a v) (closedT : t.closed = true) (closedV : v.closed = true)
    (sorted : ρ.Sorted ctx.sig KSort.var) (same : M.denotes ρ t = M.denotes ρ v)
    (hbase : Checked ctx.sig [] s base) :
    M.denotes ρ base = M.denotes ρ (Context.swap t v base) := by
  have safe : Preserves ctx.sig M (fun q => if q == t then v else q) := by
    intro u p hp
    dsimp only
    split
    next eq =>
      have same' : p = t := eq_of_beq eq
      subst p
      have sort : u = a := Option.some.inj (hp.1.symm.trans ht.1)
      subst u
      refine ⟨hv, fun x hx => ?_, fun η _ => ?_⟩
      · rw [List.isEmpty_iff.mp closedV] at hx
        exact False.elim (List.not_mem_nil hx)
      · calc M.denotes η t = M.denotes ρ t :=
              Model.denote_closed KSort.var η ρ (P1.binderKinds_of_nodes ht.2) closedT
          _ = M.denotes ρ v := same
          _ = M.denotes η v :=
              Model.denote_closed KSort.var ρ η (P1.binderKinds_of_nodes hv.2) closedV
    · exact .refl hp
  exact (traversal safe base hbase).meaning ρ sorted

theorem fold_iff (cs : List Pat) (base : Pat) :
    M.denotes ρ (cs.foldl (fun acc c => .bin .conj s acc c) base) z ↔
      M.denotes ρ base z ∧ ∀ c ∈ cs, M.denotes ρ c z := by
  induction cs generalizing base with
  | nil => exact ⟨fun hb => ⟨hb, fun _ m => False.elim (List.not_mem_nil m)⟩, And.left⟩
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    constructor
    · rintro ⟨⟨hb, hc⟩, all⟩
      refine ⟨hb, fun x m => ?_⟩
      rcases List.mem_cons.mp m with rfl | later
      · exact hc
      · exact all x later
    · rintro ⟨hb, all⟩
      exact ⟨⟨hb, all c (.head _)⟩, fun x m => all x (.tail _ m)⟩

theorem fold_checked (ty : ctx.sig.sortOK [] s = true) (cs : List Pat) (base : Pat)
    (hb : Checked ctx.sig [] s base) (hc : ∀ c ∈ cs, Checked ctx.sig [] s c) :
    Checked ctx.sig [] s (cs.foldl (fun acc c => .bin .conj s acc c) base) := by
  induction cs generalizing base with
  | nil => exact hb
  | cons c cs ih =>
    exact ih _ (Sweep.Typed.binary .conj ty hb (hc c (.head _))) fun x m => hc x (.tail _ m)

theorem conjuncts_checked (p : Pat) :
    Checked ctx.sig [] s p → ∀ c ∈ EquationOrder.conjuncts p, Checked ctx.sig [] s c := by
  induction p using EquationOrder.conjuncts.induct with
  | case1 t l r ihl ihr =>
    intro hp c mem
    have eq : t = s := Option.some.inj hp.1
    subst t
    rw [EquationOrder.conjuncts] at mem
    rcases List.mem_append.mp mem with left | right
    · exact ihl hp.binary.1 c left
    · exact ihr hp.binary.2 c right
  | case2 p other =>
    intro hp c mem
    rw [EquationOrder.conjuncts] at mem
    · rw [List.mem_singleton.mp mem]
      exact hp
    · exact other

theorem casePart_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {conds : List Pat} {base cond : Pat} (hb : Checked ctx.sig [] s base)
    (hc : Checked ctx.sig [] s cond) (checked : ∀ c ∈ conds, Checked ctx.sig [] s c)
    (z : M.Val) :
    M.denotes ρ (Context.casePart s conds base cond) z ↔
      M.denotes ρ base z ∧ M.denotes ρ cond z ∧ AllAt M KSort.var ρ conds z := by
  have sorts := soundSort_of_sorted (s := s) b.model sorted
  have fold := fold_iff (M := M) (ρ := ρ) (z := z) (s := s) (EquationOrder.conjuncts cond) base
  have whole := conjuncts_iff (M := M) (ρ := ρ) (z := z) cond
  unfold Context.casePart
  refine (attach_iff sorts (fold_checked (b.sort s base hb) _ _ hb (conjuncts_checked cond hc))
    checked z).trans ?_
  exact ⟨fun ⟨folded, all⟩ => ⟨(fold.mp folded).1, whole.mpr (fold.mp folded).2, all⟩,
    fun ⟨base, cond, all⟩ => ⟨fold.mpr ⟨base, whole.mp cond⟩, all⟩⟩

/-- The parts a state is read in denote the state between them. -/
theorem caseParts_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {q : Pat} (hq : Checked ctx.sig [] s q) :
    (∀ p ∈ ctx.caseParts s q, Checked ctx.sig [] s p) ∧
      SameRegion (M.denotes ρ q) (M.unionOf ρ (ctx.caseParts s q)) := by
  have whole : (∀ p ∈ [q], Checked ctx.sig [] s p) ∧
      SameRegion (M.denotes ρ q) (M.unionOf ρ [q]) :=
    ⟨fun p mem => by rw [List.mem_singleton.mp mem]; exact hq,
      fun z => ⟨fun hz => ⟨q, .head _, hz⟩, fun ⟨p, mem, hz⟩ => by
        rw [List.mem_singleton.mp mem] at hz; exact hz⟩⟩
  unfold Context.caseParts
  dsimp only
  split
  · exact whole
  · split
    next t found rest one =>
      split
      next ok =>
        have mem : (t, found, rest) ∈ [(t, found, rest)] := .head _
        rw [← one] at mem
        obtain ⟨t', _, hit⟩ := List.mem_filterMap.mp mem
        obtain ⟨pair, cased, eq⟩ := Option.map_eq_some_iff.mp hit
        cases eq
        obtain ⟨a, callOK, closed, sound, restOK, covers⟩ :=
          stateCases_sound (ρ := ρ) b sep eqs sorted cased
        have spec := split_spec q hq
        have sorts := soundSort_of_sorted (s := s) b.model sorted
        have condsOK : ∀ c ∈ (splitConditions q).2, Checked ctx.sig [] s c :=
          fun c m => (spec.conditions c m).1
        obtain ⟨readOK, outOK⟩ := Bool.and_eq_true_iff.mp ok
        have typedOut : ∀ p ∈ _, Checked ctx.sig [] s p := fun p m => by
          have good := List.all_eq_true.mp outOK p m
          simp only [Bool.and_eq_true, beq_iff_eq] at good
          exact good
        have swapOK : ∀ br ∈ found, Checked ctx.sig [] s (Context.swap t br.1 (splitConditions q).1) := by
          intro br m
          have good := List.all_eq_true.mp readOK _ (List.mem_map.mpr ⟨br, m, rfl⟩)
          simp only [Bool.and_eq_true, beq_iff_eq] at good
          exact good
        constructor
        · exact fun p m => typedOut p (List.mem_filter.mp m).1
        · intro z
          constructor
          · intro hz
            obtain ⟨hb, conds⟩ := (spec.meaning M KSort.var ρ z).mp hz
            have inS : M.carrier (s.subst KSort.var) z := sorts q hq z hz
            have enter : ∀ (out : List Pat) p, p ∈ out → M.denotes ρ p z →
                M.unionOf ρ (out.filter fun a => !isBot a) z :=
              fun _ p m holds => ⟨p, List.mem_filter.mpr ⟨m, by
                cases dead : isBot p with
                | false => rfl
                | true => exact False.elim (bot_empty dead z holds)⟩, holds⟩
            rcases covers z inS conds with ⟨br, listed, holds⟩ | kept
            · obtain ⟨valueOK, valueClosed, condOK, equal⟩ := sound br listed
              have same := swap_meaning callOK valueOK closed valueClosed sorted
                (equal z inS holds) spec.base
              refine enter _ _ (List.mem_append_left _ (List.mem_map.mpr
                ⟨_, List.mem_map.mpr ⟨br, listed, rfl⟩, rfl⟩)) ?_
              exact (casePart_iff b sorted (swapOK br listed) condOK condsOK z).mpr
                ⟨Eq.mp (congrFun same z) hb, holds, conds⟩
            · refine enter _ _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)) ?_
              exact (casePart_iff b sorted spec.base restOK condsOK z).mpr ⟨hb, kept, conds⟩
          · rintro ⟨p, m, holds⟩
            have listed := (List.mem_filter.mp m).1
            have inS : M.carrier (s.subst KSort.var) z := sorts p (typedOut p listed) z holds
            apply (spec.meaning M KSort.var ρ z).mpr
            rcases List.mem_append.mp listed with fromCase | kept
            · obtain ⟨pair, inRead, rfl⟩ := List.mem_map.mp fromCase
              obtain ⟨br, inCases, rfl⟩ := List.mem_map.mp inRead
              obtain ⟨valueOK, valueClosed, condOK, equal⟩ := sound br inCases
              obtain ⟨hs, cond, conds⟩ :=
                (casePart_iff b sorted (swapOK br inCases) condOK condsOK z).mp holds
              have same := swap_meaning callOK valueOK closed valueClosed sorted
                (equal z inS cond) spec.base
              exact ⟨Eq.mpr (congrFun same z) hs, conds⟩
            · rw [List.mem_singleton.mp kept] at holds
              obtain ⟨hb, _, conds⟩ :=
                (casePart_iff b sorted spec.base restOK condsOK z).mp holds
              exact ⟨hb, conds⟩
      · exact whole
    · exact whole

end KoreLean.Exec.Normalize
