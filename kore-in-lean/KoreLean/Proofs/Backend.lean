import KoreLean.Proofs.Contribution.Trap
import KoreLean.Proofs.Contribution.Void
import KoreLean.Proofs.Sweep.Sound
import KoreLean.Proofs.ValiditySpecWeakening
import KoreLean.Proofs.Rules
import KoreLean.Proofs.Plugin
import KoreLean.Proofs.ValiditySpecT1

namespace KoreLean.Exec.Contribution
open Guards Normalize

variable {x : Request} {std : Standard} {host : Builtin.Host}
  {w : Frame} {s : KSort} {η : Valuation w.M} {rules : List Ranked} {ctx : Context}

theorem irreflexive (law : w.Lawful) (sorted : η.Sorted w.sig KSort.var)
    (sig : w.sig = ctx.sig) (test : ctx.forbidsLoops s = true) :
    ∀ a, ¬ w.M.step s a a := by
  unfold Context.forbidsLoops at test
  rw [← sig] at test
  obtain ⟨f, mem, cond⟩ := List.any_eq_true.mp test
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at cond
  obtain ⟨⟨params, forms⟩, fact⟩ := cond
  intro a step
  have ha := (law.text.sorted.steps _ _ _ step).1
  have sat := law.text.fact f mem fact s (by rcases forms with h | h <;> rw [h] <;> rfl)
    KSort.var (by simp [GroundEnv, params]) η sorted a (by rwa [KSort.subst_id])
  rcases forms with body | body <;>
    simp only [body, Model.denote, KSort.subst_id, Model.unary, Model.binary] at sat
  · exact sat.2 ⟨a, step, a, step, ha⟩
  · exact sat.2 ⟨a, step, a, step, ha, ha⟩

private theorem winner {a : w.M.Val} (live : ¬ w.Final s a) : ∃ r, w.Enabled s r a := by
  apply Classical.byContradiction
  exact fun h => live fun _ app => h app.enabled

theorem converges (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) (sorted : η.Sorted w.sig KSort.var)
    (plan : Schedule.Indexed w s rules)
    (data : ∀ i ∈ rules, Static (Context.make x host) w s i.row)
    (fixed : ∀ i ∈ rules, (Schemas.determines i.rule = true ∨ Schemas.sole w.sig s = true) ∨
      Schemas.bound i.rule = true)
    (goal : Pat) (n : Nat) (p : Pat) (typed : Checked x.signature [] s p)
    (ok : (Context.make x host).converges rules ((Context.make x host).forbidsLoops s)
      goal n p = true) :
    ∀ a, w.M.denotes η p a → ∀ z, (Path (w.M.step s) a z ∧ w.Final s z) ↔
      w.M.denotes η goal z := by
  let c := Context.make x host
  have sig : w.sig = c.sig := hw.2.1
  have hη : η.Sorted c.sig KSort.var := by rw [← sig]; exact sorted
  induction n generalizing p with
  | zero => simp [Context.converges] at ok
  | succ n ih =>
    rw [Context.converges, Bool.and_eq_true, Bool.and_eq_true] at ok
    obtain ⟨⟨closed, inhabited⟩, branch⟩ := ok
    intro a ha
    have atRule : ∀ r σ ρ, w.Enabled s r a → w.MatchAt s r σ ρ a →
        ∃ i ∈ rules, i.rule = r ∧ c.apart i.row.lhs p ≠ true ∧
          Included (w.M.denote σ ρ r.rhs) (w.M.denotes η i.row.rhs) ∧
          ∃ ν : Valuation w.M, w.MatchAt s r i.row.env ν a ∧
            w.M.denote i.row.env ν r.rhs = w.M.denotes η i.row.rhs := by
      intro r σ ρ en m
      obtain ⟨i, hi, rfl⟩ := plan.complete r a en.1
      obtain ⟨eq, real, left, right, _⟩ := data i hi
      have fit := fits (plan.source i hi).2 (fixed i hi) m
      obtain ⟨μ, hμ, lhs, obs⟩ := real.emit σ ρ a fit (by rw [eq]; exact m)
      obtain ⟨ν, matched, orig⟩ := real.recover μ a hμ lhs
      rw [eq] at matched
      have here : w.M.denotes μ p a := by
        rw [Model.denotes, Model.denote_closed _ μ η (P1.binderKinds_of_nodes typed.2) closed]
        exact ha
      rw [sig] at hμ
      have sep := separates valid hw b.tokens
      have apart : c.apart i.row.lhs p ≠ true :=
        fun test => sep _ _ _ left typed μ hμ test a lhs here
      have rhsClosed : i.row.rhs.closed = true := by
        split at branch
        next =>
          exact False.elim (apart (List.all_eq_true.mp (Bool.and_eq_true_iff.mp branch).2 i hi))
        next =>
          have test := (Bool.or_eq_true_iff.mp
            (List.all_eq_true.mp (Bool.and_eq_true_iff.mp branch).2 i hi)).resolve_left apart
          split at test
          next same => rwa [eq_of_beq same]
          next =>
            cases n with
            | zero => simp [Context.converges] at test
            | succ k => rw [Context.converges] at test; exact (Bool.and_eq_true_iff.mp
                (Bool.and_eq_true_iff.mp test).1).1
      have same : w.M.denotes μ i.row.rhs = w.M.denotes η i.row.rhs :=
        Model.denote_closed _ μ η (P1.binderKinds_of_nodes right.2) rhsClosed
      exact ⟨i, hi, rfl, apart, by rw [← same]; exact obs.rhs, ν, matched, orig.rhs.trans same⟩
    split at branch
    next same =>
      have final : w.Final s a := by
        intro _ app
        obtain ⟨r, en⟩ := app.enabled
        obtain ⟨σ, ρ, m, _⟩ := en.1
        obtain ⟨i, hi, _, apart, _⟩ := atRule r σ ρ en m
        exact apart (List.all_eq_true.mp (Bool.and_eq_true_iff.mp branch).2 i hi)
      intro z
      have one := b.atMostOne hη typed (Bool.and_eq_true_iff.mp branch).1
      rw [← eq_of_beq same]
      exact ⟨fun h => Frame.final_path hw.2.2.2 final h.1 ▸ ha,
        fun hz => by cases one a z ha hz; exact ⟨.refl _, final⟩⟩
    next =>
      obtain ⟨blocked, choices⟩ := Bool.and_eq_true_iff.mp branch
      have live := blockedRegion hw b (of_basis valid hw b) data typed hη blocked a ha
      have child : ∀ i ∈ rules, c.apart i.row.lhs p ≠ true → c.inhabited i.row.rhs = true ∧
          ∀ y, w.M.step s a y → w.M.denotes η i.row.rhs y →
            ∀ z, (Path (w.M.step s) y z ∧ w.Final s z) ↔ w.M.denotes η goal z := by
        intro i hi meet
        have test := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp choices i hi)).resolve_left meet
        split at test
        next same =>
          rw [eq_of_beq same]
          obtain ⟨forbid, one⟩ := Bool.and_eq_true_iff.mp test
          refine ⟨inhabited, fun y edge hy => ?_⟩
          have eq := b.atMostOne hη typed one a y ha hy
          exact False.elim (irreflexive hw.2.2.2 sorted sig forbid a (eq ▸ edge))
        next =>
          refine ⟨?_, fun y _ hy => ih _ (data i hi).2.2.2.1 test y hy⟩
          cases n with
          | zero => simp [Context.converges] at test
          | succ k =>
            rw [Context.converges] at test
            exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).2
      intro z
      constructor
      · rintro ⟨path, final⟩
        cases path with
        | refl => exact False.elim (live final)
        | cons edge tail =>
          obtain ⟨r, σ, ρ, en, m, out⟩ := hw.2.2.2.closure _ _ _ edge
          obtain ⟨i, hi, _, meet, sub, _⟩ := atRule r σ ρ en m
          exact ((child i hi meet).2 _ edge (sub _ out) z).mp ⟨tail, final⟩
      · intro hz
        obtain ⟨r, en⟩ := winner live
        obtain ⟨σ, ρ, m, _⟩ := en.1
        obtain ⟨i, hi, _, meet, _, ν, left, same⟩ := atRule r σ ρ en m
        have next := child i hi meet
        have nonempty := b.inhabited η hη _ (data i hi).2.2.2.1.2 next.1
        obtain ⟨y, edge, hy⟩ := hw.2.2.2.positive s r a i.row.env ν en left (by rw [same]; exact nonempty)
        rw [same] at hy
        obtain ⟨path, final⟩ := (next.2 y edge hy z).mpr hz
        exact ⟨.cons edge path, final⟩

/-- A live peer consumes the whole source. Each other peer with a value
    enables itself under either blocking convention. -/
theorem peerImage (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) (sorted : η.Sorted w.sig KSort.var)
    (rules : List Ranked) (p : Pat) (plan : Schedule.Correct w s rules)
    (typed : Checked w.sig [] s p) (hit : (Context.make x host).peerCover rules p = true) :
    SoundRow w s η ⟨p, ⟨[], (Context.peers rules p).map (·.row.rhs)⟩⟩ := by
  let ctx := Context.make x host
  have sig : w.sig = ctx.sig := hw.2.1
  have hp : Checked ctx.sig [] s p := by rw [← sig]; exact typed
  have ty : w.sig.sortOK [] s = true := by rw [sig]; exact b.sort _ _ hp
  have data := fun i hi => staticRow valid hw b sorted ty (plan.source i hi).2
  have hη : η.Sorted ctx.sig KSort.var := by rw [← sig]; exact sorted
  simp only [Context.peerCover, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hit
  obtain ⟨⟨⟨⟨⟨_, closed⟩, live⟩, j, hj, cover⟩, peers⟩, others⟩ := hit
  let rank := Context.peerRank rules p
  have member : ∀ i ∈ Context.peers rules p, i ∈ rules ∧ i.rank = rank ∧ i.row.lhs = p := by
    simp only [Context.peers, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
    exact fun _ h => h
  obtain ⟨offset, labels⟩ := plan.labels
  have relevant : ∀ i ∈ rules, ∀ a, w.M.denotes η p a → w.Applies s i.rule a →
      i ∈ Context.peers rules p ∨ rank < i.rank := by
    intro i hi a ha app
    rcases (others i hi) with near | far
    · rcases near with later | same
      · exact Or.inr later
      · exact Or.inl (List.mem_filter.mpr ⟨hi,by simp [same.1,same.2]⟩)
    obtain ⟨fixed, apart⟩ := far
    obtain ⟨σ,ρ,m,_⟩ := app
    obtain ⟨eq,real,left,_⟩ := data i hi
    have fit := fits (plan.source i hi).2 (.inl (.inl fixed)) m
    obtain ⟨μ,hμ,lhs,_⟩ := real.emit σ ρ a fit (by rw [eq]; exact m)
    have here : w.M.denotes μ p a := by
      rw [Model.denotes, Model.denote_closed _ μ η (P1.binderKinds_of_nodes typed.2) closed]
      exact ha
    rw [sig] at hμ
    exact False.elim (separates valid hw b.tokens _ _ _ left hp μ hμ apart a lhs here)
  have image : ∀ i ∈ Context.peers rules p, ∀ a, w.M.denotes η p a → ∀ y, w.M.denotes η i.row.rhs y →
      w.Applies s i.rule a ∧ w.M.step s a y := by
    intro i hi a ha y hy
    obtain ⟨mem,tie,lhs⟩ := member i hi
    obtain ⟨eq, real, _, right, _⟩ := data i mem
    obtain ⟨⟨⟨guard, _⟩, one⟩, _⟩ := peers i hi
    obtain ⟨ν, matched, obs⟩ := real.recover η a sorted (by rw [lhs]; exact ha)
    rw [eq] at matched
    have app : w.Applies s i.rule a :=
      ⟨_, ν, matched, .inr ⟨y, by rw [obs.blocker, guard]; exact hy⟩⟩
    have en : w.Enabled s i.rule a := by
      refine ⟨app, ?_⟩
      intro r lt applied
      obtain ⟨k, hk, rfl⟩ := plan.complete r a applied
      rw [labels k hk, labels i mem, tie] at lt
      rcases relevant k hk a ha applied with peer | later
      · rw [(member _ peer).2.1] at lt
        exact Int.lt_irrefl _ lt
      · omega
    refine ⟨app, Frame.step_of_unique hw.2.2.2 en matched ?_ ?_⟩
    · rw [obs.rhs]; exact hy
    · intro z hz
      rw [obs.rhs] at hz
      rw [eq] at one
      exact imageBound b hη right one z y hz hy
  have covers : ∀ a, w.M.denotes η p a → w.Applies s j.rule a := by
    intro a ha
    obtain ⟨y,hy⟩ := b.inhabited η hη _ (data j (member _ hj).1).2.2.2.1.2 cover
    exact (image j hj a ha y hy).1
  refine .inl ⟨?_, ?_⟩
  · intro a
    refine ⟨fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil h), ?_⟩
    rintro ⟨ha, final⟩
    exact False.elim (final j.rule (covers a ha))
  · intro y
    change w.M.unionOf η ((Context.peers rules p).map (·.row.rhs)) y ↔ _
    constructor
    · rintro ⟨q, hq, hy⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      obtain ⟨a, ha⟩ := b.inhabited η hη _ hp.2 live
      exact ⟨a, ha, (image i hi a ha y hy).2⟩
    · rintro ⟨a, ha, edge⟩
      obtain ⟨r, σ, ρ, en, m, out⟩ := hw.2.2.2.closure _ _ _ edge
      obtain ⟨i, hi, rfl⟩ := plan.complete r a en.1
      obtain ⟨eq, real, _, right, _⟩ := data i hi
      have peer := (relevant i hi a ha en.1).resolve_right fun later =>
        en.2 j.rule (by
          rw [labels j (member _ hj).1, labels i hi, (member _ hj).2.1]
          omega) (covers a ha)
      obtain ⟨⟨⟨_, closed⟩, _⟩, fixed⟩ := peers i peer
      have fit := fits (plan.source i hi).2 (.inl (.inl fixed)) m
      obtain ⟨μ, _, _, obs⟩ := real.emit σ ρ a fit (by rw [eq]; exact m)
      have same : w.M.denotes μ i.row.rhs = w.M.denotes η i.row.rhs :=
        Model.denote_closed _ μ η (P1.binderKinds_of_nodes right.2) closed
      exact ⟨_, List.mem_map.mpr ⟨i, peer, rfl⟩, same ▸ obs.rhs y out⟩

theorem common (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) (sorted : η.Sorted w.sig KSort.var)
    (rules : List Ranked) (p q : Pat) (plan : Schedule.Indexed w s rules)
    (typed : Checked w.sig [] s p) (hit : (Context.make x host).commonFinal s rules p = some q) :
    SoundRow w s η ⟨p, ⟨[q], []⟩⟩ := by
  let ctx := Context.make x host
  have sig : w.sig = ctx.sig := hw.2.1
  have hp : Checked ctx.sig [] s p := by rw [← sig]; exact typed
  have ty : w.sig.sortOK [] s = true := by rw [sig]; exact b.sort _ _ hp
  have data := fun i hi => staticRow valid hw b sorted ty (plan.source i hi).2
  have hη : η.Sorted ctx.sig KSort.var := by rw [← sig]; exact sorted
  unfold Context.commonFinal at hit
  split at hit
  next fixed =>
    simp only [Bool.or_eq_true, List.all_eq_true] at fixed
    have test := List.find?_some hit
    have eq := converges valid hw b sorted plan data (by rw [sig]; exact fixed) q 3 p hp test
    rw [Context.converges] at test
    obtain ⟨a, ha⟩ := b.inhabited η hη p hp.2
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).2
    refine .inr ⟨rfl, fun z => ?_⟩
    change w.M.unionOf η [q] z ↔ _
    simp only [Model.unionOf, List.mem_singleton, exists_eq_left]
    constructor
    · intro hz
      obtain ⟨path, final⟩ := (eq a ha z).mpr hz
      exact ⟨⟨a, ha, path⟩, final⟩
    · rintro ⟨⟨u, hu, path⟩, final⟩
      exact (eq u hu z).mp ⟨path, final⟩
  · contradiction

end KoreLean.Exec.Contribution

namespace KoreLean.Exec
open Guards Normalize

variable {x : Request} {std : Standard} {host : Builtin.Host}
  {w : Frame} {s : KSort} {η : Valuation w.M}

theorem Contribution.local_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) (sorted : η.Sorted w.sig KSort.var) :
    Sweep.Local (Context.make x host) w s η := by
  intro p src r c eligible dom same hit
  have eq := eligible.sort
  subst s
  obtain ⟨rows, seed, built, mem, fills⟩ := eligible.built
  obtain ⟨member, plain⟩ := Schemas.Member.of_compiled built mem
  have guards := Context.guardSound hw b
  have d := Contribution.base valid hw b sorted member fills eligible.variables dom same
  have source : r.source ∈ w.sig.rules := by rw [fills.source]; exact member.source
  unfold Context.contribute at hit
  split at hit
  next exact =>
    refine (d.row hw.2.2.2 guards hit).piece ?_
    intro σ ρ z matched
    refine (fills.fits σ).mpr (member.fits_exact plain ?_ ?_ ?_)
    · rw [← fills.source, hw.2.1]
      exact (Bool.or_eq_true_iff.mp exact).imp_left Bool.or_eq_true_iff.mp
    · rw [← fills.source]
      exact matched.2.1
    · rw [← fills.source]
      exact matched.2.2.1
  next =>
    cases family : (Context.make x host).kin r with
    | error e => simp [family] at hit
    | ok kin =>
      simp only [family] at hit
      cases run : kin.mapM ((Context.make x host).contributeRow src) with
      | error e => simp [run] at hit
      | ok parts =>
        simp only [run, Except.ok.injEq] at hit
        subst c
        unfold Context.kin at family
        cases listed : Schemas.closed (Context.make x host).sig with
        | none => simp [listed] at family
        | some cs =>
          simp only [listed] at family
          split at family
          · contradiction
          next clean =>
            cases family
            have scope : w.sig = (Context.make x host).sig := hw.2.1
            have ty : w.sig.sortOK [] r.sort = true := by rw [scope]; exact d.ty
            have sorts : ∀ q, Checked w.sig [] r.sort q →
                SortedAt w.sig w.M KSort.var η r.sort q := by
              rw [scope]
              exact fun q ok => b.sorted d.sorted ok
            have key : ∀ m ∈ (Schemas.members (Context.make x host).sig cs r.sort r.source).map
                (Schemas.settle (Context.make x host).readings), ∀ part,
                (Context.make x host).contributeRow src m = .ok part →
                Sweep.Share w r.sort η p r.source m.Fits part := by
              intro m hm part ok
              obtain ⟨base, hbase, rfl⟩ := List.mem_map.mp hm
              have listedAt := hbase
              rw [← scope] at listedAt
              obtain ⟨kinship, origin⟩ := Schemas.members_member source listedAt
              have fl := Schemas.settle_fills (Context.make x host).readings base
              have sortEq := fl.sort.trans kinship.sort
              have sourceEq := fl.source.trans origin
              have vars : ∀ v ∈ (Schemas.settle (Context.make x host).readings base).freeVars,
                  v.isSet ≠ true := by
                intro v hv set
                exact clean (List.any_eq_true.mpr ⟨_, hm, List.any_eq_true.mpr ⟨v, hv, set⟩⟩)
              have share := (Contribution.base valid hw b sorted (by rw [sortEq]; exact kinship)
                fl vars (by rw [sortEq]; exact dom) (by rw [sortEq, sourceEq]; exact same)).row
                  hw.2.2.2 guards ok
              rw [sortEq, sourceEq] at share
              exact share
            refine (Sweep.Share.join ty sorts ((mapM_ok run).imp key)).piece ?_
            intro σ ρ z matched
            have all := listed
            rw [← scope] at all
            obtain ⟨base, hbase, fits⟩ := Schemas.members_cover all matched.2.1 matched.2.2.1
            rw [scope] at hbase
            exact ⟨_, List.mem_map.mpr ⟨base, hbase, rfl⟩,
              ((Schemas.settle_fills _ base).fits σ).mpr fits⟩

/-- One model-level interface suffices for every successful branch of the
    symbolic stepper, including prioritized and conditional rewrites. -/
theorem Sweep.valid_of_basis (valid : P1.Answerable x)
    (basis : ∀ w : Frame, w.Realizes std x → Basis (Context.make x host) w.M) :
    Sweep.ValidFor std x host := by
  intro w hw s _ η sorted
  have b := basis w hw
  have norm : Preserves w.sig w.M (Context.make x host).normalize := by
    rw [hw.2.1]
    exact of_basis valid hw b
  have own := sorted
  rw [hw.2.1] at own
  have sep : Separates (Context.make x host) w.M := separates valid hw b.tokens
  have eqs : Equations (Context.make x host) w.M := indexes valid hw
  exact ⟨Contribution.local_sound valid hw b sorted, norm.sources sorted,
    Contribution.prunes b sep eqs own, Contribution.trap valid hw b sorted,
    Contribution.common valid hw b sorted, Contribution.peerImage valid hw b sorted,
    Contribution.splits b sep eqs hw.2.1 own⟩

end KoreLean.Exec

namespace KoreLean.Backend
open Builtin Exec
variable {b : Backend} {x : Request} {std : Standard}

theorem Sound.basis (h : b.Sound) (ok : b.Supports std) (valid : P1.Answerable x)
    (w : Frame) (hw : w.Realizes std x) :
    Normalize.Basis (Context.make x (b.host x)) w.M :=
  Normalize.Basis.of_plugin valid hw (h.plugin x) (h.spec valid hw (ok.laws hw))
    (h.words (ok.laws hw)) (h.floats (ok.laws hw)) (h.tokens (ok.laws hw))
    (TokenFacts.of_scalars (h.tokens (ok.laws hw)) (h.hookless (ok.laws hw))
      (h.vars (ok.laws hw)) hw.2.2.1)

theorem Sound.prepared (h : b.Sound) (ok : b.Supports std) (valid : P1.Answerable x) :
    ∀ step, prepare x (b.host x) = .ok step → StepSound std x step :=
  Sweep.prepared valid (Sweep.valid_of_basis valid (h.basis ok valid))

theorem t1 (b : Backend) (k : Catalogue) : Obligations.T1 k.withSourceValidity b.evaluate :=
  Exec.t1_source k b.host

theorem t2 (b : Backend) : Obligations.T2 b.evaluate :=
  Exec.t2 b.host

theorem unique {a d : End} (ha : Answers b.evaluate x a) (hd : Answers b.evaluate x d) :
    a = d :=
  Exec.answer_unique (host := b.host) (x := x) ha hd

end KoreLean.Backend
