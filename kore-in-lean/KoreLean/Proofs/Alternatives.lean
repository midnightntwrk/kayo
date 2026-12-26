import KoreLean.Interpreter.Alternatives
import KoreLean.Proofs.Backend
import KoreLean.Proofs.Normalize

namespace KoreLean.Exec.Conflict
open Guards Normalize

variable {ctx : Context} {M : Model} {h : Head} {ps : List Pat}
  {s : KSort} {p a : Pat} {eqn : Equation} {cap : Nat} {e : Witness}

/-- A peer is a valid consequence even when another equation was
    selected for the main execution. This uses the same priority checks
    and freshly instantiated premise as the main reducer. -/
theorem one_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (typed : Checked ctx.sig [] s (.app h ps))
    (law : Justified ctx.sig M eqn) (seen : one ctx h ps cap eqn = some a) :
    Replaces ctx.sig M s (.app h ps) a := by
  unfold one at seen
  obtain ⟨rhs, reduced, out⟩ := Option.bind_eq_some_iff.mp seen
  have same : ctx.normalize (ctx.retain (.app h ps) rhs) = a := Option.some.inj out
  subst a
  have guarded := guardDepth b sep eqs {} cap ({} : Limits).guardDepth
  have applied := reduce b sep guarded typed law reduced
  exact applied.trans (Normalize.normalize b sep eqs _ _ applied.checked)

theorem alternatives_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (typed : Checked ctx.sig [] s (.app h ps))
    (seen : a ∈ alternatives ctx h ps) : Replaces ctx.sig M s (.app h ps) a := by
  unfold alternatives at seen
  dsimp only at seen
  by_cases openCall : (!(Pat.app h ps).closed && ctx.groundMode) = true
  · rw [ite_eq_left openCall] at seen
    cases List.mem_singleton.mp seen
    exact .refl typed
  rw [ite_eq_right openCall] at seen
  rcases List.mem_cons.mp seen with rfl | rest
  · exact .refl typed
  rcases List.mem_cons.mp rest with rfl | peers
  · exact Normalize.normalize b sep eqs _ _ typed
  cases found : ctx.info.equations[h.name]? with
  | none =>
    rw [found] at peers
    exact False.elim (List.not_mem_nil peers)
  | some group =>
    rw [found] at peers
    obtain ⟨g, mem, hit⟩ := List.mem_filterMap.mp peers
    exact one_sound b sep eqs typed (eqs.normal _ _ found _ mem) hit

theorem part_of_union (p : Pat) {q : Pat} (typed : Checked ctx.sig [] s p)
    (mem : q ∈ parts p) (ρ : Valuation M) :
    Checked ctx.sig [] s q ∧ Included (M.denotes ρ q) (M.denotes ρ p) := by
  cases p with
  | bin o t l r =>
    cases o with
    | disj =>
      have same : t = s := Option.some.inj typed.1
      subst t
      rw [parts] at mem
      rcases List.mem_append.mp mem with left | right
      · obtain ⟨ok,sub⟩ := part_of_union _ typed.binary.1 left ρ
        exact ⟨ok,fun z hz => Or.inl (sub z hz)⟩
      · obtain ⟨ok,sub⟩ := part_of_union _ typed.binary.2 right ρ
        exact ⟨ok,fun z hz => Or.inr (sub z hz)⟩
    | _ => simp [parts] at mem; subst q; exact ⟨typed,fun _ h => h⟩
  | _ => simp [parts] at mem; subst q; exact ⟨typed,fun _ h => h⟩

private theorem not_many (b : Basis ctx M) (sep : Separates ctx M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var)
    (typed : Checked ctx.sig [] s p) (value : Replaces ctx.sig M s p a)
    (oneValue : ctx.atMostOne p = true) (clash : many ctx a = true) : False := by
  obtain ⟨l,hl,hit⟩ := List.any_eq_true.mp clash
  obtain ⟨r,hr,apart⟩ := List.any_eq_true.mp hit
  obtain ⟨ml,il⟩ := List.mem_filter.mp hl
  obtain ⟨mr,ir⟩ := List.mem_filter.mp hr
  obtain ⟨left,subL⟩ := part_of_union _ value.checked ml ρ
  obtain ⟨right,subR⟩ := part_of_union _ value.checked mr ρ
  obtain ⟨u, hu⟩ := b.inhabited ρ sorted _ left.2 il
  obtain ⟨v, hv⟩ := b.inhabited ρ sorted _ right.2 ir
  have unique := b.atMostOne sorted typed oneValue
  rw [value.meaning ρ sorted] at unique
  have same : u = v := unique u v (subL _ hu) (subR _ hv)
  subst v
  rcases Bool.or_eq_true_iff.mp apart with lr | rl
  · exact sep s l r left right ρ sorted lr u hu hv
  · exact sep s r l right left ρ sorted rl u hv hu

private theorem against_impossible (b : Basis ctx M) (sep : Separates ctx M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var)
    (typed : Checked ctx.sig [] s p) {xs : List Pat}
    (all : ∀ q ∈ xs, Replaces ctx.sig M s p q)
    (member : a ∈ xs) (hit : against ctx p xs a = some e) : False := by
  have left := all _ member
  unfold against at hit
  split at hit
  next test =>
    obtain ⟨oneValue, clash⟩ := Bool.and_eq_true_iff.mp test
    exact not_many b sep sorted typed left oneValue clash
  next =>
    obtain ⟨q, found, _⟩ := Option.map_eq_some_iff.mp hit
    have right := all _ (List.mem_of_find?_eq_some found)
    have apart := List.find?_some found
    have eq := (left.meaning ρ sorted).symm.trans (right.meaning ρ sorted)
    exact distinct b sep left.checked right.checked apart ρ sorted
      (fun z => Iff.of_eq (congrFun eq z))

theorem inspect_impossible (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var)
    (observed : inspect ctx p = some e) : False := by
  cases p with
  | app h ps =>
    unfold inspect at observed
    have rest := observed
    cases out : ctx.sig.result? (.app h ps) with
    | none => simp [out] at rest
    | some t =>
      rw [out] at rest
      obtain ⟨checked, result⟩ := Written.after_guard rest
      have hp : Checked ctx.sig [] t (.app h ps) := Checked.of_patternOK out checked
      obtain ⟨q, mem, hit⟩ := List.exists_of_findSome?_eq_some result
      exact against_impossible b sep sorted hp
        (fun _ => alternatives_sound b sep eqs hp) mem hit
  | _ => contradiction

variable {backend : Backend} {std : Standard} {x : Request} {queries : List Pat}

/-- Sound at any set of queries. The query list is not assumed complete
    or reachable and no search result enters the argument. -/
theorem audit_sound (sound : backend.Sound) (laws : backend.Supports std)
    (found : audit (backend.host x) x queries = some e) : P1.Answerable x ∧ ¬ P3 std x := by
  unfold audit at found
  split at found
  next yes =>
    have valid := (P1.refusal_none x).mp (Option.isNone_iff_eq_none.mp yes)
    refine ⟨valid, ?_⟩
    rintro ⟨M, c, u, ext, lawful⟩
    let w : Frame := ⟨std, x.signature, c, M, u⟩
    have hw : w.Realizes std x := ⟨rfl, rfl, ext, lawful⟩
    have b := sound.basis laws valid w hw
    obtain ⟨s, _, known⟩ := valid.start_sort
    obtain ⟨z, _⟩ := b.model.nonempty s known
    obtain ⟨ρ, sorted⟩ := valuation_exists b.model KSort.var z
    obtain ⟨p, _, hit⟩ := List.exists_of_findSome?_eq_some found
    exact inspect_impossible b (separates valid hw b.tokens) (indexes valid hw) sorted hit
  · contradiction

theorem start_sound (sound : backend.Sound) (laws : backend.Supports std)
    (found : start (backend.host x) x = some e) : ¬ P3 std x :=
  (audit_sound sound laws found).2

end KoreLean.Exec.Conflict

namespace KoreLean.Exec
open Guards Normalize

variable {backend : Backend} {std : Standard} {x : Request} {r : Refutation}

private theorem put_self {M : Model} (η : Valuation M) (x : Var) : η.put x (η.elem x) = η := by
  cases η with
  | mk elem sets =>
    simp only [Valuation.put, Valuation.mk.injEq, and_true]
    funext y
    by_cases same : y = x
    · simp [same]
    · simp [same]

theorem opened_holds {M : Model} {sig : Signature} {z : M.Val} (p : Pat)
    (ok : Refute.opens sig p = true)
    (all : ∀ η : Valuation M, η.Sorted sig KSort.var → M.denotes η p z) :
    ∀ η : Valuation M, η.Sorted sig KSort.var → M.denotes η (Refute.opened p) z := by
  cases p with
  | bind b s x q =>
    cases b with
    | all =>
      rw [Refute.opens, Bool.and_eq_true] at ok
      rw [Refute.opened]
      apply opened_holds q ok.2
      intro η sorted
      have known : sig.sortOK [] (x.ty.subst KSort.var) = true := by
        rw [KSort.subst_id]; exact ok.1
      have here := (all η sorted).2 (η.elem x) (sorted x known).1
      rw [put_self] at here
      exact here
    | _ => exact all
  | _ => exact all

theorem spread_holds {M : Model} {σ : SortEnv} {ρ : Valuation M} {z : M.Val} {s : KSort}
    {q : Pat} (p : Pat) (left : M.denote σ ρ q z) (right : M.denote σ ρ p z) :
    M.denote σ ρ (Refute.spread s q p) z := by
  cases p with
  | bin o t a b =>
    cases o with
    | disj =>
      rw [Refute.spread]
      change M.denote σ ρ a z ∨ M.denote σ ρ b z at right
      change M.denote σ ρ (Refute.spread s q a) z ∨ M.denote σ ρ (Refute.spread s q b) z
      exact right.imp (spread_holds a left) (spread_holds b left)
    | _ => exact ⟨left, right⟩
  | _ => exact ⟨left, right⟩

theorem assertion_sound {sig : Signature} {M : Model} {c : Choice} {u : Formula → Nat}
    (text : ModelsText std sig c u M) {f : Formula} (mem : f ∈ sig.axioms)
    (ok : Refute.assertion sig f = true) : M.Satisfies sig f := by
  rcases Bool.or_eq_true_iff.mp ok with ordinary | copies
  · exact text.fact _ mem ordinary
  unfold Refute.duplicate at copies
  cases lhs : EquationOrder.lhs? f.body with
  | none => simp [lhs] at copies
  | some l =>
    simp only [lhs,Option.any_some] at copies
    let group := sig.axioms.filter (Refute.sameFamily l.head.name)
    let rank := EquationOrder.rank (std.unresolvedPriority c) u c
    have member : f ∈ group := List.mem_filter.mpr ⟨mem,by simp [Refute.sameFamily,lhs]⟩
    cases hit : (group.map rank).min? with
    | none =>
      have empty := List.min?_eq_none_iff.mp hit
      exact False.elim (List.not_mem_nil (empty ▸ List.mem_map_of_mem member : rank f ∈ []))
    | some n =>
      obtain ⟨picked,minimal⟩ := List.min?_eq_some_iff.mp hit
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp picked
      obtain ⟨seen,same⟩ := List.mem_filter.mp hg
      have check := List.all_eq_true.mp copies g seen
      simp only [same,Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at check
      obtain ⟨⟨⟨body,params⟩,active⟩,kept⟩ := check
      have sat : M.Satisfies sig g := by
        apply (text.sentences _ seen active (CellErratum.kept_of_retained kept)).satisfies
        rintro _ _ _ ⟨left,⟨found,_⟩,other,listed,sibling,⟨key,_⟩,lt,_,_,eq,_⟩
        rw [body,lhs] at found
        cases Option.some.inj found
        have name : sibling.head.name = l.head.name := by
          simpa [Head.subst] using congrArg Head.name eq
        have competitor : other ∈ group :=
          List.mem_filter.mpr ⟨listed,by simp [Refute.sameFamily,key,name]⟩
        exact (Int.not_lt_of_ge (minimal _ (List.mem_map_of_mem competitor))) lt
      simpa only [Model.Satisfies,body,params] using sat

/-- The written fact holds at the valuation that gives each variable its
    term's one element. -/
theorem instance_holds {ctx : Context} {M : Model} {c : Choice} {u : Formula → Nat}
    (b : Basis ctx M)
    (text : ModelsText std ctx.sig c u M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var)
    {i : Refute.Instance} (mem : i.law ∈ ctx.sig.axioms) (ok : i.valid ctx = true) :
    ∃ z, M.denotes ρ i.pattern z := by
  simp only [Refute.Instance.valid, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fact, source⟩, sort⟩, result⟩, bound⟩, schema⟩, chosen⟩, meet⟩, _⟩, _⟩ := ok
  have ground : GroundEnv ctx.sig i.law.params (fun _ => i.sort) := fun _ _ => sort
  cases ty : ctx.sig.result? i.law.body with
  | none => simp [ty] at result
  | some s =>
    have known : ctx.sig.sortOK [] (s.subst fun _ => i.sort) = true := by
      simpa [ty] using result
    have images : ∀ x p, i.assign x = some p →
        x.isSet = false ∧ p.closed = true ∧ p.binderKinds = true ∧
          ∃ v, M.carrier x.ty v ∧ M.denotes ρ p = (fun y => y = v) := by
      intro x p hit
      obtain ⟨pair, found, rfl⟩ := Option.map_eq_some_iff.mp hit
      have key : pair.1 = x := by simpa using List.find?_some found
      have each := List.all_eq_true.mp chosen pair (List.mem_of_find?_eq_some found)
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at each
      obtain ⟨⟨⟨⟨elem, closed⟩, single⟩, good⟩, at_⟩ := each
      subst key
      obtain ⟨v, hv⟩ := b.single ρ sorted pair.2 (Checked.of_patternOK at_ good).2 single
      refine ⟨elem, closed, P1.binderKinds_of_patternOK good, v, ?_,
        funext fun y => propext (hv y)⟩
      exact Model.Sorted.of_patternOK b.model good at_ sorted v ((hv v).mpr rfl)
    obtain ⟨η, hη, terms⟩ := Valuation.withTerms_of_singletons sorted images
    have moved : M.denotes ρ i.ground = M.denotes η i.schema :=
      terms.denotes (P1.binderKinds_of_patternOK schema)
    have valid : ∀ z, M.carrier (s.subst fun _ => i.sort) z → M.denotes ρ i.ground z := by
      intro z hz
      rw [moved]
      exact opened_holds i.source bound
        (fun ξ hξ => (assertion_sound text mem fact).instantiate source ty ground hξ z hz) η hη
    unfold Refute.Instance.met at meet
    unfold Refute.Instance.pattern
    cases at_ : i.meet with
    | none =>
      obtain ⟨z, hz⟩ := b.model.nonempty _ known
      exact ⟨z, valid z hz⟩
    | some pair =>
      obtain ⟨r, q⟩ := pair
      rw [at_] at meet
      simp only [Bool.and_eq_true, beq_iff_eq, ty, Option.any_some] at meet
      obtain ⟨⟨⟨inh, good⟩, sortq⟩, same⟩ := meet
      obtain ⟨z, hz⟩ := b.inhabited ρ sorted q (Checked.of_patternOK sortq good).2 inh
      have inside := Model.Sorted.of_patternOK b.model good sortq sorted z hz
      exact ⟨z, spread_holds _ hz (valid z (same ▸ inside))⟩

namespace Refute

variable {ctx : Context} {M : Model} {c : Choice} {u : Formula → Nat}
  {ρ : Valuation M} {s : KSort} {z : M.Val}

theorem forced (text : ModelsText std ctx.sig c u M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {p : Pat} (h : stated ctx s p = true) (hz : M.carrier s z) : M.denotes ρ p z := by
  obtain ⟨ok,mem⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨f,hf,h⟩ := List.any_eq_true.mp mem
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨fact,valid⟩,out⟩,rfl⟩ := h
  cases ty : ctx.sig.result? f.body with
  | none => simp [ty] at out
  | some t =>
    have same : (t.subst fun _ => s) = s := by simpa [ty] using out
    exact (assertion_sound text hf fact).instantiate valid ty (σ := fun _ => s)
      (fun _ _ => ok) sorted z (same.symm ▸ hz)

end Refute

theorem lapse_impossible {ctx : Context} {M : Model} {c : Choice} {u : Formula → Nat}
    (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (text : ModelsText std ctx.sig c u M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var)
    {i : Refute.Instance} (mem : i.law ∈ ctx.sig.axioms) (ok : i.lapses ctx = true) :
    False := by
  obtain ⟨good, void⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨z, here⟩ := instance_holds b text sorted mem good
  obtain ⟨typed, out⟩ := Bool.and_eq_true_iff.mp good
  have typed := (Bool.and_eq_true_iff.mp typed).2
  cases final : ctx.sig.result? i.pattern with
  | none => simp [final] at out
  | some t =>
    simp only [Bool.or_eq_true] at void
    rcases void with (broken | empty) | other
    · unfold Refute.Instance.broken at broken
      split at broken
      next u q v a d r eq =>
        rw [eq] at here final typed
        have same : q = t := Option.some.inj final
        subst t
        have cmp := (Checked.of_patternOK final typed).comparison
        have sort : v = u := Option.some.inj cmp.1.1
        subst v
        obtain ⟨left,right⟩ := cmp.1.binary
        simp only [Bool.and_eq_true] at broken
        obtain ⟨⟨⟨one,ia⟩,id⟩,dis⟩ := broken
        obtain ⟨l,hl⟩ := b.inhabited ρ sorted a left.2 ia
        obtain ⟨k,hk⟩ := b.inhabited ρ sorted d right.2 id
        have equal := b.atMostOne sorted cmp.2 one l k ((here.2 l).mp (.inl hl))
          ((here.2 k).mp (.inr hk))
        subst k
        rcases Bool.or_eq_true_iff.mp dis with ad | da
        · exact sep _ _ _ left right ρ sorted ad _ hl hk
        · exact sep _ _ _ right left ρ sorted da _ hk hl
      next u q a d _ eq =>
        rw [eq] at here final typed
        have same : q = t := Option.some.inj final
        subst t
        obtain ⟨left,right⟩ := (Checked.of_patternOK final typed).comparison
        exact distinct b sep left right broken ρ sorted here.2
      next u _ a eq =>
        rw [eq] at here
        simp only [Bool.and_eq_true,beq_iff_eq] at broken
        obtain ⟨⟨good,ty⟩,empty⟩ := broken
        have hp := Checked.of_patternOK ty good
        obtain ⟨v,hv⟩ := b.model.nonempty u (b.sort _ _ hp)
        have hit : M.denotes ρ a v := here.2 v (by simpa [KSort.subst_id] using hv)
        rw [(Normalize.normalize b sep eqs _ _ hp).meaning ρ sorted] at hit
        exact voidPattern_sound _ empty M KSort.var ρ v hit
      next => contradiction
    · have same := (Normalize.normalize b sep eqs t i.pattern
        (Checked.of_patternOK final typed)).meaning ρ sorted
      rw [same] at here
      exact voidPattern_sound _ empty M KSort.var ρ z here
    have bridge := (Bool.and_eq_true_iff.mp other).2
    unfold Refute.Instance.bridge at bridge
    split at bridge
    next u q a d e =>
      rw [e] at here final typed
      have same : q = t := Option.some.inj final
      subst t
      have left := (Checked.of_patternOK final typed).comparison.1
      obtain ⟨p,_,ok⟩ := List.any_eq_true.mp bridge
      split at ok
      next h =>
        simp only [Bool.and_eq_true,beq_iff_eq] at ok
        obtain ⟨⟨out,good⟩,peers⟩ := ok
        rcases Bool.or_eq_true_iff.mp peers with peers|direct
        case inr =>
          obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp direct
          obtain ⟨r,_,check⟩ := List.any_eq_true.mp rest
          simp only [Bool.and_eq_true,beq_iff_eq] at check
          obtain ⟨⟨⟨ty,valid⟩,second⟩,dis⟩ := check
          obtain ⟨v,hv⟩ := b.model.nonempty u (b.sort _ _ left)
          have hd := Refute.forced text sorted first hv
          have hr := Refute.forced text sorted second hv
          exact distinct b sep left (Checked.of_patternOK ty valid) dis ρ sorted fun y =>
            (here.2 y).trans (((hd.2 y).symm).trans (hr.2 y))
        simp only [Bool.and_eq_true,List.contains_iff_mem] at peers
        obtain ⟨mem,clash⟩ := peers
        obtain ⟨r,hr,dis⟩ := List.any_eq_true.mp clash
        have hp := Checked.of_patternOK out good
        have hd := Conflict.alternatives_sound b sep eqs hp mem
        have hl := Conflict.alternatives_sound b sep eqs hp hr
        have eq := (hd.meaning ρ sorted).symm.trans (hl.meaning ρ sorted)
        exact distinct b sep left hl.checked dis ρ sorted fun y =>
          (here.2 y).trans (Iff.of_eq (congrFun eq y))
      next => contradiction
    next => contradiction

namespace Refute

variable {ctx : Context} {M : Model} {c : Choice} {u : Formula → Nat}
  {ρ : Valuation M} {s : KSort} {z : M.Val}

private theorem cmp (op : CompareOp) {p q : Pat} {a b : M.Val}
    (hz : M.carrier s z) (left : ∀ y, M.denotes ρ p y ↔ y = a)
    (right : ∀ y, M.denotes ρ q y ↔ y = b) :
    M.denotes ρ (.cmp op s s p q) z ↔ a = b := by
  cases op with
  | eq =>
    change M.carrier (s.subst KSort.var) z ∧ SameRegion (M.denotes ρ p) (M.denotes ρ q) ↔ _
    rw [KSort.subst_id]
    constructor
    · exact fun h => (right a).mp ((h.2 a).mp ((left a).mpr rfl))
    · rintro rfl
      exact ⟨hz,fun y => (left y).trans (right y).symm⟩
  | mem =>
    change M.carrier (s.subst KSort.var) z ∧ (∃ y, M.denotes ρ p y ∧ M.denotes ρ q y) ↔ _
    rw [KSort.subst_id]
    simp [hz,left,right]

private theorem constant (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {a : Head}
    (ok : value ctx s (.app a []) = true) :
    ∃ v, M.carrier s v ∧ ∀ η y, M.denotes η (.app a []) y ↔ y = v := by
  simp only [value,vertex,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨ty,good⟩,_⟩,one⟩ := ok
  obtain ⟨v,hv⟩ := b.single ρ sorted _ (Checked.of_patternOK ty good).2 one
  refine ⟨v, Model.Sorted.of_patternOK b.model good ty sorted v ((hv v).mpr rfl), fun η y => ?_⟩
  exact Model.app_nullary.trans (Model.app_nullary.symm.trans (hv y))

def Unique (M : Model) (s : KSort) := ∀ a b, M.carrier s a → M.carrier s b → a = b

theorem limited (b : Basis ctx M) (text : ModelsText std ctx.sig c u M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {l : Limit} (ok : l.check ctx s = true) :
    Unique M s := by
  intro a d ha hd
  cases l with
  | pair x y op =>
    simp only [Limit.check,elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨tx,nx⟩,⟨ty,ny⟩⟩,ne⟩,law⟩ := ok
    have h := (forced text sorted law ha).2 a (by simpa [KSort.subst_id,tx] using ha)
    have h' := h.2 d (by simpa [KSort.subst_id,ty] using hd)
    exact (cmp op ha (fun _ => by simp [Model.denotes,Model.denote,nx,Valuation.put,ne])
      (fun _ => by simp [Model.denotes,Model.denote,ny,Valuation.put])).mp h'
  | term x op head =>
    simp only [Limit.check,elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨tx,nx⟩,one⟩,law⟩ := ok
    obtain ⟨v,_,hv⟩ := constant b sorted one
    have eq (y) (hy : M.carrier s y) : y = v := by
      have hit := (forced text sorted law ha).2 y (by simpa [KSort.subst_id,tx] using hy)
      exact (cmp op ha (fun _ => by simp [Model.denotes,Model.denote,nx,Valuation.put])
        (hv (ρ.put x y))).mp hit
    exact (eq _ ha).trans (eq _ hd).symm
  | cover head =>
    obtain ⟨one,law⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v,_,hv⟩ := constant b sorted one
    have eq (y) (hy : M.carrier s y) : y = v := by
      rcases forced text sorted law hy with hit | empty
      · exact (hv ρ y).mp hit
      · contradiction
    exact (eq _ ha).trans (eq _ hd).symm

theorem checkedAt_sound {p : Pat} (ok : checkedAt ctx s p = true) : Checked ctx.sig [] s p :=
  Checked.of_patternOK (eq_of_beq (Bool.and_eq_true_iff.mp ok).1) (Bool.and_eq_true_iff.mp ok).2

theorem guarded_impossible (b : Basis ctx M) (sep : Separates ctx M)
    (text : ModelsText std ctx.sig c u M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {d : Guarded} (ok : d.check ctx = true) : False := by
  obtain ⟨ex,ey,single,cover,law,l,r,dis⟩ := of_decide_eq_true ok
  obtain ⟨a,ha,atom⟩ := constant b sorted single
  obtain ⟨v,hv,point⟩ := constant b sorted (a := d.cover) (Bool.and_eq_true_iff.mp cover).1
  have one := limited b text sorted cover
  have cast : M.carrier (d.x.ty.subst KSort.var) a := by simpa [KSort.subst_id] using ha
  have inst := (forced text sorted law ha).2 a cast
  have eq := inst.2
  apply distinct b sep (checkedAt_sound l) (checkedAt_sound r) dis _ (sorted.put cast)
  suffices pred : M.denotes (ρ.put d.x a) (.cmp .eq d.x.ty d.x.ty (.var d.x)
      (.bin .conj d.x.ty (.app d.atom []) (.un .neg d.x.ty (.bind .ex d.x.ty d.y
        (.un .neg d.x.ty (.cmp .mem d.y.ty d.x.ty (.var d.y) (.app d.cover []))))))) a from
    (eq pred).2
  refine ⟨cast,fun z => ?_⟩
  rw [Model.elem_iff ex]
  constructor
  · intro hit
    simp [Valuation.put] at hit
    subst z
    refine ⟨(atom _ _).mpr rfl,cast,?_⟩
    rintro ⟨y,hy,_,no⟩
    rw [KSort.subst_id] at hy
    exact no ⟨cast,y,by simp [Model.denote,ey,Valuation.put],(point _ _).mpr (one y v hy hv)⟩
  · intro hit
    simpa [Valuation.put] using (atom _ _).mp hit.1

theorem collapse_impossible (b : Basis ctx M) (sep : Separates ctx M)
    (text : ModelsText std ctx.sig c u M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {w : Collapse} (ok : w.check ctx = true) : False := by
  obtain ⟨bound,excess⟩ := Bool.and_eq_true_iff.mp ok
  have unique := limited b text sorted bound
  obtain ⟨z,hz⟩ := b.model.nonempty w.sort (by
    cases e : w.bound <;> simp only [e,Limit.check,stated,Bool.and_eq_true] at bound <;> exact bound.2.1)
  cases e : w.excess with
  | notAll v op head =>
    simp only [e,Excess.check,elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at excess
    obtain ⟨⟨⟨ty,nv⟩,one⟩,law⟩ := excess
    obtain ⟨a,ha,hv⟩ := constant b sorted one
    apply (forced text sorted law hz).2
    refine ⟨by simpa [KSort.subst_id] using hz,fun y hy => ?_⟩
    exact (cmp op hz (fun _ => by simp [Model.denotes,Model.denote,nv,Valuation.put])
      (hv (ρ.put v y))).mpr (unique y a (by simpa [KSort.subst_id,ty] using hy) ha)
  | apart x y =>
    simp only [e,Excess.check,elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at excess
    obtain ⟨⟨⟨tx,nx⟩,⟨ty,ny⟩⟩,law⟩ := excess
    obtain ⟨a,ha,d,hd,_,no⟩ := forced text sorted law hz
    have eq := unique a d (by simpa [KSort.subst_id,tx] using ha) (by simpa [KSort.subst_id,ty] using hd)
    subst d
    apply no
    exact (cmp (a := a) .eq hz (fun _ => by simp [Model.denotes,Model.denote,nx,Valuation.put])
      (fun _ => by simp [Model.denotes,Model.denote,ny,Valuation.put])).mpr rfl
  | denied x y op =>
    simp only [e,Excess.check,elemVar,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at excess
    obtain ⟨⟨⟨tx,nx⟩,⟨ty,ny⟩⟩,law⟩ := excess
    apply (forced text sorted law hz).2
    refine ⟨by simpa [KSort.subst_id] using hz,fun a ha => ⟨by simpa [KSort.subst_id] using hz,fun d hd => ?_⟩⟩
    have eq := unique a d (by simpa [KSort.subst_id,tx] using ha) (by simpa [KSort.subst_id,ty] using hd)
    subst d
    exact (cmp (a := a) op hz (fun _ => by simp [Model.denotes,Model.denote,nx,Valuation.put])
      (fun _ => by simp [Model.denotes,Model.denote,ny,Valuation.put])).mpr rfl
  | inverse v f p a d =>
    simp only [e,Excess.check,vertex,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at excess
    obtain ⟨⟨⟨⟨⟨⟨nv,⟨⟨ta,ca⟩,ia⟩⟩,⟨⟨td,cd⟩,id⟩⟩,dis⟩,cp⟩,tp⟩,law⟩ := excess
    have left := Checked.of_patternOK ta ca
    have right := Checked.of_patternOK td cd
    obtain ⟨l,hl⟩ := b.inhabited ρ sorted _ left.2 ia
    obtain ⟨r,hr⟩ := b.inhabited ρ sorted _ right.2 id
    have via (y) (hy : M.carrier v.ty y) : ∀ t, M.rel (f.subst KSort.var) [z] t ↔ t = y := by
      have hs : (ρ.put v y).Sorted ctx.sig KSort.var := sorted.put (by simpa [KSort.subst_id] using hy)
      have rel : ∀ t, M.denotes (ρ.put v y) (.app f [p]) t ↔ t = y := fun t =>
        ((forced text hs law hy).2 t).trans (by simp [Model.denote,nv,Valuation.put])
      obtain ⟨k,hk,hf⟩ := Model.app_unary.mp ((rel y).mpr rfl)
      have eq := unique k z (Model.Sorted.of_patternOK b.model cp tp hs k hk) hz
      subst k
      intro t
      constructor
      · exact fun h => (rel t).mp (Model.app_unary.mpr ⟨z,hk,h⟩)
      · rintro rfl; exact hf
    have eq := (via r (Model.Sorted.of_patternOK b.model cd td sorted _ hr) l).mp
      ((via l (Model.Sorted.of_patternOK b.model ca ta sorted _ hl) l).mpr rfl)
    subst r
    rcases Bool.or_eq_true_iff.mp dis with lt | gt
    · exact sep _ _ _ left right ρ sorted lt _ hl hr
    · exact sep _ _ _ right left ρ sorted gt _ hr hl

private theorem quantified_impossible (b : Basis ctx M) (sep : Separates ctx M)
    (eqs : Equations ctx M) (text : ModelsText std ctx.sig c u M)
    (ext : ExtendsReadings c ctx.readings) (sorted : ρ.Sorted ctx.sig KSort.var)
    {q : Quantified} (ok : q.check ctx = true) : False := by
  simp only [Quantified.check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mem,active⟩,ret⟩,direct⟩,good⟩,ty⟩,out⟩,shape⟩,elem⟩,kind⟩,bound⟩,empty⟩,tail⟩ := ok
  obtain ⟨f,hf,eq⟩ := List.any_eq_true.mp mem
  have sat := (text.sentences q.law (of_decide_eq_true eq ▸ hf) active
    (CellErratum.kept_of_retained ret)).direct ext direct
  obtain ⟨z,hz⟩ := b.model.nonempty _ ty
  have holds : M.denotes ρ q.shape z := by
    rw [← shape]
    cases result : ctx.sig.result? q.law.body with
    | none => simp [result] at out
    | some t =>
      have same : t.subst (fun _ => q.sort) = q.sort := by simpa [result] using out
      exact sat.instantiate good result (fun _ _ => ty) sorted _ (same.symm ▸ hz)
  have deny {p : Pat} (check : Quantified.empty ctx q.sort p = true) :
      ¬ M.denotes ρ p z := by
    simp only [Quantified.empty,Bool.and_eq_true,beq_iff_eq] at check
    obtain ⟨⟨cp,tp⟩,void⟩ := check
    rw [(Normalize.normalize b sep eqs _ _ (Checked.of_patternOK tp cp)).meaning ρ sorted]
    exact voidPattern_sound _ void M KSort.var ρ z
  have impossible : ¬ M.denotes ρ (.bind .ex q.sort q.binder q.body) z := by
    rintro ⟨y,hy,hit⟩
    rw [KSort.subst_id] at hy
    have unique := limited b text sorted bound
    obtain ⟨v,hv,single⟩ := constant b sorted (a := q.atom) (Bool.and_eq_true_iff.mp bound).1
    obtain rfl := unique v y hv hy
    have terms : ρ.WithTerms (ρ.put q.binder v) q.replace := by
      intro w
      unfold Valuation.ReplacesAt Quantified.replace
      rw [SortEnv.thenSubst_id,Var.subst_id]
      by_cases e : w = q.binder
      · subst w
        simp only [↓reduceIte]
        intro η
        funext z
        exact propext ((single η z).trans (by simp [Model.denote,elem,Valuation.put]))
      · simp only [e, ite_false]
        exact (Model.denote_var_put_other _ _ e _).symm
    apply deny empty
    rw [terms.denotes (P1.binderKinds_of_patternOK kind)]
    exact hit
  have top : M.carrier (q.sort.subst KSort.var) z := by simpa [KSort.subst_id] using hz
  unfold Quantified.shape at holds
  cases h : q.consequence with
  | none =>
    rw [h] at holds
    exact impossible (holds.2 top)
  | some d =>
    rw [h] at holds tail
    exact deny (p := d) tail (holds.2 ⟨top,impossible⟩)

end Refute

def AtMostTwo (M : Model) (s : KSort) : Prop :=
  ∀ a b c, M.carrier s a → M.carrier s b → M.carrier s c → a ≠ b → b ≠ c → a = c

theorem small_carrier {ctx : Context} {M : Model} {choice : Choice} {s : KSort}
    (tokens : Builtin.ScalarLaws ctx.sig M) (words : Builtin.MInt.Laws ctx.sig choice M)
    (ext : ExtendsReadings choice ctx.readings) (known : ctx.sig.sortOK [] s = true)
    {u : Formula → Nat} (text : ModelsText std ctx.sig choice u M)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var)
    (two : Refute.two ctx s = true) : AtMostTwo M s := by
  intro a b c ha hb hc ab bc
  simp only [Refute.two,Bool.or_eq_true] at two
  rcases two with (booleans | word) | written
  · obtain ⟨r⟩ := tokens.bools s known (eq_of_beq booleans)
    obtain ⟨i,rfl⟩ := (r.carrier a).mp ha
    obtain ⟨j,rfl⟩ := (r.carrier b).mp hb
    obtain ⟨k,rfl⟩ := (r.carrier c).mp hc
    change Bool at i j k
    cases i <;> cases j <;> cases k <;> first | rfl | exact False.elim (ab rfl) | exact False.elim (bc rfl)
  · obtain ⟨op⟩ := words.instances s 1 (Builtin.MInt.agreedWidth_sound ext (eq_of_beq word))
    obtain ⟨i,rfl⟩ := (op.rep.carrier a).mp ha
    obtain ⟨j,rfl⟩ := (op.rep.carrier b).mp hb
    obtain ⟨k,rfl⟩ := (op.rep.carrier c).mp hc
    change BitVec 1 at i j k
    have small : ∀ x y z : BitVec 1, x ≠ y → y ≠ z → x = z := by decide
    exact congrArg op.rep.encode (small i j k (fun e => ab (congrArg _ e)) (fun e => bc (congrArg _ e)))

  · obtain ⟨f,_,ok⟩ := List.any_eq_true.mp written
    cases hit : Refute.triplet f.body with
    | none => simp [hit] at ok
    | some vars =>
      obtain ⟨i,j,k⟩ := vars
      simp only [hit,Option.any_some,Refute.elemVar,Bool.and_eq_true,beq_iff_eq,
        Bool.not_eq_true',bne_iff_ne] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨ti,ni⟩,⟨tj,nj⟩⟩,⟨tk,nk⟩⟩,ij⟩,ik⟩,jk⟩,law⟩ := ok
      have first := (Refute.forced text sorted law ha).2 a (by simpa [ti,KSort.subst_id] using ha)
      have second := first.2 b (by simpa [tj,KSort.subst_id] using hb)
      have third := second.2 c (by simpa [tk,KSort.subst_id] using hc)
      rcases third with xy|yz|xz
      · apply False.elim
        apply ab
        simpa [Model.denote,nj,Valuation.put,jk] using
          (xy.2 a).mp (by simp [Model.denote,ni,Valuation.put,ij,ik])
      · apply False.elim
        apply bc
        simpa [Model.denote,nk,Valuation.put] using
          (yz.2 b).mp (by simp [Model.denote,nj,Valuation.put,jk])
      · simpa [Model.denote,nk,Valuation.put] using
          (xz.2 a).mp (by simp [Model.denote,ni,Valuation.put,ij,ik])

theorem Refute.Fork.meaning {ctx : Context} {M : Model} {c : Choice} {u : Formula → Nat}
    {ρ : Valuation M} (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (text : ModelsText std ctx.sig c u M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {d : Refute.Fork} {i : Refute.Instance} {p : Pat} (ok : d.assigns ctx i p = true) :
    Checked ctx.sig [] d.sort (ctx.normalize p) ∧
      SameRegion (M.denotes ρ d.lhs) (M.denotes ρ (ctx.normalize p)) := by
  simp only [Refute.Fork.assigns, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨shape,mem⟩,good⟩,cp⟩,tp⟩ := ok
  obtain ⟨f,hf,eq⟩ := List.any_eq_true.mp mem
  obtain ⟨_,here⟩ := instance_holds b text sorted (i := i) (of_decide_eq_true eq ▸ hf) good
  rw [shape] at here
  have norm := Normalize.normalize b sep eqs _ _ (Checked.of_patternOK tp cp)
  exact ⟨norm.checked,by rw [← norm.meaning ρ sorted]; exact (here.2 here.1).2⟩

namespace Refute

variable {ctx : Context} {M : Model} {s t : KSort} {p : Pat} {ρ : Valuation M}

theorem entire_sound {y : M.Val} (hy : M.carrier s y) (ok : entire s p = true) :
    M.denotes ρ p y := by
  induction p using Pat.rec (motive_2 := fun _ => True) <;> try trivial
  all_goals first | contradiction | skip
  case top t =>
    simp [entire] at ok
    subst t
    simpa [Model.denotes, Model.denote,KSort.subst_id] using hy
  case bin op _ _ _ ih ig =>
    cases op <;> try contradiction
    exact ⟨ih (Bool.and_eq_true_iff.mp ok).1,ig (Bool.and_eq_true_iff.mp ok).2⟩

theorem boundImage_impossible {c : Choice} {u : Formula → Nat}
    (b : Basis ctx M) (sep : Separates ctx M) (text : ModelsText std ctx.sig c u M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {d : BoundImage} (ok : d.check ctx = true) : False := by
  obtain ⟨ex,ey,ne,ew,ty,arg,target,rhs,dis,mem,eq⟩ := of_decide_eq_true ok
  have ht := checkedAt_sound target
  have hr := checkedAt_sound rhs
  obtain ⟨z,hz⟩ := b.model.nonempty _ (b.sort _ _ ht)
  obtain ⟨v,hv,_,w,hit,call⟩ := forced text sorted mem hz
  obtain ⟨a,y,cast,hy,rel⟩ := Model.app_binary.mp call
  obtain ⟨i,hi,inj⟩ := Model.app_unary.mp cast
  simp [Model.denote,ew,Valuation.put] at hy
  subst y
  have car := (b.sorted (sorted.put hv) (checkedAt_sound arg)).2 _ hi
  rw [ty] at hv
  let η := (ρ.put d.x i).put d.y v
  have good : η.Sorted ctx.sig KSort.var := (sorted.put car).put hv
  have lhs : M.denotes η (.app d.lhs [.app d.cast [.var d.x],.var d.y]) w := by
    refine Model.app_binary.mpr ⟨a,v,Model.app_unary.mpr ⟨i,?_,inj⟩,?_,rel⟩
    · simp [Model.denote,ex,Valuation.put,η,ne]
    · simp [Model.denote,ey,Valuation.put,η]
  have also : M.denotes η d.rhs w := ((forced text good eq hz).2 w).mp lhs
  have still : M.denotes η (.app d.target []) w := Model.app_nullary.mpr (Model.app_nullary.mp hit)
  rcases Bool.or_eq_true_iff.mp dis with lt|gt
  · exact sep _ _ _ ht hr η good lt _ still also
  · exact sep _ _ _ hr ht η good gt _ also still

theorem deadArgument_impossible {c : Choice} {u : Formula → Nat}
    (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (text : ModelsText std ctx.sig c u M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {d : DeadArgument} (ok : d.check ctx = true) : False := by
  obtain ⟨mem,active,keep,g,l,r,dis,arg,pat,sort,ty,shape,rhs,live⟩ := of_decide_eq_true ok
  obtain ⟨f,member,same⟩ := List.any_eq_true.mp mem
  have listed : d.law ∈ ctx.sig.axioms := of_decide_eq_true same ▸ member
  have empty (σ : SortEnv) (η : Valuation M) (z : M.Val)
      (hit : M.denote σ η (.bin .conj d.input (.dv d.input d.a) (.dv d.input d.b)) z) : False := by
    have L : M.denotes ρ (.dv d.input d.a) z := by
      simpa [Model.denote,Model.denotes,KSort.subst_ground σ _ g,KSort.subst_id] using hit.1
    have R : M.denotes ρ (.dv d.input d.b) z := by
      simpa [Model.denote,Model.denotes,KSort.subst_ground σ _ g,KSort.subst_id] using hit.2
    rcases Bool.or_eq_true_iff.mp dis with lt|gt
    · exact sep _ _ _ (checkedAt_sound l) (checkedAt_sound r) ρ sorted lt _ L R
    · exact sep _ _ _ (checkedAt_sound r) (checkedAt_sound l) ρ sorted gt _ R L
  have sat : M.Satisfies ctx.sig d.law := by
    apply (text.sentences _ listed active (CellErratum.kept_of_retained keep)).satisfies
    rintro σ η z ⟨lhs,⟨found,_⟩,earlier⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,vs,args,_⟩ := earlier
    rw [found] at arg
    cases e : lhs.args with
    | nil => simp [e] at arg
    | cons a as =>
      simp [e] at arg
      subst a
      rw [e] at args
      obtain ⟨i,_,_,hit,_⟩ := args
      exact empty σ η i hit
  cases out : ctx.sig.result? d.law.body with
  | none => simp [out] at ty
  | some t =>
    have same : (t.subst fun _ => d.sort) = d.sort := by simpa [out] using ty
    have inc := sat.instantiate pat out (σ := fun _ => d.sort) (fun _ _ => sort) sorted
    rw [same,beq_iff_eq.mp shape] at inc
    obtain ⟨z,hz⟩ := b.model.nonempty _ sort
    have top : M.carrier (d.sort.subst KSort.var) z := by simpa [KSort.subst_id] using hz
    have norm := Normalize.normalize b sep eqs _ _ (checkedAt_sound rhs)
    obtain ⟨w,hit⟩ := b.inhabited ρ sorted _ norm.checked.2 live
    rw [← norm.meaning ρ sorted] at hit
    obtain ⟨i,_,bad,_⟩ := Model.app_binary.mp ((((inc z hz).2 top).2 w).mpr hit)
    exact empty _ _ i bad

theorem offDiagonal_impossible {c : Choice} {u : Formula → Nat}
    (b : Basis ctx M) (sep : Separates ctx M) (text : ModelsText std ctx.sig c u M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {d : OffDiagonal} (ok : d.check ctx = true) : False := by
  simp only [OffDiagonal.check,vertex,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨elem,ty⟩,inj⟩,prof⟩,l⟩,r⟩,⟨⟨out,pat⟩,live⟩⟩,diff⟩,away⟩,law⟩ := ok
  have left := checkedAt_sound l
  have right := checkedAt_sound r
  have far : ∀ {p}, Checked ctx.sig [] d.sort p → Conflict.disjoint ctx d.base p = true →
      ∀ z, M.denotes ρ d.base z → M.denotes ρ p z → False := by
    intro p hp dis z a h
    rcases Bool.or_eq_true_iff.mp dis with lt|gt
    · exact sep _ _ _ left hp ρ sorted lt _ a h
    · exact sep _ _ _ hp left ρ sorted gt _ h a
  have outer := Checked.of_patternOK out pat
  obtain ⟨z,hz⟩ := b.inhabited ρ sorted _ outer.2 live
  have inside := Model.Sorted.of_patternOK b.model pat out sorted _ hz
  rcases forced text sorted law inside with hit | ⟨v,hv,app⟩
  · exact far outer away z hit hz
  obtain ⟨a,b',ha,hb,rel⟩ := Model.app_binary.mp hz
  obtain ⟨i,j,hi,hj,pair⟩ := Model.app_binary.mp app
  simp only [Model.denote,elem,Bool.false_eq_true,ite_false,Valuation.put,beq_self_eq_true,ite_true] at hi hj
  subst i j
  obtain ⟨_,_,ground,_⟩ := P1.checked_app outer.2 outer.1
  have ca := (b.sorted sorted left).2 _ ha
  have cb := (b.sorted sorted right).2 _ hb
  rw [ty,KSort.subst_id] at hv
  rw [KSort.subst_id] at ca cb
  rw [Head.subst_id] at rel pair
  have eq := b.injective ⟨d.head,[d.sort,d.sort],d.sort⟩ ⟨prof,ground⟩ inj [a,b'] [v,v]
    ⟨ca,cb,trivial⟩ ⟨hv,hv,trivial⟩ z rel pair
  cases eq
  exact far right diff _ ha hb

theorem image_impossible (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) (checked : checkedAt ctx t p = true)
    (live : ctx.inhabited (ctx.normalize p) = true)
    (sub : ∀ y, M.denotes ρ p y → ∃ q, checkedAt ctx t q = true ∧
      Conflict.disjoint ctx (ctx.normalize p) (ctx.normalize q) = true ∧ M.denotes ρ q y) :
    False := by
  have l := Normalize.normalize b sep eqs _ _ (checkedAt_sound checked)
  obtain ⟨y,hy⟩ := b.inhabited ρ sorted _ l.checked.2 live
  obtain ⟨q,hq,dis,h⟩ := sub y (by rw [l.meaning ρ sorted]; exact hy)
  have r := Normalize.normalize b sep eqs _ _ (checkedAt_sound hq)
  rw [r.meaning ρ sorted] at h
  rcases Bool.or_eq_true_iff.mp dis with a|a
  · exact sep _ _ _ l.checked r.checked ρ sorted a _ hy h
  · exact sep _ _ _ r.checked l.checked ρ sorted a _ h hy

theorem diagonal_impossible (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {d : Diagonal} (ok : d.check ctx = true) : False := by
  simp only [Diagonal.check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨whole,arg⟩,a⟩,r⟩,live⟩,apart⟩ := ok
  apply image_impossible b sep eqs sorted a live
  intro y h
  obtain ⟨i,j,hi,hj,rel⟩ := Model.app_binary.mp h
  have inside := (b.sorted sorted (checkedAt_sound arg)).2 i hi
  rw [KSort.subst_id] at inside
  exact ⟨_,r,apart,Model.app_binary.mpr ⟨i,j,entire_sound inside whole,hj,rel⟩⟩

theorem fiber_impossible (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {d : Fiber} (ok : d.check ctx = true)
    (enum : ctx.enumerate? d.input = some d.cover →
      ∀ z, M.carrier d.input z → M.unionOf ρ d.cover z) : False := by
  simp only [Fiber.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨list,arg⟩,p⟩,live⟩,denied⟩ := ok
  apply image_impossible b sep eqs sorted p live
  intro y h
  obtain ⟨i,hi,rel⟩ := Model.app_unary.mp h
  have inside := (b.sorted sorted (checkedAt_sound arg)).2 i hi
  rw [KSort.subst_id] at inside
  obtain ⟨q,mem,hq⟩ := enum list i inside
  obtain ⟨check,apart⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp denied _ mem)
  exact ⟨_,check,apart,Model.app_unary.mpr ⟨i,hq,rel⟩⟩

theorem division_impossible {c : Choice} (ext : ExtendsReadings c ctx.readings)
    (attrs : AttributeLaws ctx.sig c M) (words : Builtin.MInt.Laws ctx.sig c M)
    {d : Division} (ok : d.check ctx = true) : False := by
  obtain ⟨mem,len,sorts,op,key,fn,total,width,sel⟩ := of_decide_eq_true ok
  have decl : Declared ctx.sig d.decl ⟨d.head,[d.sort,d.sort],d.sort⟩ :=
    ⟨mem,len,sorts,op.symm⟩
  obtain ⟨ops⟩ := words.instances _ _ (Builtin.MInt.agreedWidth_sound ext width)
  let zero := ops.rep.encode (0 : BitVec d.width)
  have hz : M.carrier d.sort zero := (ops.rep.carrier _).mpr ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := (attrs.totalFunction decl (.inl fn) total).1 [zero,zero] ⟨hz,hz,trivial⟩
  exact ops.zeroDivisor (ext _ _ sel) .udiv _ ⟨_,decl,key⟩ rfl 0 y hy

end Refute

theorem Refute.writtenDisjoint_sound {ctx : Context} {M : Model} {ρ : Valuation M}
    (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {s : KSort} {p q : Pat}
    (right : Checked ctx.sig [] s q) (dis : writtenDisjoint ctx s p q = true)
    {z} (hp : M.denotes ρ p z) (hq : M.denotes ρ q z) : False := by
  unfold writtenDisjoint at dis
  split at dis
  next h a c =>
    obtain ⟨_,_,hit⟩ := List.any_eq_true.mp dis
    split at hit
    next _ _ _ x y _ _ =>
      obtain ⟨ne,ex,ey,closed,ta,tc,law⟩ := of_decide_eq_true hit
      obtain ⟨i,j,hi,hj,rel⟩ := Model.app_binary.mp hp
      let η := (ρ.put x i).put y j
      have good : η.Sorted ctx.sig KSort.var :=
        (sorted.put ((b.sorted sorted (Refute.checkedAt_sound ta)).inside i hi)).put
          ((b.sorted sorted (Refute.checkedAt_sound tc)).inside j hj)
      have car := (b.sorted sorted right).inside _ hq
      rw [KSort.subst_id] at car
      apply (b.stated _ _ law η good z car).2
      refine ⟨Model.app_binary.mpr ⟨i,j,?_,?_,rel⟩,?_⟩
      · simp [Model.denote,ex,Valuation.put,η,ne]
      · simp [Model.denote,ey,Valuation.put,η]
      · rw [Model.denote_closed _ _ ρ (P1.binderKinds_of_nodes right.2) closed]
        exact hq
    next => contradiction
  next => contradiction

theorem Refute.coincidence_impossible {ctx : Context} {M : Model} {c : Choice} {u : Formula → Nat}
    {ρ : Valuation M} (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (text : ModelsText std ctx.sig c u M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {d : Refute.Coincidence} (ok : d.check ctx = true) : False := by
  have live {p : Pat} (test : Refute.living ctx d.sort p = true) :
      Checked ctx.sig [] d.sort p ∧ Inhabits (M.denotes ρ p) := by
    simp only [Refute.living,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at test
    obtain ⟨⟨ty,good⟩,raw|norm⟩ := test
    · have hp := Checked.of_patternOK ty good
      exact ⟨hp,b.inhabited ρ sorted _ hp.2 raw⟩
    · have hp := Checked.of_patternOK ty good
      have same := Normalize.normalize b sep eqs _ _ hp
      refine ⟨hp,?_⟩
      rw [same.meaning ρ sorted]
      exact b.inhabited ρ sorted _ same.checked.2 norm
  simp only [Refute.Coincidence.check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨dis,l⟩,r⟩,reason⟩ := ok
  obtain ⟨left,y,hy⟩ := live l
  obtain ⟨right,z,hz⟩ := live r
  have also : M.denotes ρ d.right y := by
    split at reason
    · rw [(Normalize.normalize b sep eqs _ _ right).meaning ρ sorted,← beq_iff_eq.mp reason,
        ← (Normalize.normalize b sep eqs _ _ left).meaning ρ sorted]
      exact hy
    · have one := Refute.limited b text sorted reason
      rw [← KSort.subst_id d.sort] at one
      rw [one y z ((b.sorted sorted left).2 _ hy) ((b.sorted sorted right).2 _ hz)]
      exact hz
  rcases Bool.or_eq_true_iff.mp dis with pair|written
  case inr => exact Refute.writtenDisjoint_sound b sorted right written hy also
  rcases Bool.or_eq_true_iff.mp pair with lt|gt
  · exact sep _ _ _ left right ρ sorted lt _ hy also
  · exact sep _ _ _ right left ρ sorted gt _ also hy

theorem odd_impossible {ctx : Context} {M : Model} {c : Choice} {u : Formula → Nat} {ρ : Valuation M} {s : KSort}
    (b : Basis ctx M) (sep : Separates ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (text : ModelsText std ctx.sig c u M) (eqs : Equations ctx M)
    (two : AtMostTwo M s) (last p : Pat) (path : List Pat) (z : M.Val)
    (hl : Checked ctx.sig [] s last) (hp : Checked ctx.sig [] s p)
    (endAt : M.denotes ρ last z) (startAt : M.denotes ρ p z)
    (walk : Refute.odd ctx s last p path = true) : False := by
  have ne {i j : Pat} {u v : M.Val} (hi : Checked ctx.sig [] s i) (hj : Checked ctx.sig [] s j)
      (a : M.denotes ρ i u) (d : M.denotes ρ j v) (dis : Conflict.disjoint ctx i j = true) : u ≠ v := by
    rintro rfl
    rcases Bool.or_eq_true_iff.mp dis with l | r
    · exact sep s i j hi hj ρ sorted l u a d
    · exact sep s j i hj hi ρ sorted r u d a
  match path with
  | [] =>
    rcases Bool.or_eq_true_iff.mp walk with edge | clause
    · exact ne hp hl startAt endAt edge rfl
    obtain ⟨_,_,ok⟩ := List.any_eq_true.mp clause
    split at ok
    next _ _ a _ d _ =>
      simp only [Refute.vertex, Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨ta,ca⟩,_⟩,⟨⟨td,cd⟩,_⟩⟩,na⟩,nd⟩,law⟩ := ok
      have hz := (b.sorted sorted hp).2 z startAt
      rw [KSort.subst_id] at hz
      have transfer {i j : Pat} (hi : Checked ctx.sig [] s i)
          (eq : Refute.names ctx s i j = true) (hit : M.denotes ρ j z) : M.denotes ρ i z := by
        rcases Bool.or_eq_true_iff.mp eq with same | fact
        · rw [(Normalize.normalize b sep eqs _ _ hi).meaning ρ sorted,beq_iff_eq.mp same]
          exact hit
        · exact ((Refute.forced text sorted fact hz).2 z).mpr hit
      rcases Refute.forced text sorted law hz with l | r
      · apply l.2
        exact transfer (Checked.of_patternOK ta ca) na startAt
      · apply r.2
        exact transfer (Checked.of_patternOK td cd) nd endAt
    next => contradiction
  | [_] => contradiction
  | i :: j :: rest =>
    simp only [Refute.odd,Refute.vertex,Bool.and_eq_true,beq_iff_eq] at walk
    obtain ⟨⟨⟨⟨⟨⟨ti,ci⟩,ai⟩,⟨⟨tj,cj⟩,aj⟩⟩,di⟩,dj⟩,tail⟩ := walk
    have hi := Checked.of_patternOK ti ci
    have hj := Checked.of_patternOK tj cj
    obtain ⟨u,hu⟩ := b.inhabited ρ sorted _ hi.2 ai
    obtain ⟨v,hv⟩ := b.inhabited ρ sorted _ hj.2 aj
    have known := two z u v
    rw [← KSort.subst_id s] at known
    have eq := known ((b.sorted sorted hp).2 z startAt) ((b.sorted sorted hi).2 u hu)
      ((b.sorted sorted hj).2 v hv) (ne hp hi startAt hu di) (ne hi hj hu hv dj)
    subst v
    exact odd_impossible b sep sorted text eqs two last j rest z hl hj endAt hv tail

/-- The recorded cause is checked against the request's own context.
    Its citation set plays no part in the contradiction. -/
theorem cause_sound (sound : backend.Sound) (laws : backend.Supports std)
    (valid : P1.Answerable x) {cause : Refute.Cause}
    (seen : cause.Seen (Context.make x (backend.host x))) : ¬ P3 std x := by
  rintro ⟨M, c, u, ext, lawful⟩
  let w : Frame := ⟨std, x.signature, c, M, u⟩
  have hw : w.Realizes std x := ⟨rfl, rfl, ext, lawful⟩
  have b := sound.basis laws valid w hw
  obtain ⟨s, _, known⟩ := valid.start_sort
  obtain ⟨z, _⟩ := b.model.nonempty s known
  obtain ⟨ρ, sorted⟩ := valuation_exists b.model KSort.var z
  have sep := separates valid hw b.tokens
  have eqs := indexes (host := backend.host x) valid hw
  cases cause with
  | guarded d => exact Refute.guarded_impossible b sep lawful.text sorted seen
  | boundImage d => exact Refute.boundImage_impossible b sep lawful.text sorted seen
  | deadArgument d => exact Refute.deadArgument_impossible b sep eqs lawful.text sorted seen
  | offDiagonal d => exact Refute.offDiagonal_impossible b sep lawful.text sorted seen
  | diagonal d => exact Refute.diagonal_impossible b sep eqs sorted seen
  | division d => exact Refute.division_impossible ext lawful.text.attributes (sound.words (laws.laws hw)) seen
  | fiber d =>
    apply Refute.fiber_impossible b sep eqs sorted seen
    intro hit v hv
    exact ((Context.enumerate_sound valid hw sorted hit).2 v).mp hv
  | coincide d => exact Refute.coincidence_impossible b sep eqs lawful.text sorted seen
  | quantified d => exact Refute.quantified_impossible b sep eqs lawful.text ext sorted seen
  | fork d =>
    obtain ⟨both,dis⟩ := Bool.and_eq_true_iff.mp seen
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨left,hl⟩ := Refute.Fork.meaning b sep eqs lawful.text sorted l
    obtain ⟨right,hr⟩ := Refute.Fork.meaning b sep eqs lawful.text sorted r
    exact distinct b sep left right dis ρ sorted fun z => (hl z).symm.trans (hr z)
  | collision d =>
    simp only [Refute.Cause.Seen, Refute.Cause.check, Refute.Collision.check, Refute.vertex,
      Bool.and_eq_true, beq_iff_eq] at seen
    obtain ⟨⟨⟨⟨⟨ta,ca⟩,live⟩,⟨⟨td,cd⟩,_⟩⟩,dis⟩,same⟩ := seen
    have left := Checked.of_patternOK ta ca
    have right := Checked.of_patternOK td cd
    obtain ⟨l,hl⟩ := b.inhabited ρ sorted _ left.2 live
    have hr : M.denotes ρ d.right l := by
      rw [(Normalize.normalize b sep eqs _ _ right).meaning ρ sorted, ← same,
        ← (Normalize.normalize b sep eqs _ _ left).meaning ρ sorted]
      exact hl
    rcases Bool.or_eq_true_iff.mp dis with lt | gt
    · exact sep _ _ _ left right ρ sorted lt _ hl hr
    · exact sep _ _ _ right left ρ sorted gt _ hr hl
  | emptyArg d =>
    simp only [Refute.Cause.Seen,Refute.Cause.check,Refute.EmptyArg.check,Refute.vertex,
      Bool.and_eq_true,beq_iff_eq] at seen
    obtain ⟨⟨set,⟨⟨ty,good⟩,live⟩⟩,law⟩ := seen
    let η : Valuation M := ⟨ρ.elem,fun _ _ => False⟩
    have hs : η.Sorted x.signature KSort.var := fun v hv =>
      ⟨(sorted v hv).1,fun _ bad => False.elim bad⟩
    obtain ⟨a,ha⟩ := b.inhabited η hs _ (Checked.of_patternOK ty good).2 live
    have inside := Model.Sorted.of_patternOK b.model good ty hs a ha
    have top : M.carrier (d.sort.subst KSort.var) a := by simpa [KSort.subst_id] using inside
    have eq := (Refute.forced lawful.text hs law inside).2 top
    obtain ⟨v,hv,_⟩ := Model.app_unary.mp ((eq.2 a).mpr ⟨ha,top⟩)
    simp [Model.denote,set,η] at hv
  | collapse d => exact Refute.collapse_impossible b sep lawful.text sorted seen
  | temporal d =>
    simp only [Refute.Cause.Seen,Refute.Cause.check,Refute.Next.check,Refute.vertex,
      Bool.and_eq_true,beq_iff_eq] at seen
    obtain ⟨⟨⟨⟨⟨⟨ta,ca⟩,live⟩,td⟩,cd⟩,law⟩,bad⟩ := seen
    have left := Checked.of_patternOK ta ca
    have right := Checked.of_patternOK td cd
    obtain ⟨l,hl⟩ := b.inhabited ρ sorted _ left.2 live
    obtain ⟨y,step,dst⟩ := (Refute.forced lawful.text sorted law
      (Model.Sorted.of_patternOK b.model ca ta sorted _ hl)).2 hl
    rw [KSort.subst_id] at step
    rcases Bool.or_eq_true_iff.mp bad with empty | blocked
    · have same := (Normalize.normalize b sep eqs _ _ right).meaning ρ sorted
      change M.denotes ρ d.dst y at dst
      rw [same] at dst
      exact voidPattern_sound _ empty M KSort.var ρ y dst
    · obtain ⟨r,σ,η,_,matchAt,hit⟩ := lawful.closure _ _ _ step
      have deny := List.all_eq_true.mp blocked r matchAt.1
      split at deny
      next n e =>
        rw [e] at hit
        simp only [Bool.and_eq_true,beq_iff_eq] at deny
        obtain ⟨⟨ty,good⟩,dis⟩ := deny
        have atY : M.denotes ρ (.app ⟨n,[]⟩ []) y :=
          Model.app_nullary.mpr ((Model.app_nullary (σ := σ) (ρ := η)).mp hit)
        have checked := Checked.of_patternOK ty good
        rcases Bool.or_eq_true_iff.mp dis with lt | gt
        · exact sep _ _ _ right checked ρ sorted lt _ dst atY
        · exact sep _ _ _ checked right ρ sorted gt _ atY dst
      next => contradiction
  | clash f => exact Conflict.inspect_impossible b sep eqs sorted (of_decide_eq_true seen)
  | lapse i =>
    obtain ⟨mem,ok⟩ := Bool.and_eq_true_iff.mp seen
    obtain ⟨f,hf,eq⟩ := List.any_eq_true.mp mem
    exact lapse_impossible b sep eqs lawful.text sorted (of_decide_eq_true eq ▸ hf) ok
  | cycle d =>
    simp only [Refute.Cause.Seen,Refute.Cause.check,Refute.Cycle.check,Refute.vertex,
      Bool.and_eq_true,beq_iff_eq] at seen
    obtain ⟨⟨two,⟨⟨ty,ok⟩,live⟩⟩,walk⟩ := seen
    have hp := Checked.of_patternOK ty ok
    obtain ⟨y,hy⟩ := b.inhabited ρ sorted _ hp.2 live
    have small := small_carrier (ctx := Context.make x (backend.host x))
      (sound.tokens (laws.laws hw)) (sound.words (laws.laws hw)) ext (b.sort _ _ hp) lawful.text sorted two
    exact odd_impossible b sep sorted lawful.text eqs small _ _ _ y hp hp hy hy walk

theorem refute_sound (sound : backend.Sound) (laws : backend.Supports std)
    (valid : P1.Answerable x) (found : refute? backend.host x = some r) : ¬ P3 std x :=
  cause_sound sound laws valid (refute?_found found).1

/-- Replay of a clash recomputes the refutation, so an accepted report
    carries both the contradiction and its citations. -/
theorem verified_clash (sound : backend.Sound) (laws : backend.Supports std)
    {ids : Reasons} {f : Refute.Cause}
    (ok : verify backend.host x ⟨.noModel ids, .clash f⟩ = true) :
    P1.Answerable x ∧ (∀ id ∈ ids.entries, Rulings.Bears x id) ∧ ¬ P3 std x := by
  cases hv : P1.refusal x with
  | some id => simp [verify, hv] at ok
  | none =>
    have valid := (P1.refusal_none x).mp hv
    simp only [verify, hv, beq_iff_eq] at ok
    exact ⟨valid, (audit?_found ok).2, cause_sound sound laws valid (audit?_found ok).1⟩

/-- A refutation the run reports is one replay accepts. -/
theorem clash_replays {host : HostCompiler} {r : Refutation} (valid : P1.refusal x = none)
    (found : refute? host x = some r) :
    verify host x ⟨.noModel r.ids, .clash r.cause⟩ = true := by
  simp [verify, valid, refute?_audit found]

end KoreLean.Exec
