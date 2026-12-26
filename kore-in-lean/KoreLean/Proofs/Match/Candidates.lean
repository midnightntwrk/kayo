import KoreLean.Proofs.Match.Solve
import KoreLean.Interpreter.Step

/-! A solved form states the value of each bound variable. Several
    candidates stay in the domain as a disjunction of such forms, and a
    single candidate is substituted at once. -/

namespace KoreLean.Exec.Match

open Guards Normalize
open Builtin.Collections.Meet (Joint)

variable {ctx : Context} {M : Model} {s : KSort} {env : Bindings} {ρ ν : Valuation M}
  {lhs shape cond base src : Pat} {vs : List Var}

/-- Each written binding gives an element variable a typed closed singleton. -/
def Entries (ctx : Context) (env : Bindings) : Prop :=
  ∀ e ∈ env, e.1.isSet = false ∧ ctx.singleton e.2 = true ∧ e.2.closed = true ∧
    Checked ctx.sig [] e.1.ty e.2

theorem mem_of_lookup {x : Var} {v : Pat} (hit : env.lookup x = some v) : (x, v) ∈ env := by
  induction env with
  | nil => contradiction
  | cons e rest ih =>
    obtain ⟨y, w⟩ := e
    by_cases same : x = y
    · subst y
      rw [List.lookup_cons_self] at hit
      cases hit
      exact .head _
    · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr same] at hit
      exact .tail _ (ih hit)

theorem lookup_of_mem (distinct : (env.map Prod.fst).Nodup) {x : Var} {v : Pat}
    (mem : (x, v) ∈ env) : env.lookup x = some v := by
  induction env with
  | nil => contradiction
  | cons e rest ih =>
    obtain ⟨y, w⟩ := e
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact List.lookup_cons_self
    · have ne : x ≠ y := fun h => distinct.1 (h ▸ List.mem_map.mpr ⟨(x, v), later, rfl⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
      exact ih distinct.2 later

theorem Entries.substitution (h : Entries ctx env) : Substitution ctx env :=
  ⟨fun _ _ hit => (h _ (mem_of_lookup hit)).2.2.2,
    fun _ _ hit => ⟨(h _ (mem_of_lookup hit)).1, (h _ (mem_of_lookup hit)).2.1,
      (h _ (mem_of_lookup hit)).2.2.1⟩⟩

theorem Substitution.entries (h : Substitution ctx env)
    (distinct : (env.map Prod.fst).Nodup) : Entries ctx env := by
  intro e mem
  have hit := lookup_of_mem distinct (x := e.1) (v := e.2) mem
  have c := h.checked e.1 e.2 hit
  exact ⟨c.1, c.2.1, c.2.2, h.typed e.1 e.2 hit⟩

theorem equation_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {x : Var} {v : Pat} (elem : x.isSet = false) (one : ctx.singleton v = true)
    (closed : v.closed = true) (typed : Checked ctx.sig [] x.ty v) (z : M.Val) :
    M.denotes ρ (equation s (x, v)) z ↔
      M.carrier s z ∧ ∀ ξ : Valuation M, M.denotes ξ v = M.denotes ρ (.var x) := by
  have shape : M.denotes ρ (equation s (x, v)) z ↔
      M.carrier s z ∧ ∃ a, M.denotes ρ (.var x) a ∧ M.denotes ρ v a := by
    simp only [equation, Model.denotes, Model.denote, Model.binary, Model.testRegion, Inhabits,
      KSort.subst_id]
  rw [shape]
  obtain ⟨a0, only⟩ := b.single ρ sorted v typed.2 one
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a, ha, hv⟩ ξ
    have value : a = ρ.elem x := (Model.elem_iff elem).mp ha
    have chosen : a0 = ρ.elem x := ((only a).mp hv).symm.trans value
    refine (Model.denote_closed KSort.var ξ ρ (P1.binderKinds_of_nodes typed.2) closed).trans ?_
    funext y
    apply propext
    rw [chosen] at only
    exact (only y).trans (Model.elem_iff elem).symm
  · intro same
    have here : M.denotes ρ (.var x) (ρ.elem x) := (Model.elem_iff elem).mpr rfl
    exact ⟨ρ.elem x, here, (congrFun (same ρ) (ρ.elem x)).mpr here⟩

theorem equated_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    (entries : Entries ctx env) (distinct : (env.map Prod.fst).Nodup) {body : Pat} {z : M.Val}
    (inside : M.denotes ρ body z → M.carrier s z) :
    M.denotes ρ (equated s env body) z ↔ Fits ρ env ∧ M.denotes ρ body z := by
  induction env with
  | nil => exact ⟨fun h => ⟨Fits.nil ρ, h⟩, fun h => h.2⟩
  | cons e rest ih =>
    obtain ⟨x, v⟩ := e
    obtain ⟨elem, one, closed, typed⟩ := entries (x, v) (.head _)
    rw [List.map_cons, List.nodup_cons] at distinct
    have tail := ih (fun c hc => entries c (.tail _ hc)) distinct.2
    have split : M.denotes ρ (equated s ((x, v) :: rest) body) z ↔
        M.denotes ρ (equation s (x, v)) z ∧ M.denotes ρ (equated s rest body) z := Iff.rfl
    rw [split, tail, equation_iff b sorted elem one closed typed]
    constructor
    · rintro ⟨⟨_, same⟩, fit, hb⟩
      exact ⟨fit.cons same, hb⟩
    · rintro ⟨fit, hb⟩
      refine ⟨⟨inside hb, fit x v List.lookup_cons_self⟩, ?_, hb⟩
      intro y p found
      have ne : y ≠ x := fun h =>
        distinct.1 (h ▸ List.mem_map.mpr ⟨(y, p), mem_of_lookup found, rfl⟩)
      apply fit y p
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
      exact found

theorem solved_iff (cases : List (Bindings × Pat)) (z : M.Val) :
    M.denotes ρ (solved s cases) z ↔ ∃ c ∈ cases, M.denotes ρ (equated s c.1 c.2) z := by
  induction cases with
  | nil => exact ⟨False.elim, fun h => (nomatch h.choose_spec.1)⟩
  | cons c rest ih =>
    have split : M.denotes ρ (solved s (c :: rest)) z ↔
        M.denotes ρ (equated s c.1 c.2) z ∨ M.denotes ρ (solved s rest) z := Iff.rfl
    rw [split, ih]
    constructor
    · rintro (h | ⟨d, mem, h⟩)
      · exact ⟨c, .head _, h⟩
      · exact ⟨d, .tail _ mem, h⟩
    · rintro ⟨d, mem, h⟩
      rcases List.mem_cons.mp mem with rfl | later
      · exact .inl h
      · exact .inr ⟨d, later, h⟩

theorem equation_part (ty : ctx.sig.sortOK [] s = true) {x : Var} {v : Pat}
    (tyX : ctx.sig.sortOK [] x.ty = true) (typed : Checked ctx.sig [] x.ty v)
    (closed : v.closed = true) (mem : x ∈ vs) : Part ctx.sig s vs (equation s (x, v)) := by
  have free : v.freeVars = [] := List.isEmpty_iff.mp closed
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have rv : ctx.sig.result? (.var x) = some x.ty := rfl
    have rc : ctx.sig.result? (.bin .conj x.ty (.var x) v) = some x.ty := rfl
    have leaf : P1.nodeOK ctx.sig [] (.var x) = true := by
      simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, tyX]
    have inner : P1.nodeOK ctx.sig [] (.bin .conj x.ty (.var x) v) = true := by
      simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, tyX, rv, typed.1]
    have outer : P1.nodeOK ctx.sig []
        (.test .ceil x.ty s (.bin .conj x.ty (.var x) v)) = true := by
      simp [P1.nodeOK, Pat.localSorts, tyX, ty, rc]
    have child := typed.2
    simp only [equation, Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
      Bool.and_eq_true] at child ⊢
    exact ⟨outer, inner, leaf, child⟩
  · intro y hy
    change y ∈ ([x] ++ (v.freeVars ++ [])) ++ [] at hy
    rw [free] at hy
    have eq : y = x := by simpa using hy
    exact eq ▸ mem

theorem equated_part (b : Basis ctx M) (ty : ctx.sig.sortOK [] s = true)
    (entries : Entries ctx env) (keys : ∀ e ∈ env, e.1 ∈ vs) {body : Pat}
    (hb : Part ctx.sig s vs body) : Part ctx.sig s vs (equated s env body) := by
  induction env with
  | nil => exact hb
  | cons e rest ih =>
    obtain ⟨_, _, closed, typed⟩ := entries e (.head _)
    exact Part.binary .conj ty
      (equation_part ty (b.sort _ _ typed) typed closed (keys e (.head _)))
      (ih (fun c hc => entries c (.tail _ hc)) (fun c hc => keys c (.tail _ hc)))

theorem solved_part (b : Basis ctx M) (ty : ctx.sig.sortOK [] s = true)
    {cases : List (Bindings × Pat)}
    (each : ∀ c ∈ cases, Entries ctx c.1 ∧ (∀ e ∈ c.1, e.1 ∈ vs) ∧ Part ctx.sig s vs c.2) :
    Part ctx.sig s vs (solved s cases) := by
  induction cases with
  | nil => exact Part.bot ty
  | cons c rest ih =>
    obtain ⟨entries, keys, body⟩ := each c (.head _)
    exact Part.binary .disj ty (equated_part b ty entries keys body)
      (ih fun d hd => each d (.tail _ hd))

/-- What the search leaves in each candidate. -/
structure Candidate (ctx : Context) (lhs shape cond base : Pat) (c : Bindings × Pat) : Prop where
  bindings : Substitution ctx c.1
  distinct : (c.1.map Prod.fst).Nodup
  keys : ∀ e ∈ c.1, e.1 ∈ lhs.freeVars
  domain : (c.2 = ctx.applyBindings c.1 cond ∧ ctx.applyBindings c.1 shape = base) ∨
    c.2 = ctx.applyBindings c.1 lhs

theorem candidates_spec (b : Basis ctx M) (sep : Separates ctx M) (inj : Decomposes ctx M)
    {cases : List (Bindings × Pat)} (hs : Checked ctx.sig [] s shape)
    (hb : Checked ctx.sig [] s base) (closed : base.closed = true)
    (hit : ctx.candidates s lhs shape cond base = some cases) :
    (∀ c ∈ cases, Candidate ctx lhs shape cond base c) ∧
      ∀ ν : Valuation M, ν.Sorted ctx.sig KSort.var → ∀ z, M.denotes ν shape z →
        M.denotes ν base z → ∃ c ∈ cases, Fits ν c.1 := by
  unfold Context.candidates at hit
  cases run : ctx.solve Context.matchFuel [] [(s, shape, base)] with
  | none => simp only [run, reduceCtorEq] at hit
  | some found =>
    simp only [run] at hit
    have solved := solve b sep inj Context.matchFuel [] _ found (.empty ctx)
      (fun g hg => List.mem_singleton.mp hg ▸ ⟨hs, hb, closed⟩) run
    split at hit
    next fine =>
      obtain ⟨_, distinct, keys⟩ := fine
      have eq := Option.some.inj hit
      subst cases
      constructor
      · intro c mem
        obtain ⟨env, inside, rfl⟩ := List.mem_map.mp mem
        refine ⟨solved.ok env (List.mem_eraseDups.mp inside), distinct env inside, ?_, ?_⟩
        · intro e he
          have all := List.all_eq_true.mp (List.all_eq_true.mp keys env inside) e he
          exact List.contains_iff_mem.mp all
        · dsimp only
          split
          next same => exact .inl ⟨rfl, eq_of_beq same⟩
          next => exact .inr rfl
      · intro ν sorted z hz hbz
        obtain ⟨env, mem, fit⟩ := solved.force ν sorted (.nil ν)
          (fun g hg => List.mem_singleton.mp hg ▸ ⟨z, hz, hbz⟩)
        exact ⟨_, List.mem_map.mpr ⟨env, List.mem_eraseDups.mpr mem, rfl⟩, fit⟩
    next => contradiction

variable (b : Basis ctx M) (norm : Preserves ctx.sig M ctx.normalize)
  (domain : Sweep.Domain ctx.sig s src) (hp : Checked ctx.sig [] s lhs)
  (parts : Split ctx.sig M s lhs shape cond)

include b norm domain hp parts

omit b domain in
theorem Candidate.part {c : Bindings × Pat}
    (h : Candidate ctx lhs shape cond (splitConditions src).1 c) :
    Part ctx.sig s lhs.freeVars c.2 := by
  rcases h.domain with ⟨eq, _⟩ | eq
  · rw [eq]
    have applied := h.bindings.part norm parts.condition.checked
    exact ⟨applied.checked, fun x hx => parts.condition.support x (applied.support x hx)⟩
  · rw [eq]
    exact h.bindings.part norm hp

omit b in
/-- At a valuation agreeing with the candidate, its domain is the left side. -/
theorem Candidate.exact {c : Bindings × Pat}
    (h : Candidate ctx lhs shape cond (splitConditions src).1 c)
    (hρ : ρ.Sorted ctx.sig KSort.var) (hν : ν.Sorted ctx.sig KSort.var)
    (assigned : ρ.WithTerms ν (fun x => c.1.lookup x)) {z : M.Val} (hz : M.denotes ν src z) :
    M.denotes ρ c.2 z ↔ M.denotes ν lhs z := by
  rcases h.domain with ⟨eq, same⟩ | eq
  · rw [eq, h.bindings.meaning norm parts.condition.checked hρ assigned, parts.meaning ν hν z]
    refine ⟨fun hc => ⟨?_, hc⟩, And.right⟩
    have base : M.denotes ν (splitConditions src).1 z :=
      ((split_spec src domain.checked).meaning M KSort.var ν z).mp hz |>.1
    rw [← h.bindings.meaning norm parts.shapeOK hρ assigned, same]
    exact (congrFun (Model.denote_closed KSort.var ρ ν
      (P1.binderKinds_of_nodes domain.base.checked.2)
      (List.isEmpty_iff.mpr domain.base.free)) z).mpr base
  · rw [eq]
    exact congrFun (h.bindings.meaning norm hp hρ assigned) z |>.to_iff

omit b in
theorem Specialized.single {c : Bindings × Pat}
    (h : Candidate ctx lhs shape cond (splitConditions src).1 c)
    (cover : ∀ ν : Valuation M, ν.Sorted ctx.sig KSort.var → ∀ z, M.denotes ν shape z →
      M.denotes ν (splitConditions src).1 z → Fits ν c.1) :
    Specialized ctx M s src lhs c.1 c.2 := by
  refine ⟨h.bindings, h.part norm hp parts, ?_, ?_⟩
  · intro ν hν z hz hl
    exact cover ν hν z ((parts.meaning ν hν z).mp hl).1
      (((split_spec src domain.checked).meaning M KSort.var ν z).mp hz |>.1)
  · intro ρ ν hρ hν assigned z hz
    exact h.exact norm domain hp parts hρ hν assigned hz

theorem Specialized.several {cases : List (Bindings × Pat)}
    (each : ∀ c ∈ cases, Candidate ctx lhs shape cond (splitConditions src).1 c)
    (cover : ∀ ν : Valuation M, ν.Sorted ctx.sig KSort.var → ∀ z, M.denotes ν shape z →
      M.denotes ν (splitConditions src).1 z → ∃ c ∈ cases, Fits ν c.1) :
    Specialized ctx M s src lhs [] (solved s cases) := by
  have ty := b.sort _ _ hp
  have whole : Part ctx.sig s lhs.freeVars (solved s cases) :=
    solved_part b ty fun c hc => ⟨(each c hc).bindings.entries (each c hc).distinct,
      (each c hc).keys, (each c hc).part norm hp parts⟩
  refine ⟨.empty ctx, whole, fun ν _ _ _ _ => .nil ν, ?_⟩
  intro ρ ν hρ hν assigned z hz
  have eq := assigned.denotes (P1.binderKinds_of_nodes whole.checked.2)
  rw [Pat.subst_eq_self (fun x => ([] : Bindings).lookup x) _ (fun _ _ => rfl)] at eq
  rw [eq, solved_iff]
  have inside : ∀ c ∈ cases, M.denotes ν c.2 z → M.carrier s z := by
    intro c hc hcz
    have h := (b.sorted hν ((each c hc).part norm hp parts).checked).inside z hcz
    rwa [KSort.subst_id] at h
  constructor
  · rintro ⟨c, hc, holds⟩
    obtain ⟨fit, hcz⟩ := (equated_iff b hν ((each c hc).bindings.entries (each c hc).distinct)
      (each c hc).distinct (inside c hc)).mp holds
    exact ((each c hc).exact norm domain hp parts hν hν fit.assigned hz).mp hcz
  · intro hl
    obtain ⟨c, hc, fit⟩ := cover ν hν z ((parts.meaning ν hν z).mp hl).1
      (((split_spec src domain.checked).meaning M KSort.var ν z).mp hz |>.1)
    exact ⟨c, hc, (equated_iff b hν ((each c hc).bindings.entries (each c hc).distinct)
      (each c hc).distinct (inside c hc)).mpr
      ⟨fit, ((each c hc).exact norm domain hp parts hν hν fit.assigned hz).mpr hl⟩⟩

omit parts in
theorem specialize_parts (sep : Separates ctx M) (inj : Decomposes ctx M)
    (parts : Split ctx.sig M s lhs shape cond) :
    let result := match ctx.bindTree [] shape (splitConditions src).1 with
      | some out => (out, ctx.applyBindings out cond)
      | none =>
        match ctx.candidates s lhs shape cond (splitConditions src).1 with
        | some [] => ([], .bot s)
        | some [one] => one
        | some many => ([], solved s many)
        | none =>
          let out := ctx.forced [] shape (splitConditions src).1
          if out.isEmpty || !ctx.decides lhs (splitConditions src).1 out then ([], lhs)
          else (out, ctx.applyBindings out lhs)
    Specialized ctx M s src lhs result.1 result.2 := by
  have project : ∀ (ν : Valuation M) z, M.denotes ν src z →
      M.denotes ν (splitConditions src).1 z :=
    fun ν z h => ((split_spec src domain.checked).meaning M KSort.var ν z).mp h |>.1
  have closed : (splitConditions src).1.closed = true := List.isEmpty_iff.mpr domain.base.free
  cases hit : ctx.bindTree [] shape (splitConditions src).1 with
  | none =>
    dsimp only
    cases found : ctx.candidates s lhs shape cond (splitConditions src).1 with
    | some cases =>
      obtain ⟨each, cover⟩ := candidates_spec b sep inj parts.shapeOK domain.base.checked closed found
      have several := Specialized.several b norm domain hp parts each cover
      split
      next heq =>
        obtain rfl := Option.some.inj heq
        exact several
      next one heq =>
        obtain rfl := Option.some.inj heq
        exact Specialized.single norm domain hp parts (each one (.head _)) (fun ν hν z hz hb =>
          (cover ν hν z hz hb).elim fun c h => List.mem_singleton.mp h.1 ▸ h.2)
      next many _ _ heq =>
        obtain rfl := Option.some.inj heq
        exact several
      · contradiction
    | none =>
      dsimp only
      split
      · exact unchanged hp
      have f := forced b inj [] shape (splitConditions src).1 (.empty ctx) parts.shapeOK
        domain.base.checked closed
      refine ⟨f.ok, f.ok.part norm hp, ?_, ?_⟩
      · intro ν hν z hz hl
        exact f.force ν hν (.nil ν) z ((parts.meaning ν hν z).mp hl).1 (project ν z hz)
      · intro ρ ν hρ _ assigned z _
        exact congrFun (f.ok.meaning norm hp hρ assigned) z |>.to_iff
  | some out =>
    obtain ⟨checked, effect⟩ := uniform b inj parts.shapeOK domain.base hit
    have bindings : Substitution ctx out := ⟨effect.typed, checked⟩
    have applied := bindings.part norm parts.condition.checked
    refine ⟨bindings, ⟨applied.checked, fun x hx => parts.condition.support x
      (applied.support x hx)⟩, ?_, ?_⟩
    · intro ν hν z hz hl
      exact effect.force ν hν (.nil ν) z ((parts.meaning ν hν z).mp hl).1 (project ν z hz)
    · intro ρ ν hρ hν assigned z hz
      change M.denotes ρ (ctx.applyBindings out cond) z ↔ M.denotes ν lhs z
      rw [bindings.meaning norm parts.condition.checked hρ assigned, parts.meaning ν hν z]
      exact ⟨fun hc => ⟨effect.covers ν hν (Fits.of_terms assigned) z (project ν z hz), hc⟩,
        And.right⟩

omit parts in
theorem specialize (sep : Separates ctx M) (inj : Decomposes ctx M) :
    Specialized ctx M s src lhs (ctx.specialize s lhs src).1 (ctx.specialize s lhs src).2 := by
  have plain : Split ctx.sig M s lhs lhs (.top s) :=
    ⟨hp, Part.top (b.sort _ _ hp), fun _ hν z =>
      ⟨fun h => ⟨h, (b.sorted hν hp).inside z h⟩, And.left⟩⟩
  cases lhs with
  | bin op t p q =>
    cases op with
    | conj =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have parts : Split ctx.sig M s (.bin .conj s p q) p q :=
        ⟨hp.binary.1, Part.right p hp.binary.2, fun _ _ _ => Iff.rfl⟩
      exact specialize_parts b norm domain hp sep inj parts
    | _ => exact specialize_parts b norm domain hp sep inj plain
  | _ => exact specialize_parts b norm domain hp sep inj plain

end KoreLean.Exec.Match
