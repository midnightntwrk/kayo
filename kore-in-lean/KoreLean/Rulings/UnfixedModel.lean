import KoreLean.Proofs.Diagnostic.Split

namespace KoreLean.Rulings.Unfixed

open Builtin

variable {q : Unfixed} {x : Request} {c : Choice} {more : Bool}
  {ps : Registry.Table} {priority : Choice → Formula → Option Nat}

structure Checked (q : Unfixed) (x : Request) : Prop where
  ab : q.a ≠ q.b
  ha : q.head.name ≠ q.a
  hb : q.head.name ≠ q.b
  ai : q.a ≠ "inj"
  bi : q.b ≠ "inj"
  ground : q.sort.ground = true
  fixed : q.head.sorts.all KSort.ground = true
  start : x.start = q.initial
  ty : x.signature.result? x.start = some q.sort
  rules : x.signature.rules = [q.rule]
  plain : NoDomains x.signature
  all : x.signature.sentences.all q.profile = true
  opposed : unopposed x.signature = false
  reading : (Point.injectivity.key,"injectivity-unless-equated") ∈ x.readings
  apart : q.apart x.signature = true
  presents : ∃ V, x.signature.Presents V

theorem checked (valid : P1.Answerable x) (ok : q.checks x = true) : Checked q x := by
  unfold checks at ok
  obtain ⟨ab,ha,hb,ai,bi,g,f,s,t,r,p,a,u,i,e⟩ := of_decide_eq_true ok
  have pr := valid.1.requestPresents x
  exact ⟨ab,ha,hb,ai,bi,g,f,s,t,r,noDomains_sound pr p,a,u,i,e,_,pr⟩

theorem noAlias (h : Checked q x) (d l r) : Sentence.aliasDecl d l r ∉ x.signature.sentences :=
  fun mem => Bool.false_ne_true (List.all_eq_true.mp h.all _ mem)

theorem index (h : Checked q x) : HookIndex x.signature := by
  intro n d found _
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨source,name⟩ := (pr.symbol _ _).mp found
  rcases source with sym | ⟨l,r,alias⟩
  · exact ⟨Signature.mem_declarations.mpr ((pr.text _).mpr sym),name⟩
  · exact False.elim (noAlias h _ _ _ ((pr.text _).mpr alias))

theorem marks (h : Checked q x) {d : SymbolDecl} (mem : d ∈ x.signature.declarations) :
    (hasUnit d.attrs = false ∧ bare d.attrs "constructor" = false ∧
      (bare d.attrs "injective" = true → injectiveSite d = false ∧
        ((d.name = q.head.name ∧ d.args.length = 1) ∨
          (bare d.attrs "anywhere" = false ∧ bare d.attrs "function" = false)))) ∧
    (d.name = q.head.name → hasAttr d.attrs "function" = false ∧
      constructorTerm d = false ∧ bare d.attrs "functional" = false) := by
  have ok := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
  exact (Bool.and_eq_true_iff.mp ok).imp (fun x => of_decide_eq_true (Bool.and_eq_true_iff.mp x).2) of_decide_eq_true

theorem sentence (h : Checked q x) {f : Formula} (mem : f ∈ x.signature.axioms) :
    (asserted f = true → q.law f.body = true) ∧
    hasOverload f.conventions = false ∧
    (subPairs f).all (fun p => p == q.edge && p.1.ground && p.2.ground &&
      (injection p.1 p.2).head != q.head) = true :=
  of_decide_eq_true (List.all_eq_true.mp h.all _ (Signature.mem_axioms.mp mem))

/-- The head is one to one. Only its image of the second constant has two
    elements, and under a direct start no image holds the first constant. -/
def image (q : Unfixed) (n : Nat) : Nat :=
  if n = 1 then 1 else if n = 0 then (if q.direct then 3 else 0)
  else n + (if q.direct then 2 else 1)

theorem image_spec (q : Unfixed) (n : Nat) :
    (n = 1 ∧ q.image n = 1) ∨ (n = 0 ∧ q.direct = true ∧ q.image n = 3) ∨
    (n = 0 ∧ q.direct = false ∧ q.image n = 0) ∨
    (2 ≤ n ∧ q.direct = true ∧ q.image n = n + 2) ∨
    (2 ≤ n ∧ q.direct = false ∧ q.image n = n + 1) := by
  unfold image
  cases q.direct <;> by_cases one : n = 1 <;> by_cases zero : n = 0 <;> simp [one, zero] <;> omega

theorem image_one_to_one (q : Unfixed) {a b z : Nat}
    (l : z = q.image a ∨ (a = 1 ∧ z = 2)) (r : z = q.image b ∨ (b = 1 ∧ z = 2)) : a = b := by
  rcases image_spec q a with ⟨_,e⟩|⟨_,d,e⟩|⟨_,d,e⟩|⟨_,d,e⟩|⟨_,d,e⟩ <;>
    rcases image_spec q b with ⟨_,k⟩|⟨_,m,k⟩|⟨_,m,k⟩|⟨_,m,k⟩|⟨_,m,k⟩ <;>
    first | omega | exact False.elim (Bool.false_ne_true (by rw [← d, ← m])) |
      exact False.elim (Bool.false_ne_true (by rw [← d, m]))  |
      exact False.elim (Bool.false_ne_true (by rw [d.symm ▸ m.symm]))

def value (q : Unfixed) (g : Head) (xs : List Nat) :=
  if g = q.head then q.image (xs.headD 0)
  else if g.name = q.b then 1 else xs.headD 0

def fork (q : Unfixed) : ForkModel :=
  ⟨q.sort,q.initial,q.initial,q.rule.rhs,q.attrs,2,fun _ _ => True,
    fun g xs z => z = q.value g xs ∨ (g = q.head ∧ xs.headD 0 = 1 ∧ z = 2),
    fun _ _ _ => False⟩

abbrev model (q : Unfixed) (more : Bool) := q.fork.model more

theorem noCtor (h : Checked q x) {f} (ctor : isConstructor x.signature f) : False := by
  obtain ⟨_,decl,mark⟩ := ctor
  exact Bool.false_ne_true ((marks h decl.1).1.2.1.symm.trans mark)

theorem subpair (h : Checked q x) {s t} (sub : Below x.signature s t) :
    (s,t) = q.edge ∧ (injection s t).head ≠ q.head := by
  induction sub with
  | trans _ _ l r =>
    have eq := Prod.mk.inj (l.1.trans r.1.symm)
    rw [← eq.2]
    exact l
  | edge e =>
    obtain ⟨f,mem,a,b,attr,σ,_,rfl,rfl⟩ := e
    have pair : (a,b) ∈ subPairs f := List.mem_filterMap.mpr ⟨_,attr,rfl⟩
    have p := List.all_eq_true.mp (sentence h mem).2.2 _ pair
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at p
    rw [KSort.subst_ground σ _ p.1.1.2,KSort.subst_ground σ _ p.1.2]
    exact ⟨p.1.1.1,p.2⟩

/-- No scoped production meets the image of the edge. -/
theorem noPlain (h : Checked q x) {f g : Operation} (plain : PlainCast x.signature f g)
    (same : f.result = g.result) : False := by
  obtain ⟨⟨d,decl,scope⟩,_,a,b,edge,strict,_,rfl⟩ := plain
  have pair := (subpair h edge).1
  rcases Bool.or_eq_true_iff.mp h.apart with eq | all
  · rw [← pair] at eq
    exact strict (.inl (eq_of_beq eq).symm)
  · have ok := List.all_eq_true.mp all d decl.1
    have empty : d.params = [] := by
      simp only [castScope, Bool.and_eq_true] at scope
      exact List.isEmpty_iff.mp scope.1.1.1.1.1.1
    have nil : f.head.sorts = [] := List.length_eq_zero_iff.mp (decl.2.1.trans (by rw [empty]; rfl))
    have op := decl.2.2.2
    rw [nil] at op
    rw [scope, ← op, same, ← pair] at ok
    simp [injection] at ok

private theorem typedLength {M : Model} {ts : List KSort} {vs : List M.Val}
    (typed : M.TypedArgs ts vs) : vs.length = ts.length := by
  induction ts generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons _ _ ih =>
    cases vs with
    | nil => contradiction
    | cons => exact congrArg Nat.succ (ih typed.2)

theorem attributes (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    AttributeLaws x.signature c (q.model more) := by
  have total (f : Operation) : (q.model more).Total f := fun xs _ => ⟨_,.inl rfl⟩
  have one {d f} (decl : Declared x.signature d f)
      (reason : hasAttr d.attrs "function" = true ∨ constructorTerm d = true ∨
        bare d.attrs "functional" = true) : (q.model more).Functional f := by
    have ne : f.head ≠ q.head := by
      intro tag
      have name : f.head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
      have no := (marks h decl.1).2 (name.symm.trans (congrArg Head.name tag))
      rcases reason with a|a|a <;> simp [a] at no
    exact ⟨total _,fun _ _ _ _ a b =>
      (a.resolve_right (by simp [ne])).trans (b.resolve_right (by simp [ne])).symm⟩
  have sel := ext _ _ h.reading
  refine {
    presentation := fun _ _ ctor => False.elim (noCtor h ctor.raw)
    algebraic := Algebra.absent (fun d mem => by
      have ok := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
    functionBoundAt := by
      intro d f decl fn
      apply (one decl (.inl ?_)).2
      rcases fn with mark|⟨_,mark⟩
      · exact List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp mark, by simp⟩
      · exact mark
    totalBound := fun _ f _ _ _ => total f
    ctorTotal := fun _ f _ _ => total f
    ctorCount := fun _ _ decl mark _ => one decl (.inr (.inl mark))
    functional := fun _ _ decl mark _ => one decl (.inr (.inr mark))
    uniqueOutput := by
      intro d f decl _ i
      by_cases fn : bare d.attrs "function" = true
      · exact one decl (.inl (List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp fn, by simp⟩))
      · simp [injectivePoint, fn, sel] at i
    injective := by
      intro d f decl mark i
      obtain ⟨site, ⟨name, len⟩ | ⟨off, fn⟩⟩ := (marks h decl.1).1.2.2 mark
      · have arity : f.args.length = 1 := by
          rw [decl.2.2.2]
          simpa [SymbolDecl.operation] using len
        have tag : f.head.name = q.head.name :=
          (congrArg (fun o : Operation => o.head.name) decl.2.2.2).trans name
        intro xs ys hx hy z rx ry
        obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ((typedLength hx).trans arity)
        obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp ((typedLength hy).trans arity)
        have other : f.head.name ≠ q.b := fun e => h.hb (tag.symm.trans e)
        by_cases same : f.head = q.head
        · have l : z = q.image a ∨ (a = 1 ∧ z = 2) := by
            simpa [model,ForkModel.model,fork,value,same] using rx
          have r : z = q.image b ∨ (b = 1 ∧ z = 2) := by
            simpa [model,ForkModel.model,fork,value,same] using ry
          rw [image_one_to_one q l r]
        · have l : z = a := by simpa [model,ForkModel.model,fork,value,same,other] using rx
          have r : z = b := by simpa [model,ForkModel.model,fork,value,same,other] using ry
          rw [← l, ← r]
      · simp [statesInjectivity,injectivePoint,sel,h.opposed,site,fn,anywhereSite,off,
          show (Point.injectivity == Point.injectivity) = true from rfl] at i
    constructorTotal := fun _ f _ => total f
    monoAt := fun _ ctor => False.elim (noCtor h ctor.raw)
    apartAt := fun _ _ site _ _ _ _ same =>
      False.elim (noCtor h (site.resolve_right fun plain => noPlain h plain same).raw)
    cover := fun _ ctor => False.elim (noCtor h ctor.raw)
    finite := fun _ ctor => False.elim (noCtor h ctor.raw) }

theorem injections (h : Checked q x) : (q.model more).InjectionLaws x.signature := by
  have rel {s t} (sub : Below x.signature s t) (a b : Nat) :
      (q.model more).rel (injection s t).head [a] b ↔ b = a := by
    have ne := (subpair h sub).2
    have tag : (injection s t).head.name ≠ q.b := h.bi.symm
    simp [model,ForkModel.model,fork,value,ne,tag,List.headD]
  constructor
  · intro s t sub _
    exact ⟨fun xs _ => ⟨_,.inl rfl⟩,fun _ _ _ _ a b =>
      (a.resolve_right (by simp [(subpair h sub).2])).trans
        (b.resolve_right (by simp [(subpair h sub).2])).symm⟩
  · intro s t sub _ xs ys hx hy z l r
    cases xs with
    | nil => contradiction
    | cons a as =>
      cases as with
      | cons => exact False.elim hx.2
      | nil =>
        cases ys with
        | nil => contradiction
        | cons b bs =>
          cases bs with
          | cons => exact False.elim hy.2
          | nil => rw [← (rel sub a z).mp l,← (rel sub b z).mp r]
  · intro _ _ _ l r _ ne
    exact False.elim (ne (Prod.mk.inj ((subpair h l).1.trans (subpair h r).1.symm)).1)
  · rintro _ _ _ _ _ _ _ ⟨⟨d,decl,mark,_⟩,_⟩
    exact False.elim (noCtor h ⟨d,decl,mark⟩)
  · intro a b t l r _ u v z hu _ i j
    have same := (Prod.mk.inj ((subpair h l).1.trans (subpair h r).1.symm)).1
    subst b
    have eq : u = v := by
      have i₁ : z = u := i.elim (fun e => e.2.symm) (fun e => (rel l _ _).mp e.2)
      have j₁ : z = v := j.elim (fun e => e.2.symm) (fun e => (rel l _ _).mp e.2)
      exact i₁.symm.trans j₁
    subst v
    exact ⟨a,u,.inl rfl,.inl rfl,hu,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩

theorem nullary (σ : SortEnv) (ρ : Valuation (q.model more)) {g : Head}
    (ne : g.name ≠ q.head.name) (z : Nat) :
    (q.model more).denote σ ρ (.app g []) z ↔ z = if g.name = q.b then 1 else 0 := by
  have d : g.subst σ ≠ q.head := fun eq =>
    ne (show (g.subst σ).name = _ from congrArg Head.name eq)
  rw [Model.app_nullary]
  simp only [model,ForkModel.model,fork,value,d,ite_false,false_and,or_false]
  rfl

theorem fixed (h : Checked q x) (σ : SortEnv) : q.head.subst σ = q.head :=
  Head.subst_ground σ _ (List.all_eq_true.mp h.fixed)

theorem fact (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (p : Pat)
    (ok : q.law p = true) (z : Nat) : (q.model more).denote σ ρ p z := by
  unfold law at ok
  split at ok
  next _ v _ _ _ g =>
    simp only [Bool.and_eq_true, Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at ok
    obtain ⟨⟨el,rfl⟩,ne⟩ := ok
    refine ⟨(if g.name = q.b then 1 else 0 : Nat),trivial,trivial,fun y => ?_⟩
    rw [nullary _ _ ne]
    simp [Model.denote,el,Valuation.put]
  next =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,b⟩ := ok
    refine ⟨trivial,?_⟩
    rintro ⟨l,r⟩
    have zero : z = 0 := by
      have e := (nullary σ ρ (g := ⟨q.a,[]⟩) h.ha.symm z).mp l
      simpa [h.ab] using e
    subst z
    rcases b with rfl|⟨on,app⟩
    · have e := (nullary σ ρ (g := ⟨q.b,[]⟩) h.hb.symm _).mp r
      simp at e
    · split at app
      · obtain rfl := beq_iff_eq.mp app
        obtain ⟨u,_,rel⟩ := Model.app_unary.mp r
        rw [fixed h] at rel
        have hit : 0 = q.image u := by
          simpa [model,ForkModel.model,fork,value] using rel
        rcases image_spec q u with ⟨_,e⟩|⟨_,_,e⟩|⟨_,d,_⟩|⟨_,_,e⟩|⟨_,d,_⟩
        all_goals first | omega | exact Bool.false_ne_true (d.symm.trans on)
      · contradiction
  next => contradiction

theorem structural (h : Checked q x) : Structural.Laws x.signature c (q.model more) := by
  have noDom {s k} (dom : domainName? x.signature s = some k) : False := by
    match s with
    | .app n [] =>
      rw [domainName?] at dom
      obtain ⟨d,found,rest⟩ := CheckedCall.bind_some dom
      obtain ⟨_,hook⟩ := CheckedCall.guard_some rest
      rw [(h.plain.lookup n d found).1] at hook
      cases hook
    | .app _ (_::_) | .var _ => cases dom
  have noOvl {f} (mem : f ∈ x.signature.axioms) : overloadPairs f = [] :=
    List.isEmpty_iff.mp (by simpa [hasOverload,overloadPairs] using (sentence h mem).2.1)
  have noEdges : OverloadPolicy.edges x.signature = [] := by
    have flatNil : x.signature.axioms.flatMap overloadPairs = [] :=
      List.flatMap_eq_nil_iff.mpr fun f mem => noOvl mem
    simp [OverloadPolicy.edges,flatNil]
  have noCtorDecl {d} (mem : d ∈ x.signature.declarations) : bare d.attrs "constructor" = false :=
    (marks h mem).1.2.1
  have noCover {s} (cov : Generation.covered x.signature s = true) : False := by
    simp only [Generation.covered,Bool.and_eq_true,List.any_eq_true] at cov
    obtain ⟨d,mem,yes⟩ := cov.2
    have mark : bare d.attrs "constructor" = true := by
      simp only [stableConstructor,Bool.and_eq_true] at yes
      exact yes.1.1
    exact Bool.false_ne_true ((noCtorDecl mem).symm.trans mark)
  have noFree {g} (fr : Generation.free x.signature g = true) : False := by
    simp only [Generation.free,Bool.and_eq_true] at fr
    cases found : x.signature.symbols[g.name]? with
    | none => simp [found] at fr
    | some d =>
      simp only [found,Option.any_some,Bool.and_eq_true] at fr
      obtain ⟨_,pr⟩ := h.presents
      obtain ⟨src,_⟩ := (pr.symbol _ _).mp found
      rcases src with sym | ⟨l,r,al⟩
      · exact Bool.false_ne_true
          ((noCtorDecl (Signature.mem_declarations.mpr ((pr.text _).mpr sym))).symm.trans fr.1.1.1.2)
      · exact noAlias h d l r ((pr.text _).mpr al)
  have alg : Algebra.Laws x.signature (q.model more) :=
    Algebra.absent fun d mem => by
      have ok := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have cycle : CyclicCast.Laws x.signature (q.model more) := by
    intro a b sub1 sub2 _ u z _
    have rel {s t} (sub : Below x.signature s t) (x1 y1 : Nat) :
        (q.model more).rel (injection s t).head [x1] y1 ↔ y1 = x1 := by
      have ne := (subpair h sub).2
      have tag : (injection s t).head.name ≠ q.b := h.bi.symm
      simp [model,ForkModel.model,fork,value,ne,tag,List.headD]
    have e1 := (subpair h sub1).1
    have e2 := (subpair h sub2).1
    have eq : a = b := (Prod.mk.inj (e1.trans e2.symm)).1
    subst eq
    constructor
    · intro hrel
      refine ⟨u, (rel sub1 u u).mpr rfl, hrel⟩
    · rintro ⟨y, hy1, hy2⟩
      have := (rel sub1 u y).mp hy1
      subst this
      exact hy2
  have fam : Family.Laws x.signature c (q.model more) := by
    intro a s _ _ _ _ p g ts us test
    simp only [Family.site,noEdges,Bool.and_eq_true] at test
    split at test <;> simp at test
  have sepApart : ∀ a s, Below x.signature a s → ¬ LeSort x.signature s a →
      ∀ d f, Declared x.signature d f → f.result = s →
      (Separation.ordinary x.signature d = true ∨
        (bare d.attrs "constructor" = true ∧ UncoveredConstructor x.signature c f)) →
      (q.model more).Disjoint (injection a s) f := by
    intro a s sub strict d f decl res kind
    rcases kind with ord | ⟨mark, _⟩
    · exfalso
      have pair := (subpair h sub).1
      rcases Bool.or_eq_true_iff.mp h.apart with eq | all
      · rw [← pair] at eq
        exact strict (.inl (eq_of_beq eq).symm)
      · have ok := List.all_eq_true.mp all d decl.1
        simp only [Separation.ordinary,Bool.and_eq_true] at ord
        have empty : d.params = [] := List.isEmpty_iff.mp ord.1.1.1.1.1
        have nil : f.head.sorts = [] :=
          List.length_eq_zero_iff.mp (decl.2.1.trans (by rw [empty]; rfl))
        have op := decl.2.2.2
        rw [nil] at op
        simp only [ord.1.1.1.1.1,ord.1.1.1.1.2,Bool.and_self,Bool.not_true,Bool.and_false,
          Bool.false_or,bne_iff_ne] at ok
        have eq2 : s = q.edge.2 := (Prod.mk.inj pair).2
        rw [← op,res,eq2] at ok
        exact ok rfl
    · exact False.elim (noCtor h ⟨d,decl,mark⟩)
  refine ⟨HookImages.absent (fun dom _ => noDom dom),
    fam, cycle,
    fun _ _ _ dom => False.elim (noDom dom),
    fun _ _ d mem site => False.elim (Bool.false_ne_true ((noCtorDecl mem).symm.trans (by
      simp only [Collapse.sole,stableConstructor,Bool.and_eq_true] at site
      exact site.1.1.1.1.1.1.1))),
    fun _ dom => False.elim (noDom dom),
    fun _ _ _ _ _ dom => False.elim (noDom dom),
    ⟨fun _ _ _ cov => False.elim (noCover cov),
     fun _ _ _ _ cov => False.elim (noCover cov),
     fun _ _ _ _ _ _ fr => False.elim (noFree fr)⟩,
    ⟨fun _ a s sub strict _ d f decl res kind => sepApart a s sub strict d f decl res kind,
     fun _ _ _ p _ two decl => False.elim (noCtor h ⟨p,decl,by
       simp only [Separation.twoMembers,Bool.and_eq_true] at two; exact two.1.1.2⟩),
     fun _ _ e _ _ decl _ _ _ _ _ mark => False.elim (noCtor h ⟨e,decl,mark⟩)⟩,
    alg,
    fun _ _ _ _ _ _ _ _ _ _ dom => False.elim (noDom dom)⟩

theorem text (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    ModelsText (Structural.standard (Split.std ps priority)) x.signature c (fun _ => 50) (q.model more) where
  sorted := ⟨fun _ _ => ⟨(0 : Nat),trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  sentences := fun _ mem active _ => EquationOrder.of_satisfies
    (fun _ _ σ _ ρ _ z _ => fact h σ ρ _ ((sentence h mem).1 active) z)
  aliases := fun d l r mem => False.elim (noAlias h d l r mem)
  attributes := attributes h ext
  units := Units.absent (fun _ mem => (marks h mem).1.1)
  injections := injections h
  builtin := Backend.runtime_preserves _ _ _ h.plain (index h) (injections h)
  extra := ⟨trivial,structural h⟩

theorem initial_zero (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (z : Nat) :
    (q.model more).denote σ ρ q.initial z ↔ z = 0 := by
  have a (y : Nat) : (q.model more).denote σ ρ (Split.constant q.a) y ↔ y = 0 := by
    rw [Split.constant,nullary _ _ (g := ⟨q.a,[]⟩) h.ha.symm]
    simp [h.ab]
  unfold initial
  split
  · exact a z
  next off =>
    rw [Model.app_unary,fixed h]
    simp only [a,exists_eq_left]
    simp [fork,value,image,off,List.headD]

theorem right (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more))
    (n : Nat) (hn : n = 1 ∨ n = 2) : (q.model more).denote σ ρ q.rule.rhs n := by
  simp only [rule,Model.app_unary,fixed h]
  refine ⟨(1 : Nat),?_,?_⟩
  · rw [Split.constant,nullary _ _ (g := ⟨q.b,[]⟩) h.hb.symm]
    simp
  · simpa [model,ForkModel.model,fork,value,image,List.headD] using hn

theorem sound (h : Checked q x) (modelExists : P3 (Structural.standard (Split.std ps priority)) x) :
    ¬ ∃ fs, Writable x fs ∧ P2 (Structural.standard (Split.std ps priority)) x fs := by
  refine ForkModel.sound (q := q.fork) ?_ modelExists
  exact ⟨h.ground,h.start,h.ty,h.rules,by simp [fork],by simp [fork],fun _ => trivial,rfl,
    fun {_ m} => text (more := m) h,fun {m} σ ρ z =>
      ⟨initial_zero (more := m) h σ ρ z,initial_zero (more := m) h σ ρ z⟩,
    fun {m} => right (more := m) h⟩

theorem verified {id : String} {host : Exec.HostCompiler} (rules : Judgments)
    (ok : Exec.verify host x ⟨.undetermined id,.unfixed q⟩ = true) :
    (catalogueFor Backend.runtime (Structural.standard (Split.std ps priority)) rules).Holds x (.undetermined id) := by
  cases v : P1.refusal x with
  | some => simp [Exec.verify,v] at ok
  | none =>
    simp only [Exec.verify,v,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨.inr (.inr (.inr ⟨ok.1,.inr (.inr (.inr (.inl ⟨q,ok.2⟩)))⟩)),
      sound (checked ((P1.refusal_none x).mp v) ok.2)⟩

end KoreLean.Rulings.Unfixed
