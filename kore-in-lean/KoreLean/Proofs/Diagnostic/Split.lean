import KoreLean.Proofs.Generated.PlainRuntime
import KoreLean.Rulings.Catalogue
import KoreLean.Rulings.Structural
import KoreLean.Proofs.Primitive.Attributes

namespace KoreLean.Rulings.Split

open Builtin

def src (n : Nat) := if n = 0 then 1 else 2
def dst (n : Nat) := if n = 0 then 3 else 4

def output (q : Split) (h : String) (xs : List Nat) :=
  if h = q.left then src (xs.headD 0)
  else if h = q.right then dst (xs.headD 0)
  else if q.shared || h != q.extra then 0 else 5

def edges (q : Split) (more : Bool) (s : KSort) (a b : Nat) : Prop :=
  s = q.sort ∧ ((a = 1 ∧ b = 3) ∨ (q.shared = true ∧ a = 2 ∧ b = 4) ∨
    (more = true ∧ a = 1 ∧ b = 4))

def model (q : Split) (more : Bool) : Model where
  Val := Nat
  carrier _ _ := True
  rel h xs z := z = q.output h.name xs ∨ (q.shared = false ∧ h.name = q.right ∧ z = 4)
  token _ _ _ := False
  step := q.edges more

variable {q : Split} {x : Request} {more : Bool} {c : Choice}

structure Checked (q : Split) (x : Request) : Prop where
  ne : q.left ≠ q.right
  key : q.seed ≠ q.right
  seed : q.shared = true → q.seed ≠ q.left
  ground : q.sort.ground = true
  start : x.start = q.side q.left (constant q.seed)
  ty : x.signature.result? x.start = some q.sort
  only : x.signature.rules = [q.rule]
  decl : Primitive.Declarations .integer x.signature
  plainSorts : NoDomains x.signature
  free : x.signature.declarations.all q.free = true
  facts : ∀ f ∈ x.signature.axioms, asserted f = true → q.law f.body = true

theorem checked (valid : P1.Answerable x) (ok : q.checks x = true) : Checked q x := by
  unfold checks at ok
  obtain ⟨a,b,d,g,s,t,r,p,n,u,_,f⟩ := of_decide_eq_true ok
  have pr := valid.1.requestPresents x
  refine ⟨a,b,d,g,s,t,r,⟨p,_,pr⟩,noDomains_sound pr n,u,?_⟩
  intro l mem asserted
  simpa [asserted] using List.all_eq_true.mp f l mem

theorem attributes (h : Checked q x) : AttributeLaws x.signature c (q.model more) := by
  have total (f : Operation) : (q.model more).Total f := fun xs _ => ⟨_,.inl rfl⟩
  have one {d : SymbolDecl} {f : Operation} (decl : Declared x.signature d f)
      (obligation : hasAttr d.attrs "function" = true ∨ constructorTerm d = true ∨
        bare d.attrs "functional" = true) : (q.model more).Functional f := by
    have no : q.shared = false → f.head.name ≠ q.right := by
      intro off eq
      have same : f.head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
      have test := List.all_eq_true.mp h.free d decl.1
      rw [same] at eq
      simp [free,off,eq] at test
      rcases obligation with tag|tag|tag <;> simp [tag] at test
    refine ⟨total f, ?_⟩
    rintro xs _ y z (hy|⟨off,eq,_⟩) (hz|⟨off',eq',_⟩)
    · exact hy.trans hz.symm
    · exact False.elim (no off' eq')
    · exact False.elim (no off eq)
    · exact False.elim (no off eq)
  refine {
    presentation := fun _ _ ctor => False.elim (h.decl.noConstructor ctor.raw)
    algebraic := Algebra.absent h.decl.formless
    functionBoundAt := ?_
    totalBound := fun _ f _ _ _ => total f
    ctorTotal := fun _ f _ _ => total f
    ctorCount := fun _ _ decl mark _ => one decl (.inr (.inl mark))
    functional := fun _ _ decl mark _ => one decl (.inr (.inr mark))
    uniqueOutput := fun _ _ decl mark => False.elim (Bool.false_ne_true
      ((h.decl.marks decl).2.1.symm.trans mark))
    injective := fun _ _ decl mark => False.elim (Bool.false_ne_true
      ((h.decl.marks decl).2.1.symm.trans mark))
    constructorTotal := fun _ f _ => total f
    monoAt := fun _ ctor => False.elim (h.decl.noConstructor ctor.raw)
    apartAt := fun _ _ site =>
      False.elim (h.decl.noConstructor (constructor_of_flat (fun _ _ => h.decl.noEdge) site))
    cover := fun _ ctor => False.elim (h.decl.noConstructor ctor.raw)
    finite := fun _ ctor => False.elim (h.decl.noConstructor ctor.raw) }
  intro d f decl fn
  apply (one decl (.inl ?_)).2
  rcases fn with mark|⟨_,mark⟩
  · exact List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp mark, by simp⟩
  · exact mark

theorem fact (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more))
    (p : Pat) (ok : q.law p = true) (z : Nat) :
    (q.model more).denote σ ρ p z := by
  unfold law at ok
  split at ok
  next v _ _ _ _ _ =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
    refine ⟨q.output q.seed [], trivial, trivial, ?_⟩
    intro y
    rcases ok with ⟨off, (⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;>
      simp [constant, Model.denoteArgs, Model.denote, model, Valuation.put, off, Head.subst,h.key]
  next =>
    obtain ⟨off,al,ar,ae,bl,br,be⟩ := of_decide_eq_true ok
    refine ⟨trivial,?_⟩
    rintro ⟨⟨a,_⟩,b⟩
    have left := Model.app_nullary.mp a
    have right := Model.app_nullary.mp b
    rw [be] at bl br
    simp [model,Head.subst,output,off,al,ar,ae,bl,br,be] at left right
    omega
  next =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
    obtain ⟨⟨off,rfl⟩,rfl⟩ := ok
    refine ⟨trivial, ?_⟩
    simp [constant,Model.denote,Model.denoteArgs,Model.binary,model,Head.subst,output,h.ne,h.ne.symm,
      src,dst]
    rintro rfl
    simp
  next => trivial
  next => contradiction

abbrev std (ps : Registry.Table) (priority : Choice → Formula → Option Nat) :=
  Backend.runtime.registryStandard ps priority

variable {ps : Registry.Table} {priority : Choice → Formula → Option Nat}

theorem structural (h : Checked q x) : Structural.Laws x.signature c (q.model more) := by
  have noDom {s k} (dom : domainName? x.signature s = some k) : False := by
    match s with
    | .app n [] =>
      rw [domainName?] at dom
      obtain ⟨d,found,rest⟩ := CheckedCall.bind_some dom
      obtain ⟨_,hook⟩ := CheckedCall.guard_some rest
      rw [(h.plainSorts.lookup n d found).1] at hook
      cases hook
    | .app _ (_::_) | .var _ => cases dom
  have noCtorDecl {d} (mem : d ∈ x.signature.declarations) : bare d.attrs "constructor" = false := by
    have check := h.decl.checked
    unfold Primitive.declarationShape at check
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp check _ (Signature.mem_declarations.mp mem))).2).1
  have noCover {s} (cov : Generation.covered x.signature s = true) : False := by
    simp only [Generation.covered,Bool.and_eq_true,List.any_eq_true] at cov
    obtain ⟨d,mem,yes⟩ := cov.2
    have mark : bare d.attrs "constructor" = true := by
      simp only [Bool.and_eq_true,stableConstructor] at yes
      exact yes.1.1
    exact Bool.false_ne_true ((noCtorDecl mem).symm.trans mark)
  have noFree {g} (fr : Generation.free x.signature g = true) : False := by
    simp only [Generation.free,Bool.and_eq_true] at fr
    cases found : x.signature.symbols[g.name]? with
    | none => simp [found] at fr
    | some d =>
      simp only [found,Option.any_some,Bool.and_eq_true] at fr
      obtain ⟨_,pr⟩ := h.decl.presents
      obtain ⟨src,_⟩ := (pr.symbol _ _).mp found
      rcases src with sym | ⟨l,r,al⟩
      · exact Bool.false_ne_true
          ((noCtorDecl (Signature.mem_declarations.mpr ((pr.text _).mpr sym))).symm.trans fr.1.1.1.2)
      · exact h.decl.noAlias d l r ((pr.text _).mpr al)
  refine ⟨HookImages.absent (fun dom _ => noDom dom),
    fun _ _ sub => False.elim (h.decl.noEdge sub),
    fun _ _ sub => False.elim (h.decl.noEdge sub),
    fun _ _ sub => False.elim (h.decl.noEdge sub),
    fun _ _ d mem site => False.elim (Bool.false_ne_true ((noCtorDecl mem).symm.trans (by
      simp only [Collapse.sole,stableConstructor,Bool.and_eq_true] at site
      exact site.1.1.1.1.1.1.1))),
    fun _ dom => False.elim (noDom dom),
    fun _ _ _ _ _ dom => False.elim (noDom dom),
    ⟨fun _ _ _ cov => False.elim (noCover cov),
     fun _ _ _ _ cov => False.elim (noCover cov),
     fun _ _ _ _ _ _ fr => False.elim (noFree fr)⟩,
    ⟨fun _ _ _ sub => False.elim (h.decl.noEdge sub),
     fun _ _ sub => False.elim (h.decl.noEdge sub),
     fun _ _ _ _ _ decl _ _ _ _ _ mark => False.elim (Bool.false_ne_true ((noCtorDecl decl.1).symm.trans mark))⟩,
    Algebra.absent h.decl.formless,
    fun _ _ _ _ _ _ _ _ _ _ dom => False.elim (noDom dom)⟩

theorem text (h : Checked q x) :
    ModelsText (Structural.standard (std ps priority)) x.signature c (fun _ => 50) (q.model more) where
  sorted := ⟨fun _ _ => ⟨(0 : Nat),trivial⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  sentences := fun f mem active _ => EquationOrder.of_satisfies
    (fun _ _ σ _ ρ _ z _ => fact h σ ρ _ (h.facts f mem active) z)
  aliases := fun d l r mem => False.elim (h.decl.noAlias d l r mem)
  attributes := attributes h
  units := h.decl.units
  injections := h.decl.injections _
  builtin := Backend.runtime_preserves _ _ _ h.plainSorts h.decl.index (h.decl.injections _)
  extra := ⟨trivial,structural h⟩

def frame (q : Split) (x : Request) (theory : Standard) (c : Choice) (more : Bool) : Frame :=
  ⟨theory,x.signature,c,q.model more,fun _ => 50⟩

def input (q : Split) (ρ : Valuation (q.model more)) (n : Nat) : Prop :=
  if q.shared then ρ.sets q.var n else n = 0

theorem left_iff (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (z : Nat) :
    (q.model more).denote σ ρ q.rule.lhs z ↔ ∃ n, q.input ρ n ∧ z = src n := by
  cases e : q.shared <;>
    simp [rule,Rule.lhs,side,constant,e,Model.denote,Model.denoteArgs,model,Head.subst,output,h.ne,input,var]
  constructor
  · rintro ⟨_,⟨n,rfl,mem⟩,eq⟩; exact ⟨n,mem,eq⟩
  · rintro ⟨n,mem,eq⟩; exact ⟨[n],⟨n,rfl,mem⟩,eq⟩

theorem right_iff (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (z : Nat) :
    (q.model more).denote σ ρ q.rule.rhs z ↔
      (∃ n, q.input ρ n ∧ z = dst n) ∨ (q.shared = false ∧ z = 4) := by
  cases e : q.shared <;>
    simp [rule,side,constant,e,Model.denote,Model.denoteArgs,model,Head.subst,output,h.ne.symm,input,var]
  constructor
  · rintro ⟨_,⟨n,rfl,mem⟩,eq⟩; exact ⟨n,mem,eq⟩
  · rintro ⟨n,mem,eq⟩; exact ⟨[n],⟨n,rfl,mem⟩,eq⟩

theorem initial (h : Checked q x) (ρ : Valuation (q.model more)) (z : Nat) :
    (q.model more).denotes ρ x.start z ↔ z = 1 := by
  rw [h.start]
  cases e : q.shared
  · simp [side,constant,e,Model.denotes,Model.denote,Model.denoteArgs,model,Head.subst,output,h.ne,src]
  · simp [side,constant,e,Model.denotes,Model.denote,Model.denoteArgs,model,Head.subst,output,h.seed e,h.key,src]

variable {theory : Standard}

theorem only (h : Checked q x) {r : Rule}
    (mem : r ∈ (q.frame x theory c more).sig.rules) : r = q.rule := by
  change r ∈ x.signature.rules at mem
  rw [h.only] at mem
  exact List.mem_singleton.mp mem

theorem positive (h : Checked q x) : (q.frame x theory c more).Positive := by
  intro t r a σ ρ _ hm _
  obtain rfl := (only (theory := theory) (more := more) (c := c) h hm.1).symm
  have same : q.sort.subst σ = t := hm.2.2.1
  rw [KSort.subst_ground σ _ h.ground] at same
  subst t
  obtain ⟨n,hin,eq⟩ := (left_iff (more := more) h σ ρ a).mp hm.2.2.2.2
  refine ⟨dst n, ⟨rfl,?_⟩,(right_iff h σ ρ _).mpr (.inl ⟨n,hin,rfl⟩)⟩
  subst a
  by_cases zero : n = 0
  · subst n; exact .inl ⟨rfl,rfl⟩
  · have yes : q.shared = true := by
      cases e : q.shared <;> simp [input,e,zero] at hin ⊢
    exact .inr (.inl ⟨yes,by simp [src,zero],by simp [dst,zero]⟩)

def allValues (q : Split) (more : Bool) : Valuation (q.model more) :=
  ⟨fun _ => (0 : Nat),fun _ _ => True⟩

theorem closure (h : Checked q x) (t : KSort) (a b : Nat) (step : q.edges more t a b) :
    (q.frame x theory c more).Transition t a b := by
  obtain ⟨rfl,step⟩ := step
  let ρ := q.allValues more
  have hit : ∀ n, q.shared = true ∨ n = 0 → q.input ρ n := by
    intro n hn
    cases e : q.shared
    · simpa [input,e] using hn
    · simp [input,e,ρ,allValues]
  have lhs : (q.model more).denote KSort.var ρ q.rule.lhs a := by
    apply (left_iff h _ _ _).mpr
    rcases step with ⟨rfl,_⟩|⟨active,rfl,_⟩|⟨_,rfl,_⟩
    · exact ⟨0,hit _ (.inr rfl),rfl⟩
    · exact ⟨1,hit _ (.inl active),rfl⟩
    · exact ⟨0,hit _ (.inr rfl),rfl⟩
  have rhs : (q.model more).denote KSort.var ρ q.rule.rhs b := by
    apply (right_iff h _ _ _).mpr
    rcases step with ⟨_,rfl⟩|⟨active,_,rfl⟩|⟨_,_,rfl⟩
    · exact .inl ⟨0,hit _ (.inr rfl),rfl⟩
    · exact .inl ⟨1,hit _ (.inl active),rfl⟩
    · cases e : q.shared
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl ⟨1,hit _ (.inl e),rfl⟩
  have matched : (q.frame x theory c more).MatchAt q.sort q.rule KSort.var ρ a :=
    ⟨show q.rule ∈ x.signature.rules by simp [h.only],
      fun _ mem => False.elim (List.not_mem_nil mem),KSort.subst_id _,fun _ _ =>
        ⟨trivial,fun _ _ => trivial⟩,lhs⟩
  refine ⟨q.rule,KSort.var,ρ,⟨⟨KSort.var,ρ,matched,.inr ⟨b,?_⟩⟩,?_⟩,matched,rhs⟩
  · have eq : beforeEnsures q.rule.post q.rule.rhs = q.rule.rhs := by
      cases e : q.shared <;> simp [rule,side,constant,e,beforeEnsures]
    rw [eq]
    exact rhs
  · rintro r lt ⟨_,_,hm,_⟩
    rw [only (theory := theory) (c := c) (more := more) h hm.1] at lt
    exact (Int.lt_irrefl _) lt

theorem final (h : Checked q x) (n : Nat) (hn : n = 3 ∨ n = 4) :
    (q.frame x theory c more).Final q.sort n := by
  rintro r ⟨σ,ρ,matchAt,_⟩
  have eq := only (theory := theory) (c := c) (more := more) h matchAt.1
  subst r
  obtain ⟨i,_,hit⟩ := (left_iff h σ ρ n).mp matchAt.2.2.2.2
  unfold src at hit
  split at hit <;> omega

theorem realizes (h : Checked q x) (ext : ExtendsReadings c x.readings)
    (allowed : Registry.Admissible ps c) :
    (q.frame x (Structural.standard (std ps priority)) c more).Realizes
      (Structural.standard (std ps priority)) x :=
  ⟨rfl,rfl,ext,allowed,text h,positive h,closure h⟩

theorem sound (h : Checked q x) (existsModel : P3 (Structural.standard (std ps priority)) x) :
    ¬ ∃ fs, Writable x fs ∧ P2 (Structural.standard (std ps priority)) x fs := by
  obtain ⟨_,c,_,ext,lawful⟩ := existsModel
  let w := q.frame x (Structural.standard (std ps priority)) c false
  let v := q.frame x (Structural.standard (std ps priority)) c true
  have hw : w.Realizes (Structural.standard (std ps priority)) x := realizes h ext lawful.readings
  have hv : v.Realizes (Structural.standard (std ps priority)) x := realizes h ext lawful.readings
  let ρ := q.allValues false
  refine no_writable_answer (R := q.edges true) (ρ := ρ) hw hv h.ty
    (fun _ _ => ⟨trivial,fun _ _ => trivial⟩) ?_
  intro same
  have hit : v.Fin q.sort (v.M.denotes (q.allValues true) x.start) (4 : Nat) :=
    ⟨⟨(1 : Nat),(initial h _ _).mpr rfl,.cons ⟨rfl,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩ (.refl _)⟩,
      final h _ (.inr rfl)⟩
  obtain ⟨⟨a,ha,path⟩,_⟩ := (same (4 : Nat)).mpr hit
  have eq := (initial h ρ a).mp ha
  subst a
  cases path with
  | @cons _ y _ edge rest =>
    have step : q.edges false q.sort 1 y := edge
    rcases step.2 with ⟨_,eq⟩|⟨_,bad,_⟩|⟨bad,_⟩
    · have hf : w.Final q.sort y := final h _ (.inl eq)
      have impossible : (3 : Nat) = 4 := eq.symm.trans (Frame.final_path hw.2.2.2 hf rest)
      contradiction
    · contradiction
    · contradiction

theorem verified {id : String} {host : Exec.HostCompiler} (rules : Judgments)
    (ok : Exec.verify host x ⟨.undetermined id,.split q⟩ = true) :
    (catalogueFor Backend.runtime (Structural.standard (std ps priority)) rules).Holds x (.undetermined id) := by
  cases v : P1.refusal x with
  | some => simp [Exec.verify,v] at ok
  | none =>
    simp only [Exec.verify,v,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨.inr (.inr (.inr ⟨ok.1,.inl ⟨q,ok.2⟩⟩)),sound (checked ((P1.refusal_none x).mp v) ok.2)⟩

end KoreLean.Rulings.Split

namespace KoreLean.Rulings

/-- The two completions agree on every symbol and token. The rule
    permits either successor. One frame includes the second edge. -/
structure ForkModel where
  sort : KSort
  initial : Pat
  lhs : Pat
  rhs : Pat
  attrs : Attrs
  other : Nat
  carrier : KSort → Nat → Prop
  rel : Head → List Nat → Nat → Prop
  token : KSort → String → Nat → Prop

namespace ForkModel

def edges (q : ForkModel) (more : Bool) (s : KSort) (a b : Nat) :=
  s = q.sort ∧ a = 0 ∧ (b = 1 ∨ (more = true ∧ b = q.other))

abbrev model (q : ForkModel) (more : Bool) : Model :=
  ⟨Nat,q.carrier,q.rel,q.token,q.edges more⟩

def rule (q : ForkModel) : Rule := ⟨[],q.sort,q.lhs,q.rhs,q.attrs,none,none⟩

def frame (q : ForkModel) (x : Request) (std : Standard) (c : Choice) (more : Bool) : Frame :=
  ⟨std,x.signature,c,q.model more,fun _ => 50⟩

def val (q : ForkModel) (more : Bool) : Valuation (q.model more) :=
  ⟨fun _ => (0 : Nat),fun _ _ => False⟩

variable {theory : Standard} {q : ForkModel} {x : Request} {c : Choice} {more : Bool}
  {std : Standard}

structure Valid (q : ForkModel) (x : Request) (std : Standard) : Prop where
  ground : q.sort.ground = true
  start : x.start = q.initial
  ty : x.signature.result? x.start = some q.sort
  rules : x.signature.rules = [q.rule]
  nz : q.other ≠ 0
  ne : q.other ≠ 1
  zero : ∀ s, q.carrier s 0
  plain : beforeEnsures none q.rhs = q.rhs
  text : ∀ {c more}, ExtendsReadings c x.readings →
    ModelsText std x.signature c (fun _ => 50) (q.model more)
  left : ∀ {more} σ (ρ : Valuation (q.model more)) (z : Nat),
    ((q.model more).denote σ ρ q.lhs z ↔ z = 0) ∧
    ((q.model more).denote σ ρ q.initial z ↔ z = 0)
  right : ∀ {more} σ (ρ : Valuation (q.model more)) (n : Nat), n = 1 ∨ n = q.other →
    (q.model more).denote σ ρ q.rhs n

theorem only (h : Valid q x std) {r : Rule}
    (mem : r ∈ (q.frame x theory c more).sig.rules) : r = q.rule := by
  change r ∈ x.signature.rules at mem
  rw [h.rules] at mem
  exact List.mem_singleton.mp mem

theorem realizes (h : Valid q x std) (ext : ExtendsReadings c x.readings)
    (allowed : std.admissible c) :
    (q.frame x std c more).Realizes std x := by
  have single := @only std q x c more std h
  refine ⟨rfl,rfl,ext,allowed,h.text ext,?_,?_⟩
  · intro s r a σ ρ _ hm _
    obtain rfl := (single hm.1).symm
    have eq : q.sort.subst σ = s := hm.2.2.1
    rw [KSort.subst_ground σ _ h.ground] at eq
    exact ⟨(1 : Nat),⟨eq.symm,(h.left _ _ _).1.mp hm.2.2.2.2,.inl rfl⟩,h.right σ ρ 1 (.inl rfl)⟩
  · rintro _ a b ⟨rfl,rfl,step⟩
    let ρ := q.val more
    have hit : (q.model more).denotes ρ q.rule.rhs b := by
      rcases step with rfl|⟨_,rfl⟩
      · exact h.right _ _ 1 (.inl rfl)
      · exact h.right _ _ q.other (.inr rfl)
    have matched : (q.frame x std c more).MatchAt q.sort q.rule KSort.var ρ
        (0 : Nat) :=
      ⟨by change q.rule ∈ x.signature.rules; simp [h.rules],
        fun _ mem => False.elim (List.not_mem_nil mem),KSort.subst_id _,
        fun _ _ => ⟨h.zero _,fun _ bad => False.elim bad⟩,(h.left _ _ _).1.mpr rfl⟩
    have enabled : (q.model more).denotes ρ (beforeEnsures none q.rhs) b := by
      rw [h.plain]
      exact hit
    refine ⟨q.rule,KSort.var,ρ,⟨⟨KSort.var,ρ,matched,.inr ⟨b,enabled⟩⟩,?_⟩,matched,hit⟩
    rintro r lt ⟨_,_,hm,_⟩
    rw [single hm.1] at lt
    exact (Int.lt_irrefl _) lt

theorem final (h : Valid q x std) (n : Nat) (hn : n ≠ 0) :
    (q.frame x theory c more).Final q.sort n := by
  rintro r ⟨σ,ρ,hm,_⟩
  obtain rfl := (only (theory := theory) (c := c) (more := more) h hm.1).symm
  exact hn ((h.left σ ρ n).1.mp hm.2.2.2.2)

theorem sound (h : Valid q x std) (modelExists : P3 std x) :
    ¬ ∃ fs, Writable x fs ∧ P2 std x fs := by
  obtain ⟨_,c,_,ext,lawful⟩ := modelExists
  let w := q.frame x std c false
  let v := q.frame x std c true
  have hw : w.Realizes std x := realizes h ext lawful.readings
  have hv : v.Realizes std x := realizes h ext lawful.readings
  refine no_writable_answer (R := q.edges true) (ρ := q.val false) hw hv h.ty
    (fun _ _ => ⟨h.zero _,fun _ bad => False.elim bad⟩) ?_
  rw [h.start]
  intro same
  have nz : q.other ≠ 0 := h.nz
  have ne : q.other ≠ 1 := h.ne
  have hit : v.Fin q.sort (v.M.denotes (q.val true) q.initial) q.other :=
    ⟨⟨(0 : Nat),(h.left _ _ _).2.mpr rfl,.cons ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩ (.refl _)⟩,
      final h _ nz⟩
  obtain ⟨⟨a,ha,path⟩,_⟩ := (same q.other).mpr hit
  have eq := (h.left (more := false) KSort.var (q.val false) a).2.mp ha
  subst a
  generalize ht : q.other = t at path nz ne
  cases path with
  | refl => exact nz rfl
  | cons edge rest =>
    rcases edge.2.2 with eq|⟨bad,_⟩
    · apply ne
      symm
      exact eq.symm.trans
        (Frame.final_path hw.2.2.2 (final h _ (by rw [eq]; decide)) rest)
    · contradiction

end ForkModel
end KoreLean.Rulings
