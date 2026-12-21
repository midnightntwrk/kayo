import KoreLean.Registry.Witness
import KoreLean.Rulings.HeldModel

namespace KoreLean.Rulings.WordRule
open Builtin

variable {x : Request} {q : WordRule} {c : Choice} {more : Bool}
  {ps : Registry.Table} {priority : Choice → Formula → Option Nat}

structure Checked (q : WordRule) (x : Request) : Prop where
  start : x.start = .dv q.input q.initial
  ty : x.signature.result? x.start = some q.input
  rules : x.signature.rules = [q.rule]
  all : x.signature.sentences.all (q.profile x.signature) = true
  good : x.signature.sortOK [] (.app q.name []) = true
  decl : x.signature.declarations = []
  simple : MInt.compound x.signature = false
  name : MInt.name? q.name = some q.width
  loud : MInt.silent q.name = false
  size : 2 ≤ q.width
  ne : q.initial ≠ q.right
  diff : q.left ≠ q.right
  initial : q.outside q.initial = true
  left : q.outside q.left = true
  right : q.outside q.right = true
  mode : (MInt.widthPoint.key,"by-name") ∈ x.readings
  scope : ∃ V, x.signature.Presents V

theorem checked (valid : P1.Answerable x) (ok : q.checks x = true) : Checked q x := by
  obtain ⟨a,b,d,e,f,g,i,j,k,l,_,m,n,o,p,r,s,_⟩ := of_decide_eq_true ok
  exact ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,p,r,s,_,valid.1.requestPresents x⟩

theorem sorts (h : Checked q x) {n : String} {d : SortDecl} (hit : x.signature.sorts[n]? = some d) :
    Text.hookless x.signature (.app n []) = false ∧
    ((n = q.family ∧ d.params.length = 1 ∧ hookName? d.attrs = some "MINT.MInt") ∨
      (n = q.name ∧ d.params = [] ∧ hookName? d.attrs = none ∧ MInt.nat? d = none)) := by
  obtain ⟨_,pr⟩ := h.scope
  obtain ⟨mem,name⟩ := (pr.sort _ _).mp hit
  rw [← name]
  exact of_decide_eq_true (List.all_eq_true.mp h.all _ ((pr.text _).mpr mem))

theorem absent (h : Checked q x) {s k} (d : domainName? x.signature s = some k) : False := by
  match s with
  | .app _ [] =>
    rw [domainName?] at d
    obtain ⟨_,hit,rest⟩ := CheckedCall.bind_some d
    obtain ⟨nil,key⟩ := CheckedCall.guard_some rest
    rcases (sorts h hit).2 with ⟨_,len,_⟩|⟨_,_,off,_⟩
    · simp [List.isEmpty_iff.mp nil] at len
    · rw [off] at key; contradiction
  | .app _ (_::_) | .var _ => contradiction

theorem noDecl (h : Checked q x) {d} (mem : d ∈ x.signature.declarations) : False := by
  rw [h.decl] at mem
  contradiction

theorem noName (h : Checked q x) {g ts s k} (n : Collections.Named x.signature g ts s k) : False := by
  obtain ⟨_,decl,_⟩ := n
  exact noDecl h decl.1

theorem noAlias (h : Checked q x) (d l r) (m : Sentence.aliasDecl d l r ∈ x.signature.sentences) : False := by
  have := List.all_eq_true.mp h.all _ m
  contradiction

theorem index (h : Checked q x) : HookIndex x.signature := by
  intro n d found
  obtain ⟨_,pr⟩ := h.scope
  obtain ⟨mem,name⟩ := (pr.symbol _ _).mp found
  rcases mem with m|⟨l,r,m⟩
  · exact False.elim (noDecl h (Signature.mem_declarations.mpr ((pr.text _).mpr m)))
  · exact False.elim (noAlias h d l r ((pr.text _).mpr m))

theorem ax (h : Checked q x) {f} (mem : f ∈ x.signature.axioms) :
    asserted f = false ∧ hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false := by
  have test := List.all_eq_true.mp h.all _ (Signature.mem_axioms.mp mem)
  simpa [profile,and_assoc] using test

theorem flat (h : Checked q x) {a b} : ¬ Below x.signature a b := by
  intro edge
  induction edge with
  | trans _ _ ih _ => exact ih
  | edge e =>
    obtain ⟨f,mem,_,_,m,_⟩ := e
    have yes : hasAttr f.conventions "subsort" = true := List.any_eq_true.mpr ⟨_,m,by simp⟩
    exact Bool.false_ne_true ((ax h mem).2.1.symm.trans yes)

def edges (q : WordRule) (more : Bool) (s : KSort) (a b : Nat) :=
  s = q.input ∧ a = 0 ∧ (b = 1 ∨ (more = true ∧ b = 2))

abbrev model (q : WordRule) (more : Bool) : Model where
  Val := Nat
  carrier _ n := n < 2^q.width
  rel _ _ _ := False
  token s t n := s = q.input ∧
    ((∃ i : Int, MInt.parts? t = some (i,q.width) ∧ (i % (2^q.width : Nat)).toNat = n) ∨
      (q.outside t = true ∧ if t = q.right then n = 1 ∨ n = 2 else n = 0))
  step := q.edges more

theorem room (h : Checked q x) : 2 < 2^q.width :=
  Nat.lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) h.size)

def rep (q : WordRule) (c : Choice) (more : Bool) :
    Representation (MInt.words q.width c) (q.model more) q.input where
  encode := BitVec.toNat
  injective := fun _ _ eq => BitVec.toNat_inj.mp eq
  carrier n := ⟨fun lt => ⟨BitVec.ofNatLT n lt,rfl⟩,by rintro ⟨a,rfl⟩; exact a.isLt⟩
  tokens := by
    rintro t ⟨a,i,parts,fits,bits⟩ z
    constructor
    · rintro ⟨_,⟨j,p,rfl⟩|⟨bad,_⟩⟩
      · cases Option.some.inj (p.symm.trans parts)
        exact ⟨a,⟨_,parts,fits,bits⟩,bits⟩
      · simp [outside,parts] at bad
    · rintro ⟨b,⟨j,p,_,eq⟩,rfl⟩
      exact ⟨rfl,.inl ⟨j,p,eq.symm⟩⟩

theorem mint (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    MInt.Laws x.signature c (q.model more) := by
  refine ⟨index h,fun _ _ d => False.elim (absent h d),fun _ _ d => False.elim (absent h d),?_,?_⟩
  · intro _ _ hit
    obtain ⟨_,_,ts,_,_,rfl,_,_,lookup,silent,_,shape,_⟩ := MInt.family hit
    have nil := shape.resolve_right (by simp [h.simple])
    subst ts
    rcases (sorts h lookup).2 with ⟨_,_,_⟩|⟨rfl,_⟩
    · unfold MInt.disputed at hit
      simp only [Option.any_eq_true,decide_eq_true_eq] at hit
      grind
    · simp [h.loud] at silent
  · rintro _ w ⟨_,_,m,n,d,ts,rfl,hd,_,key,_,y,hy,len,shape,mark⟩
    have nil := shape.resolve_right (by simp [h.simple])
    subst ts
    have mEq : m = q.family := ((sorts h hd).2.resolve_right (by simp [key])).1
    have nEq : n = q.name := ((sorts h hy).2.resolve_left (by simp [len])).1
    subst m n
    have same : q.width = w := by
      rcases mark.nullary with (⟨eq,_⟩|⟨_,eq⟩|⟨bad,_⟩)|⟨bad,_⟩
      · exact Option.some.inj (h.name.symm.trans eq)
      · exact Option.some.inj (h.name.symm.trans eq)
      · rw [ext _ _ h.mode] at bad; contradiction
      · simp [h.loud] at bad
    subst w
    exact ⟨⟨q.rep c more,fun _ _ _ n => False.elim (noName h n),fun _ _ n => False.elim (noName h n),
      fun _ _ _ n => False.elim (noName h n),fun _ _ n => False.elim (noName h n),
      fun _ _ _ n => False.elim (noName h n),fun _ _ n => False.elim (noName h n),
      fun _ _ _ n => False.elim (noName h n),fun _ _ _ n => False.elim (noName h n)⟩⟩

theorem isolated (h : Checked q x) : Isolated x.signature (q.model more) := by
  refine ⟨fun _ _ d => False.elim (absent h d),fun _ _ d => False.elim (absent h d),?_,
    fun _ m => False.elim (noDecl h m),fun _ _ d => False.elim (absent h d),
    fun _ _ d => False.elim (noDecl h d.1),fun _ _ d => False.elim (noDecl h d.1),
    fun _ _ d => False.elim (noDecl h d.1),fun _ _ _ _ n => False.elim (noName h n),
    fun _ d => False.elim (absent h d),fun _ d => False.elim (absent h d),
    fun _ _ _ _ _ n => False.elim (noName h n)⟩
  intro s
  match s with
  | .app n [] =>
    cases hit : x.signature.sorts[n]? with
    | some d => exact (sorts h hit).1
    | none => simp [Text.hookless,hit]
  | .app _ (_::_) | .var _ => rfl

theorem floats (h : Checked q x) : BinaryFloat.Laws x.signature c (q.model more) := by
  let r : BinaryFloat.Interpretation x.signature c (q.model more) :=
    ⟨fun _ _ _ => False, fun _ _ d => False.elim (absent h d),
      (isolated h).ints,(isolated h).bools,(isolated h).interprets _ (by decide),fun _ _ _ => False,
      fun _ _ d => False.elim (absent h d),fun _ _ d => False.elim (absent h d)⟩
  exact ⟨index h,r,fun _ _ _ _ n => False.elim (noName h n)⟩

theorem sorted (h : Checked q x) : (q.model more).Sorted x.signature where
  nonempty := fun _ _ => ⟨0,Nat.two_pow_pos _⟩
  symbols := fun _ _ _ _ _ _ _ _ bad => False.elim bad
  tokens := by
    rintro _ _ _ z ⟨_,⟨i,_,rfl⟩|⟨_,bad⟩⟩
    · exact (BitVec.toNat_ofInt i (n := q.width)) ▸ (BitVec.ofInt q.width i).isLt
    · change Nat at z
      change z < 2^q.width
      have := room h
      split at bad <;> omega
  steps := by
    rintro _ _ _ ⟨_,rfl,b⟩
    have := room h
    change 0 < 2^q.width ∧ _
    rcases b with rfl|⟨_,rfl⟩ <;> change _ ∧ _ < 2^q.width <;> omega

abbrev standard (ps : Registry.Table) (p : Choice → Formula → Option Nat) :=
  Structural.standard (Split.std ps p)

theorem text (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    ModelsText (standard ps priority) x.signature c (fun _ => 50) (q.model more) := by
  have ctor {f} (hit : ConstructorAt x.signature c f) : False := by
    obtain ⟨_,d,_⟩ := hit
    exact noDecl h d.1
  have algebra : Algebra.Laws x.signature (q.model more) := Algebra.absent (fun _ m => False.elim (noDecl h m))
  have attr : AttributeLaws x.signature c (q.model more) := by
    refine ⟨fun _ _ yes => False.elim (ctor yes),algebra,?_,?_,?_,?_,?_,?_,?_,
      fun _ _ yes => False.elim (ctor yes),fun _ yes => False.elim (ctor yes),?_,
      fun _ yes => False.elim (ctor yes),fun _ yes => False.elim (ctor yes)⟩
    all_goals first | exact fun _ _ d => False.elim (noDecl h d.1) |
      exact fun _ _ d => False.elim (d.elim ctor (fun ⟨_,_,_,_,edge,_⟩ => flat h edge))
  have inj : (q.model more).InjectionLaws x.signature :=
    ⟨fun _ _ k => False.elim (flat h k),fun _ _ k => False.elim (flat h k),
      fun _ _ _ k => False.elim (flat h k),fun _ _ k => False.elim (flat h k),
      fun _ _ _ k => False.elim (flat h k)⟩
  have laws : Structural.Laws x.signature c (q.model more) := by
    have off {s} (test : Generation.covered x.signature s = true) : False := by
      simp [Generation.covered,h.decl] at test
    refine ⟨HookImages.absent (fun d _ => absent h d),
    fun _ _ sub => False.elim (flat h sub),
      fun _ _ sub => False.elim (flat h sub),
      fun _ _ sub => False.elim (flat h sub),fun _ _ _ m => False.elim (noDecl h m),fun _ d => False.elim (absent h d),
      (isolated h).partialMake c,⟨fun _ _ _ t => False.elim (off t),
        fun _ _ _ _ t => False.elim (off t),fun _ _ _ _ _ _ _ _ _ _ _ ⟨_,_,bad⟩ => False.elim bad⟩,
      ⟨fun _ _ _ k => False.elim (flat h k),fun _ _ k => False.elim (flat h k),?_⟩,
      algebra,fun _ _ _ _ _ _ _ _ _ _ d => False.elim (absent h d)⟩
    intro _ _ _ _ _ _ _ _ loose
    have no : x.signature.axioms.any (fun g => hasOverload g.conventions) = false :=
      List.any_eq_false.mpr fun _ m => by simp [(ax h m).2.2]
    simp [Separation.looseMember,no] at loose
  exact {
    sorted := sorted h
    attributes := attr
    sentences := fun _ m yes => False.elim (Bool.false_ne_true ((ax h m).1.symm.trans yes))
    aliases := fun d l r m => False.elim (noAlias h d l r m)
    units := Units.absent (fun _ m => False.elim (noDecl h m))
    injections := inj
    builtin := (isolated h).runtime (index h) inj (mint h ext) (floats h)
    extra := ⟨trivial,laws⟩ }

abbrev frame (q : WordRule) (x : Request) (std : Standard) (c : Choice) (more : Bool) : Frame :=
  ⟨std,x.signature,c,q.model more,fun _ => 50⟩

def val (q : WordRule) (more : Bool) : Valuation (q.model more) :=
  ⟨fun _ => 0,fun _ _ => False⟩

theorem token {t} (bad : q.outside t = true) (s : KSort) (a : Nat) :
    (q.model more).token s t a ↔ s = q.input ∧
      (if t = q.right then a = 1 ∨ a = 2 else a = 0) := by
  have no (i : Int) (p : MInt.parts? t = some (i,q.width)) : False := by
    simp [outside,p] at bad
  simp [bad]
  exact fun _ i p => False.elim (no i p)

theorem lhs (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (a : Nat) :
    (q.model more).denote σ ρ q.rule.lhs a ↔ q.generic.subst σ = q.input ∧ a = 0 := by
  change (q.model more).token _ q.left _ ↔ _
  rw [token h.left,ite_eq_right h.diff]

theorem rhs (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (a : Nat) :
    (q.model more).denote σ ρ q.rule.rhs a ↔ q.generic.subst σ = q.input ∧ (a = 1 ∨ a = 2) := by
  change (q.model more).token _ q.right _ ↔ _
  rw [token h.right,ite_eq_left rfl]

theorem initial_value (h : Checked q x) (a : Nat) :
    (q.model more).denotes (q.val more) x.start a ↔ a = 0 := by
  rw [h.start,Model.denotes,Model.denote,KSort.subst_id,token h.initial,ite_eq_right h.ne]
  simp

theorem realizes (h : Checked q x) (ext : ExtendsReadings c x.readings)
    (allowed : Registry.Admissible ps c) :
    (q.frame x (standard ps priority) c more).Realizes (standard ps priority) x := by
  have only (r : Rule) (mem : r ∈ x.signature.rules) : r = q.rule :=
    List.mem_singleton.mp (h.rules ▸ mem)
  refine ⟨rfl,rfl,ext,allowed,text h ext,?_,?_⟩
  · intro s r a σ ρ _ matchAt _
    obtain rfl := (only r matchAt.1).symm
    obtain ⟨eq,zero⟩ := (lhs h σ ρ a).mp matchAt.2.2.2.2
    exact ⟨1,⟨matchAt.2.2.1.symm.trans eq,zero,.inl rfl⟩,(rhs h σ ρ 1).mpr ⟨eq,.inl rfl⟩⟩
  · rintro _ _ b ⟨rfl,rfl,step⟩
    let σ : SortEnv := fun _ => .app q.name []
    have matched : (q.frame x (standard ps priority) c more).MatchAt q.input q.rule σ (q.val more) 0 :=
      ⟨by simp [h.rules],fun _ _ => h.good,rfl,
        fun _ _ => ⟨Nat.two_pow_pos _,fun _ bad => False.elim bad⟩,
        (lhs h σ _ 0).mpr ⟨rfl,rfl⟩⟩
    have hit := (rhs h σ (q.val more) b).mpr ⟨rfl,step.imp_right And.right⟩
    refine ⟨q.rule,σ,q.val more,⟨⟨σ,q.val more,matched,.inr ⟨b,hit⟩⟩,?_⟩,matched,hit⟩
    rintro r lt ⟨_,_,m,_⟩
    rw [only r m.1] at lt
    exact Int.lt_irrefl _ lt

/-- Registry validity alone supplies the choice shared by both frames. -/
theorem frames (h : Checked q x) (valid : Registry.Valid Registry.parameters x.readings) :
    ∃ c, (q.frame x (standard Registry.parameters priority) c false).Realizes
        (standard Registry.parameters priority) x ∧
      (q.frame x (standard Registry.parameters priority) c true).Realizes
        (standard Registry.parameters priority) x := by
  obtain ⟨c,ext,allowed⟩ := Registry.Valid.has_assignment valid
  exact ⟨c,realizes h ext allowed,realizes h ext allowed⟩

/-- The three executable checks suffice for the two frames. -/
theorem frames_of_checks (valid : P1.refusal x = none) (ok : q.checks x = true)
    (accepted : Registry.accepts Registry.parameters x.readings = true) :
    ∃ c, (q.frame x (standard Registry.parameters priority) c false).Realizes
        (standard Registry.parameters priority) x ∧
      (q.frame x (standard Registry.parameters priority) c true).Realizes
        (standard Registry.parameters priority) x :=
  frames (checked ((P1.refusal_none x).mp valid) ok) (Registry.accepts_iff.mp accepted)

theorem final (h : Checked q x) {std : Standard} (a : Nat) (ne : a ≠ 0) :
    (q.frame x std c more).Final q.input a := by
  rintro r ⟨σ,η,⟨mem,_,_,_,l⟩,_⟩
  change r ∈ x.signature.rules at mem
  rw [h.rules,List.mem_singleton] at mem
  subst r
  exact ne ((lhs h σ η a).mp l).2

theorem sound (h : Checked q x) (existsModel : P3 (standard ps priority) x) :
    ¬ ∃ fs, Writable x fs ∧ P2 (standard ps priority) x fs := by
  obtain ⟨_,c,_,ext,lawful⟩ := existsModel
  let w := q.frame x (standard ps priority) c false
  let v := q.frame x (standard ps priority) c true
  have hw : w.Realizes (standard ps priority) x := realizes h ext lawful.readings
  have hv : v.Realizes (standard ps priority) x := realizes h ext lawful.readings
  refine no_writable_answer (R := q.edges true) (ρ := q.val false) hw hv h.ty
    (fun _ _ => ⟨Nat.two_pow_pos _,fun _ bad => False.elim bad⟩) ?_
  intro same
  have hit : v.Fin q.input (v.M.denotes (q.val true) x.start) 2 :=
    ⟨⟨0,(initial_value h 0).mpr rfl,.cons ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩ (.refl _)⟩,final h 2 (by decide)⟩
  obtain ⟨⟨a,ha,path⟩,_⟩ := (same 2).mpr hit
  have eq := (initial_value (more := false) h a).mp ha
  subst a
  cases path with
  | cons edge rest =>
    rcases edge.2.2 with rfl|⟨bad,_⟩
    · exact (by decide : (1 : Nat) ≠ 2) (Frame.final_path hw.2.2.2 (final h 1 (by decide)) rest)
    · contradiction

theorem verified {id : String} {host : Exec.HostCompiler} (rules : Judgments)
    (ok : Exec.verify host x ⟨.undetermined id,.wordRule q⟩ = true) :
    (catalogueFor Backend.runtime (standard ps priority) rules).Holds x (.undetermined id) := by
  cases v : P1.refusal x with
  | some => simp [Exec.verify,v] at ok
  | none =>
    simp only [Exec.verify,v,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨.inr (.inr (.inr ⟨ok.1,.inr (.inr (.inr (.inr (.inr ⟨q,ok.2⟩))))⟩)),
      sound (checked ((P1.refusal_none x).mp v) ok.2)⟩

end KoreLean.Rulings.WordRule
