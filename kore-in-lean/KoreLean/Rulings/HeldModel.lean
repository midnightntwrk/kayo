import KoreLean.Proofs.Diagnostic.Loose
import KoreLean.Rulings.Structural

namespace KoreLean.Rulings.Held
open Builtin Collections

variable {q : Held} {x : Request} {c : Choice} {more : Bool}

structure Checked (q : Held) (x : Request) : Prop where
  ground : q.sort.ground = true
  distinct : q.sort ≠ Collections.item
  different : q.make ≠ q.wrap
  inputG : q.input.ground = true
  dom : domainName? x.signature q.input = some "INT.Int"
  loose : intToken? q.loose = none
  count : intToken? q.count = some 0
  value : (intToken? q.value).isSome = true
  start : x.start = q.rule.lhs
  ty : x.signature.result? x.start = some q.sort
  rules : x.signature.rules = [q.rule]
  all : x.signature.sentences.all (q.profile x.signature) = true
  ctor : (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings
  range : (Collections.offRange.key,"no-value") ∈ x.readings
  opposed : unopposed x.signature = false
  presents : ∃ V, x.signature.Presents V

theorem checked (valid : P1.Answerable x) (ok : q.checks x = true) : Checked q x := by
  unfold checks at ok
  obtain ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,_,_,r,p⟩ := of_decide_eq_true ok
  exact ⟨a,b,d,e,f,g,i,j,k,l,m,n,o,r,p,_,valid.1.requestPresents x⟩

def pair : Nat → Nat → Nat
  | 0,b => 2*b
  | a+1,b => 2*pair a b + 1

theorem inject {a b i j} (eq : pair a b = pair i j) : a = i ∧ b = j := by
  induction a generalizing i with
  | zero => cases i <;> simp only [pair] at eq <;> omega
  | succ a ih =>
    cases i with
    | zero => simp only [pair] at eq; omega
    | succ i =>
      simp only [pair] at eq
      have := ih (i := i) (by omega)
      omega

theorem onto (z : Nat) : ∃ a b, pair a b = z := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    by_cases even : z % 2 = 0
    · exact ⟨0,z/2,by rw [pair]; omega⟩
    obtain ⟨a,b,eq⟩ := ih (z/2) (by omega)
    exact ⟨a+1,b,by rw [pair,eq]; omega⟩

/-- Zero is empty. Each nonempty list has a positive code, with its
    head and tail recoverable by injectivity of the pairing function. -/
def pack : List Nat → Nat
  | [] => 0
  | x::xs => pair x (pack xs) + 1

theorem pack_injective {xs ys} (eq : pack xs = pack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pack]
  | cons x xs ih =>
    cases ys with
    | nil => simp [pack] at eq
    | cons y ys =>
      obtain ⟨rfl,same⟩ := inject (Nat.succ.inj eq)
      rw [ih same]

def output (q : Held) (name : String) : List Nat → Option Nat
  | [a,b] =>
    if name = q.wrap then some (pair a b + 1)
    else if name = q.make then
      (Sequence.makeWindow (Loose.decode a)).front.map fun n => pack (List.replicate n b)
    else some 0
  | [a] => some (if name = q.item then a else pack [a])
  | _ => some 0

def fork (q : Held) : ForkModel :=
  ⟨q.sort,q.rule.lhs,q.rule.lhs,q.rule.rhs,q.attrs,3,fun _ _ => True,
    fun g xs y => q.output g.name xs = some y,
    fun _ t y => match intToken? t with
      | some i => Loose.encode i = y
      | none => y ≤ 1⟩

abbrev model (q : Held) (more : Bool) := q.fork.model more

theorem noAlias (h : Checked q x) (d l r) : Sentence.aliasDecl d l r ∉ x.signature.sentences :=
  fun mem => Bool.false_ne_true (List.all_eq_true.mp h.all _ mem)

theorem index (h : Checked q x) : HookIndex x.signature := by
  intro n d found _
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨source,name⟩ := (pr.symbol _ _).mp found
  rcases source with sym | ⟨l,r,alias⟩
  · exact ⟨Signature.mem_declarations.mpr ((pr.text _).mpr sym),name⟩
  · exact False.elim (noAlias h _ _ _ ((pr.text _).mpr alias))

theorem sentence (h : Checked q x) {f : Formula} (mem : f ∈ x.signature.axioms) :
    hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false ∧ (asserted f = true → q.law f.body = true) :=
  of_decide_eq_true (List.all_eq_true.mp h.all _ (Signature.mem_axioms.mp mem))

theorem noBelow (h : Checked q x) {s t} : ¬ Below x.signature s t := by
    intro edge
    induction edge with
    | trans _ _ ih _ => exact ih
    | edge edge =>
      obtain ⟨f,mem,i,j,attr,_⟩ := edge
      have hit : hasAttr f.conventions "subsort" = true := List.any_eq_true.mpr ⟨_,attr,by simp⟩
      rw [(sentence h mem).1] at hit
      contradiction

theorem noFamily (h : Checked q x) {name reading : String} :
    Separation.looseMember x.signature name reading ≠ true := by
  intro member
  simp only [Separation.looseMember,Bool.and_eq_true] at member
  obtain ⟨f,mem,mark⟩ := List.any_eq_true.mp member.1.1.1
  rw [(sentence h mem).2.1] at mark
  contradiction

theorem injections (h : Checked q x) (M : Model) : M.InjectionLaws x.signature := by
  exact ⟨fun _ _ k => False.elim (noBelow h k),fun _ _ k => False.elim (noBelow h k),
    fun _ _ _ k => False.elim (noBelow h k),fun _ _ k => False.elim (noBelow h k),
    fun _ _ _ k => False.elim (noBelow h k)⟩

theorem marksOf (h : Checked q x) {d : SymbolDecl} (mem : d ∈ x.signature.declarations) :
    q.Allowed d :=
  of_decide_eq_true (List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem))

theorem sorts (h : Checked q x) {n : String} {d : SortDecl}
    (found : x.signature.sorts[n]? = some d) :
    Text.hookless x.signature (.app n []) = false ∧
    (hookName? d.attrs = none ∨ hookName? d.attrs = some "INT.Int" ∨
      hookName? d.attrs = some "LIST.List") := by
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨mem,name⟩ := (pr.sort _ _).mp found
  rw [← name]
  exact of_decide_eq_true (List.all_eq_true.mp h.all _ ((pr.text _).mpr mem))

theorem scalarOnly (h : Checked q x) {s k} (found : domainName? x.signature s = some k) :
    k = "INT.Int" ∨ k = "LIST.List" := by
  match s with
  | .app n [] =>
    rw [domainName?] at found
    obtain ⟨d,ok,rest⟩ := CheckedCall.bind_some found
    obtain ⟨_,key⟩ := CheckedCall.guard_some rest
    change hookName? d.attrs = some k at key
    simpa [key] using (sorts h ok).2
  | .app _ (_::_) | .var _ => contradiction

theorem hooks (h : Checked q x) {g as s k} (named : Named x.signature g as s k) :
    (k = "LIST.make" ∧ g.name ≠ q.wrap) ∨ (k = "LIST.element" ∧ g.name ≠ q.item) := by
  obtain ⟨d,decl,key⟩ := named
  have name : g.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
  simpa [key,name] using (marksOf h decl.1).2.1

def intRep (q : Held) (more : Bool) (s : KSort) : Representation integers (q.model more) s where
  encode := Loose.encode
  injective := Loose.enc_inj
  carrier z := ⟨fun _ => Loose.enc_onto z,fun _ => trivial⟩
  tokens := by
    rintro t ⟨a,ha⟩ z
    change intToken? t = some a at ha
    change q.fork.token s t z ↔ ∃ i : Int, intToken? t = some i ∧ Loose.encode i = z
    simp [fork,ha]

theorem encoded {t} (ri : Representation integers (q.model more) t) (n : Int) :
    ri.encode n = Loose.encode n := by
  have lit : integers.literal (toString n) n := intToken?_repr n
  have hit := (ri.tokens _ ⟨n,lit⟩ _).mpr ⟨n,lit,rfl⟩
  obtain ⟨i,spells,e⟩ := ((intRep q more t).tokens _ ⟨n,lit⟩ _).mp hit
  have : i = n := Option.some.inj ((show intToken? (toString n) = some i from spells).symm.trans
    (intToken?_repr n))
  subst i
  exact e.symm

theorem makeName (h : Checked q x) {g as s} (named : Named x.signature g as s "LIST.make") :
    g.name = q.make := by
  obtain ⟨d,decl,key⟩ := named
  have name : g.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
  exact name.trans ((marksOf h decl.1).2.2.2.2.2.1 key)

theorem made (h : Checked q x) {g as s} (named : Named x.signature g as s "LIST.make")
    {t} (ri : Representation integers (q.model more) t) (n : Int) (hn : 0 ≤ n) (b z : Nat) :
    (q.model more).rel g [ri.encode n,b] z ↔ pack (List.replicate n.toNat b) = z := by
  rw [encoded ri]
  change q.output g.name [Loose.encode n,b] = some z ↔ _
  simp [output,makeName h named,h.different,Loose.decode_encode,Sequence.makeWindow,hn]

theorem partialMake (h : Checked q x) : PartialMake x.signature c (q.model more) := by
  intro _ g t s named _ _ _ n neg
  refine ⟨Loose.encode n,trivial,?_,?_⟩
  · change q.fork.token t (toString n) (Loose.encode n)
    simp only [fork,intToken?_repr]
  · intro b _ z
    change q.output g.name [Loose.encode n,b] ≠ some z
    simp [output,makeName h named,h.different,Loose.decode_encode,Sequence.makeWindow,Int.not_le.mpr neg]

theorem observers (h : Checked q x) : Sequence.Observers.Laws x.signature (q.model more) := by
  intro s _ _ _ _
  refine ⟨⟨pack,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro _ key; have := hooks h key; simp at this
  · intro g key a _ z
    have ne := ((hooks h key).resolve_left (by simp)).2
    change q.output g.name [a] = some z ↔ pack [a] = z
    simp [output,ne]
  · intro _ key; have := hooks h key; simp at this
  · intro _ key; have := hooks h key; simp at this
  · intro _ _ key _ ri n b hn _ z; exact made h key ri n hn b z
  · intro _ _ key; have := hooks h key; simp at this
  · intro _ _ _ key; have := hooks h key; simp at this
  · intro _ _ key; have := hooks h key; simp at this

theorem lists (h : Checked q x) : ListLaw x.signature (q.model more) := by
  intro s _ _
  refine ⟨(0 : Nat),trivial,fun _ _ k _ ri b _ z => made h k ri 0 (by decide) b z,?_,?_⟩
  · intro _ _ k _ ri n hn b _
    refine ⟨pack (List.replicate n.toNat b),trivial,fun z => made h k ri n hn b z,?_⟩
    intro _ _ key; have := hooks h key; simp at this
  · intro g _ z; exact ⟨Option.some.inj,congrArg some⟩

theorem isolated (h : Checked q x) : Isolated x.signature (q.model more) := by
  constructor
  · intro s k found
    rcases scalarOnly h found with rfl|rfl <;> decide
  · intro s _ found
    have := scalarOnly h found
    simp at this
  · intro s
    match s with
    | .app n [] =>
      cases found : x.signature.sorts[n]? with
      | some d => exact (sorts h found).1
      | none => simp [Text.hookless,found]
    | .app _ (_::_) | .var _ => rfl
  · intro d mem k key
    have p := (marksOf h mem).2.1
    simp [key] at p
    rcases p with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · exact fun s _ _ => ⟨intRep q more s⟩
  · intro d _ decl key
    have p := (marksOf h decl.1).2.1
    simp [key,addSpec] at p
  · intro d _ decl key
    have p := (marksOf h decl.1).2.1
    simp [key] at p
  · intro d _ decl key
    have p := (marksOf h decl.1).2.1
    simp [key,Division.spec] at p
  · intro _ _ _ _ ⟨d,decl,key⟩
    have p := (marksOf h decl.1).2.1
    simp [key,Arithmetic.Slice.rule,Arithmetic.Slice.key] at p
  · exact observers h
  · exact lists h
  · exact fun _ => partialMake h

theorem mint (h : Checked q x) : MInt.Laws x.signature c (q.model more) := by
  have bound : ∀ (m : String) (d : SortDecl), x.signature.sorts[m]? = some d → hookName? d.attrs ≠ some "MINT.MInt" := by
    intro _ _ found key
    have p := (sorts h found).2
    simp [key] at p
  refine ⟨index h,(isolated h).ints,(isolated h).bools,MInt.LiteralBound.absent bound,?_⟩
  rintro _ _ ⟨_,_,_,_,_,_,rfl,found,_,key,_⟩
  have p := (sorts h found).2
  simp [key] at p

theorem floats (h : Checked q x) : BinaryFloat.Laws x.signature c (q.model more) := by
  have absent {s} (f : domainName? x.signature s = some "FLOAT.Float") : False := by
    have a := scalarOnly h f
    simp at a
  let r : BinaryFloat.Interpretation x.signature c (q.model more) :=
    ⟨fun _ _ _ => False, fun _ _ hook => False.elim (absent hook),
      (isolated h).ints,(isolated h).bools,(isolated h).interprets _ (by decide),fun _ _ _ => False,
      fun _ _ hook => False.elim (absent hook),
      fun _ _ hook => False.elim (absent hook)⟩
  refine ⟨index h,r,?_⟩
  intro _ _ _ _ _ _ result graph _ args _ out
  have need := graph.needsFloat
  cases result with
  | fp | spread => exact False.elim (absent out.1)
  | int | bool | text =>
    cases args with
    | nil => exact False.elim need
    | @cons _ a _ _ _ _ arg _ =>
      cases a with
      | bool | int | text => exact False.elim need
      | fp | spread => exact False.elim (absent arg.1)

theorem attributes (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    AttributeLaws x.signature c (q.model more) := by
  have count := ext _ _ h.ctor
  have single (f : Operation) : (q.model more).SingleValued f :=
    fun _ _ _ _ a b => Option.some.inj (Eq.trans (Eq.symm a) b)
  have one {d f} (decl : Declared x.signature d f)
      (why : bare d.attrs "total" = true ∨ constructorTerm d = true ∨
        bare d.attrs "functional" = true ∨ bare d.attrs "injective" = true ∨
        bare d.attrs "constructor" = true) : (q.model more).Functional f := by
    have ne : f.head.name ≠ q.make := by
      have eq : f.head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
      intro bad
      obtain ⟨a,b,u,v,w⟩ := (marksOf h decl.1).2.2.2.1 (eq.symm.trans bad)
      simp [a,b,u,v,w] at why
    refine ⟨?_,single f⟩
    intro xs _
    change ∃ y, q.output f.head.name xs = some y
    unfold output
    split <;> simp [ne] <;> split <;> simp
  have shape {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
      (f.head.name = q.seed ∧ f.args.length = 0 ∧ f.result = q.sort) ∨
      (f.head.name = q.wrap ∧ f.args.length = 2 ∧ f.result = q.sort) ∨
      (f.head.name = q.item ∧ f.args.length = 1 ∧ f.result = Collections.item) := by
    obtain ⟨_,info⟩ := (marksOf h decl.1).2.2.1 mark
    rw [decl.2.2.2]
    rcases info with ⟨e,l,t⟩|⟨e,l,t⟩|⟨e,l,t⟩ <;>
      simp [SymbolDecl.operation,e,l,t,KSort.subst_ground _ _ h.ground,Collections.item,KSort.subst,KSort.substList]
  have len {ts vs} (ht : (q.model more).TypedArgs ts vs) : vs.length = ts.length := by
    induction ts generalizing vs with
    | nil => cases vs <;> first | rfl | contradiction
    | cons _ _ ih =>
      cases vs with
      | nil => contradiction
      | cons => exact congrArg Nat.succ (ih ht.2)
  have two {vs : List Nat} (l : vs.length = 2) : ∃ a b, vs = [a,b] := by
    match vs with
    | a::b::cs => simp at l; exact ⟨a,b,by simp [l]⟩
    | [] | [_] => simp at l
  have mono {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
      (q.model more).Injective f := by
    intro xs ys hx hy z ax ay
    have eq : q.output f.head.name xs = q.output f.head.name ys := Eq.trans ax (Eq.symm ay)
    rcases shape decl mark with ⟨_,l,_⟩|⟨tag,l,_⟩|⟨tag,l,_⟩
    · rw [List.length_eq_zero_iff.mp ((len hx).trans l),List.length_eq_zero_iff.mp ((len hy).trans l)]
    · obtain ⟨a,b,rfl⟩ := two ((len hx).trans l)
      obtain ⟨i,j,rfl⟩ := two ((len hy).trans l)
      simp [output,tag] at eq
      simp [(inject eq).1,(inject eq).2]
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ((len hx).trans l)
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp ((len hy).trans l)
      simp [output,tag] at eq
      rw [eq]
  refine {
    presentation := fun on => False.elim (Presentation.domain_excluded h.presents on h.dom)
    algebraic := Algebra.absent (fun _ m => (marksOf h m).1)
    functionBoundAt := fun _ f _ _ => single f
    totalBound := fun _ _ d m _ => (one d (.inl m)).1
    ctorTotal := fun _ _ d m => (one d (.inr (.inl m))).1
    ctorCount := fun _ _ d m _ => one d (.inr (.inl m))
    functional := fun _ _ d m _ => one d (.inr (.inr (.inl m)))
    uniqueOutput := fun _ _ d m _ => one d (.inr (.inr (.inr (.inl m))))
    injective := fun _ _ decl mark _ => mono decl (.inr mark)
    constructorTotal := fun _ _ ⟨_,d,m,_⟩ => (one d (.inr (.inr (.inr (.inr m))))).1
    monoAt := fun _ ⟨_,decl,mark,_⟩ _ => mono decl (.inl mark)
    apartAt := ?_
    cover := by intro _ _ ok; simp [count,h.opposed] at ok
    finite := by intro _ _ ok; simp [count] at ok }
  rintro f g first site _ _ ne same z ⟨xs,hx,a⟩ ⟨ys,hy,b⟩
  obtain ⟨_,df,mf⟩ := constructor_of_flat (fun _ _ => noBelow h) first
  obtain ⟨_,dg,mg⟩ := site.constructor fun _ _ => noBelow h
  have eq : q.output f.head.name xs = q.output g.head.name ys := Eq.trans a (Eq.symm b)
  rcases shape df (.inl mf) with ⟨i,l,u⟩|⟨i,l,u⟩|⟨i,l,u⟩ <;>
    rcases shape dg (.inl mg) with ⟨j,r,v⟩|⟨j,r,v⟩|⟨j,r,v⟩ <;>
    simp [i,j,u,v,h.distinct,Ne.symm h.distinct] at ne same
  · obtain ⟨_,_,rfl⟩ := two ((len hy).trans r)
    simp [List.length_eq_zero_iff.mp ((len hx).trans l),output,j] at eq
  · obtain ⟨_,_,rfl⟩ := two ((len hx).trans l)
    simp [List.length_eq_zero_iff.mp ((len hy).trans r),output,i] at eq

theorem fact (σ : SortEnv) (ρ : Valuation (q.model more)) (p : Pat)
    (ok : q.law p = true) (z : Nat) : (q.model more).denote σ ρ p z := by
  unfold law at ok
  split at ok <;> try simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
  next v _ _ _ g =>
    obtain ⟨rfl,off⟩ := ok
    refine ⟨(0 : Nat),trivial,trivial,fun y => ?_⟩
    rw [Model.app_nullary]
    simp [Model.denote,off,Valuation.put,model,ForkModel.model,fork,output]
    exact eq_comm
  next v _ _ _ g a =>
    obtain ⟨⟨⟨rfl,off⟩,elem⟩,ne⟩ := ok
    refine ⟨(q.output g.name [ρ.elem a]).getD 0,trivial,trivial,fun y => ?_⟩
    rw [Model.app_unary]
    simp [Model.denote,off,elem,ne,Valuation.put,model,ForkModel.model,fork,Head.subst,output]
    exact eq_comm
  next v _ _ _ g a b =>
    obtain ⟨⟨⟨⟨⟨⟨tag,rfl⟩,off⟩,ea⟩,eb⟩,na⟩,nb⟩ := ok
    refine ⟨pair (ρ.elem a) (ρ.elem b) + 1,trivial,trivial,fun y => ?_⟩
    rw [Model.app_binary]
    simp [Model.denote,off,ea,eb,na,nb,tag,Valuation.put,model,ForkModel.model,fork,Head.subst,output]
    exact eq_comm
  next =>
    refine ⟨trivial,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨_,_,_,_,eq⟩ := Model.app_binary.mp b
    have hz := Model.app_nullary.mp a
    simp [model,ForkModel.model,fork,Head.subst,output,ok] at hz eq
    omega
  next =>
    obtain ⟨⟨⟨⟨tag,second⟩,third⟩,rfl⟩,rfl⟩ := ok
    refine ⟨trivial,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨u,hu,lu⟩ := Model.app_unary.mp a
    obtain ⟨v,hv,lv⟩ := Model.app_unary.mp b
    simp [model,ForkModel.model,fork,Head.subst,output,tag,second] at lu lv
    exact Model.app_unary.mpr ⟨z,⟨lu ▸ hu,lv ▸ hv⟩,by simp [model,ForkModel.model,fork,Head.subst,output,third]⟩
  next =>
    obtain ⟨⟨⟨⟨⟨⟨tag,second⟩,third⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
    refine ⟨trivial,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨u,v,hu,hv,lu⟩ := Model.app_binary.mp a
    obtain ⟨i,j,hi,hj,li⟩ := Model.app_binary.mp b
    simp [model,ForkModel.model,fork,Head.subst,output,tag,second] at lu li
    obtain ⟨rfl,rfl⟩ := inject (Nat.succ.inj (lu.trans li.symm))
    exact Model.app_binary.mpr ⟨u,v,⟨hu,hi⟩,⟨hv,hj⟩,by
      simpa [model,ForkModel.model,fork,Head.subst,output,third] using lu⟩
  next =>
    obtain ⟨⟨off,rfl⟩,tag⟩ := ok
    refine .inl ⟨z,trivial,Model.app_unary.mpr ⟨z,?_,?_⟩⟩
    · simp [Model.denote,off,Valuation.put]
    · simp [model,ForkModel.model,fork,Head.subst,output,tag]
  next =>
    obtain ⟨⟨⟨⟨⟨ex,ey⟩,ne⟩,rfl⟩,rfl⟩,tag⟩ := ok
    cases z with
    | zero => exact .inl (Model.app_nullary.mpr rfl)
    | succ n =>
      obtain ⟨a,b,rfl⟩ := onto n
      refine .inr (.inl ⟨a,trivial,b,trivial,Model.app_binary.mpr ⟨a,b,?_,?_,?_⟩⟩)
      · simp [Model.denote,ex,Valuation.put,ne]
      · simp [Model.denote,ey,Valuation.put]
      · simp [model,ForkModel.model,fork,Head.subst,output,tag]
  next => contradiction

variable {ps : Registry.Table} {priority : Choice → Formula → Option Nat}

theorem structural (h : Checked q x) : Structural.Laws x.signature c (q.model more) := by
  have blocked : Generation.plain x.signature ≠ true := by
    intro plain
    have dom := h.dom
    generalize q.input = input at dom
    match input with
    | .app n [] =>
      rw [domainName?] at dom
      obtain ⟨d,found,rest⟩ := CheckedCall.bind_some dom
      obtain ⟨_,hook⟩ := CheckedCall.guard_some rest
      obtain ⟨_,pr⟩ := h.presents
      have mem := ((pr.sort _ _).mp found).1
      have clean := List.all_eq_true.mp plain _ ((pr.text _).mpr mem)
      change (!d.hooked && !hookForm d.attrs && !d.hasDomainValues) = true at clean
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at clean
      have empty : hookStrings d.attrs = [] := by simpa [hookForm] using clean.1.2
      change hookName? d.attrs = some "INT.Int" at hook
      rw [hookName?,empty] at hook
      contradiction
    | .app _ (_::_) | .var _ => contradiction
  have absent {s g k} (key : k ∈ ["assoc","comm","idem"])
      (mark : Algebra.marked x.signature s g k = true) : False := by
    obtain ⟨d,_,ok⟩ := List.any_eq_true.mp mark
    obtain ⟨decl,bareMark⟩ := Bool.and_eq_true_iff.mp ok
    have off := (marksOf h (of_decide_eq_true decl).1).1
    have on : ["assoc","comm","idem"].any (bare d.attrs) = true :=
      List.any_eq_true.mpr ⟨k,key,bareMark⟩
    simp [lawForm,on] at off
  have data : Collapse.LocalCover x.signature c (q.model more) := by
    intro _ s d mem site
    simp only [Collapse.sole,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at site
    obtain ⟨⟨⟨⟨⟨⟨mark,rfl⟩,args⟩,outside⟩,_⟩,_⟩,_⟩ := site
    have shape := ((marksOf h mem).2.2.1 (.inl (Bool.and_eq_true_iff.mp mark).1)).2
    rcases shape with ⟨_,_,eq⟩|⟨_,len,_⟩|⟨_,len,_⟩
    · simp [h.rules,rule,eq] at outside
    all_goals simp [args] at len
  have images : HookImages.Laws x.signature c (q.model more) := by
    apply HookImages.unnamed
    intro d m k key test
    have ok := (isolated (more := more) h).allowed d m k key
    simp only [List.mem_cons,List.not_mem_nil,or_false] at test
    rcases test with rfl|rfl <;> revert ok <;> decide
  refine ⟨images,fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),data,fun _ dom => False.elim ((isolated (more := more) h).impossible dom (by decide)),
    (isolated h).partialMake c,
    ⟨fun p => False.elim (blocked p),fun p => False.elim (blocked p),fun p => False.elim (blocked p)⟩,
    ⟨fun _ _ _ below => False.elim (noBelow h below),fun _ _ below => False.elim (noBelow h below),
      fun _ _ _ _ _ _ _ _ member => False.elim (noFamily h member)⟩,
    ⟨fun _ _ m => False.elim (absent (by decide) m),
     fun _ _ m => False.elim (absent (by decide) m),
     fun _ _ m => False.elim (absent (by decide) m)⟩, ?_⟩
  intro _ _ d _ _ _ _ _ decl hook
  have info := (marksOf h decl.1).2.1
  simp [hook] at info

theorem text (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    ModelsText (Structural.standard (Split.std ps priority)) x.signature c (fun _ => 50) (q.model more) where
  sorted := ⟨fun _ _ => ⟨(0 : Nat),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  sentences := fun _ mem active _ => EquationOrder.of_satisfies
    (fun _ _ σ _ ρ _ z _ => fact σ ρ _ ((sentence h mem).2.2 active) z)
  aliases := fun d l r mem => False.elim (noAlias h d l r mem)
  attributes := attributes h ext
  units := Units.formless (fun _ mem => (marksOf h mem).1)
  injections := injections h _
  builtin := (isolated h).runtime (index h) (injections h _) (mint h) (floats h)
  extra := ⟨trivial,structural h⟩

theorem validFork (h : Checked q x) :
    ForkModel.Valid q.fork x (Structural.standard (Split.std ps priority)) := by
  refine ⟨h.ground,h.start,h.ty,h.rules,by change (3 : Nat) ≠ 0; decide,by change (3 : Nat) ≠ 1; decide,fun _ => trivial,rfl,
    fun {_ m} => text (more := m) h,?_,?_⟩
  · intro m σ ρ z
    change ((q.model m).denote σ ρ (Split.constant q.seed) z ↔ z = 0) ∧ _
    have left : (q.model m).denote σ ρ (Split.constant q.seed) z ↔ z = 0 := by
      rw [Split.constant,Model.app_nullary]
      simp [model,ForkModel.model,fork,output,eq_comm]
    exact ⟨left,left⟩
  · intro m σ ρ n hn
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp h.value
    change n = 1 ∨ n = 3 at hn
    change (q.model m).denote σ ρ q.rule.rhs n
    simp only [rule,Loose.app]
    refine Model.app_binary.mpr ⟨(0 : Nat),n/2,Model.app_binary.mpr
      ⟨(0 : Nat),Loose.encode i,?_,Model.app_unary.mpr ⟨Loose.encode i,?_,?_⟩,?_⟩,?_,?_⟩
    all_goals simp [model,ForkModel.model,fork,Model.denote,Head.subst,output,h.count,hi,
      h.loose,Loose.encode,h.different,pair,Loose.decode,pack,Sequence.makeWindow] <;> omega

theorem realizations (h : Checked q x) (possible : Registry.satisfiable ps x.readings = true)
    (priority : Choice → Formula → Option Nat) :
    ∃ c, ∀ more, (q.fork.frame x (Structural.standard (Split.std ps priority)) c more).Realizes
      (Structural.standard (Split.std ps priority)) x := by
  obtain ⟨c,ext,allowed⟩ := Registry.satisfiable_iff.mp possible
  exact ⟨c,fun _ => ForkModel.realizes (validFork h) ext allowed⟩

theorem sound (h : Checked q x) (existsModel : P3 (Structural.standard (Split.std ps priority)) x) :
    ¬ ∃ fs, Writable x fs ∧ P2 (Structural.standard (Split.std ps priority)) x fs :=
  ForkModel.sound (validFork h) existsModel

theorem verified {id : String} {host : Exec.HostCompiler} (rules : Judgments)
    (ok : Exec.verify host x ⟨.undetermined id,.held q⟩ = true) :
    (catalogueFor Backend.runtime (Structural.standard (Split.std ps priority)) rules).Holds x (.undetermined id) := by
  cases v : P1.refusal x with
  | some => simp [Exec.verify,v] at ok
  | none =>
    simp only [Exec.verify,v,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨.inr (.inr (.inr ⟨ok.1,.inr (.inr (.inr (.inr (.inl ⟨q,ok.2⟩))))⟩)),
      sound (checked ((P1.refusal_none x).mp v) ok.2)⟩

end KoreLean.Rulings.Held
