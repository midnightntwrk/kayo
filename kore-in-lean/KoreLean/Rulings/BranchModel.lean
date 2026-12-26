import KoreLean.Proofs.Diagnostic.Split
import KoreLean.Proofs.Diagnostic.Loose

namespace KoreLean.Rulings.Branch

open Builtin

variable {q : Branch} {x : Request} {c : Choice} {more : Bool}

structure Checked (q : Branch) (x : Request) : Prop where
  simpleWidths : MInt.compound x.signature = false
  ne : q.wrap.name ≠ q.start
  opWrap : q.op ≠ q.wrap.name
  opStart : q.op ≠ q.start
  es : q.extra ≠ q.start
  eo : q.extra ≠ q.op
  ew : q.extra ≠ q.wrap.name
  distinct : q.sort ≠ q.input
  ground : q.sort.ground = true
  inputG : q.input.ground = true
  wrapG : q.wrap.sorts.all KSort.ground = true
  plain : (q.image = false → q.wrap.sorts = [])
  out : x.signature.result? (.app q.wrap []) = some q.sort
  positive : 0 < q.width
  cap : q.width ≤ 4096
  good : q.sourceOK = true
  start : x.start = q.initial
  ty : x.signature.result? x.start = some q.sort
  rules : x.signature.rules = [q.rule]
  all : x.signature.sentences.all (q.profile x.signature) = true
  ctor : (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings
  outside : (Loose.outsideDomain.key,"no-sentence") ∈ x.readings
  byName : (MInt.widthPoint.key,"by-name") ∈ x.readings
  opposed : unopposed x.signature = false
  boolean : (q.flag = true → domainName? x.signature q.input = some "BOOL.Bool")
  word : (q.flag = false → MInt.agreedWidth? (MInt.unsettled x) x.signature x.readings q.input = some q.width)
  opType : (q.mask = false → (x.signature.symbols[q.op]?).all (fun d =>
      d.result.ground && d.result != q.input) = true)
  presents : ∃ V, x.signature.Presents V

set_option synthInstance.maxSize 512 in
theorem checked (valid : P1.Answerable x) (ok : q.checks x = true) : Checked q x := by
  unfold checks at ok
  obtain ⟨simpleWidths,ne,opWrap,opStart,es,eo,ew,distinct,ground,inputG,wrapG,plain,out,positive,cap,
    good,start,ty,rules,all,ctor,outside,byName,opposed,boolean,word,opType⟩ :=
    of_decide_eq_true ok
  exact ⟨simpleWidths,ne,opWrap,opStart,es,eo,ew,distinct,ground,inputG,wrapG,plain,out,positive,cap,
    good,start,ty,rules,all,ctor,outside,byName,opposed,boolean,word,opType,_,
    valid.1.requestPresents x⟩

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
    hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false ∧
      (asserted f = true → q.law f.body = true) :=
  of_decide_eq_true (List.all_eq_true.mp h.all _ (Signature.mem_axioms.mp mem))

theorem noFamily (h : Checked q x) {name reading : String} :
    Separation.looseMember x.signature name reading ≠ true := by
  intro member
  simp only [Separation.looseMember,Bool.and_eq_true] at member
  obtain ⟨f,mem,mark⟩ := List.any_eq_true.mp member.1.1.1
  rw [(sentence h mem).2.1] at mark
  contradiction

theorem noBelow (h : Checked q x) {s t : KSort} : ¬ Below x.signature s t := by
  intro edge
  induction edge with
  | trans _ _ ih _ => exact ih
  | edge edge =>
    obtain ⟨f,mem,i,j,attr,_⟩ := edge
    have hit : hasAttr f.conventions "subsort" = true := List.any_eq_true.mpr ⟨_,attr,by simp⟩
    rw [(sentence h mem).1] at hit
    contradiction

theorem injections (h : Checked q x) (M : Model) : M.InjectionLaws x.signature := by
  have no {s t} : ¬ Below x.signature s t := noBelow h
  exact ⟨fun _ _ k => False.elim (no k),fun _ _ k => False.elim (no k),
    fun _ _ _ k => False.elim (no k),fun _ _ k => False.elim (no k),
    fun _ _ _ k => False.elim (no k)⟩

theorem attributesOf (h : Checked q x) {d : SymbolDecl} (mem : d ∈ x.signature.declarations) :
    hasUnit d.attrs = false ∧
    (hookName? d.attrs = none ∨ (d.name = q.op ∧
      ((hookName? d.attrs = some "MINT.uvalue" ∧ q.mask = false) ∨
       (hookName? d.attrs = some "MINT.and" ∧ q.mask = true)))) ∧
    ((bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) →
      q.image = false ∧ ((d.name = q.start ∧ d.args.length = 0) ∨
        (d.name = q.wrap.name ∧ d.params = [] ∧ d.args.length = 1))) ∧
    (d.name = q.wrap.name → q.image = true →
      constructorTerm d = false ∧ hasAttr d.attrs "function" = false ∧
      bare d.attrs "functional" = false) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem))).2

theorem sorts (h : Checked q x) {n : String} {d : SortDecl}
    (lookup : x.signature.sorts[n]? = some d) :
    let sig := x.signature
    let s := KSort.app n []
    let w := KSort.app q.family [s]
    Text.hookless sig s = false ∧
    (hookName? d.attrs = none ∨
     (hookName? d.attrs = some "INT.Int" ∧ s ≠ q.input) ∨
     (hookName? d.attrs = some "BOOL.Bool" ∧ s = q.input ∧ q.flag = true) ∨
     (hookName? d.attrs = some "MINT.MInt" ∧ n = q.family ∧
       d.params.length = 1 ∧ q.flag = false)) ∧
    (MInt.name? n = none ∨ (w = q.input ∧ MInt.name? n = some q.width)) ∧
    (MInt.silent n = true → MInt.census sig w = [] ∨
      (w = q.input ∧ MInt.one? (MInt.census sig w) = some q.width)) := by
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨mem,name⟩ := (pr.sort _ _).mp lookup
  rw [← name]
  exact of_decide_eq_true (List.all_eq_true.mp h.all _ ((pr.text _).mpr mem))

/-- The ordinary wrapper is successor, leaving zero for the initial state.
    For an unconstrained image, zero maps to zero and every nonzero input
    has both one and two as outputs. -/
def output (q : Branch) (g : Head) (xs : List Nat) : Nat :=
  if g = q.wrap then
    if q.image then if xs.headD 0 = 0 then 0 else 1 else xs.headD 0 + 1
  else if g.name = q.op then
    if q.mask then (xs.headD 0 &&& xs.tail.headD 0) % 2^q.width
    else Loose.encode (xs.headD 0)
  else if g.name = q.extra then 1 else 0

def token (q : Branch) (s : KSort) (t : String) (n : Nat) : Prop :=
  if s = q.input then
    if q.flag then
      (∃ a : Bool, t = toString a ∧ a.toNat = n) ∨ (t ≠ "true" ∧ t ≠ "false" ∧ n ≤ 1)
    else
      (∃ i : Int, MInt.parts? t = some (i,q.width) ∧
        (i % (2^q.width : Nat)).toNat = n) ∨ (q.mismatch t = true ∧ n ≤ 1)
  else ∃ i : Int, intToken? t = some i ∧ Loose.encode i = n

def edges (q : Branch) (more : Bool) (s : KSort) (a b : Nat) :=
  s = q.sort ∧ a = 0 ∧ (b = 1 ∨ (more = true ∧ b = q.other))

abbrev model (q : Branch) (more : Bool) : Model where
  Val := Nat
  carrier s n := s = q.input → n < 2^q.width
  rel g xs y := q.output g xs = y ∨
    (g = q.wrap ∧ q.image = true ∧ xs.headD 0 ≠ 0 ∧ y = 2)
  token := q.token
  step := q.edges more

theorem two (h : Checked q x) : 1 < 2^q.width :=
  Nat.one_lt_two_pow (Nat.ne_of_gt h.positive)

theorem sorted (h : Checked q x) : (q.model more).Sorted x.signature where
  nonempty := fun _ _ => ⟨(0 : Nat),fun _ => Nat.two_pow_pos _⟩
  symbols := by
    intro g args s prof _ xs _ z hz same
    subst s
    have ne : g ≠ q.wrap := by
      rintro rfl
      have result := h.out
      simp [Signature.result?,prof] at result
      exact h.distinct result.symm
    rcases hz with rfl | bad
    · change q.output g xs < 2^q.width
      simp only [output,ne,ite_false]
      split
      next tag =>
        split
        · exact Nat.mod_lt _ (Nat.two_pow_pos _)
        next off =>
          have test := h.opType (Bool.eq_false_iff.mpr off)
          unfold Signature.profile? at prof
          obtain ⟨d,lookup,rest⟩ := Option.bind_eq_some_iff.mp prof
          rw [tag] at lookup
          simp only [lookup,Option.all_some,Bool.and_eq_true,bne_iff_ne] at test
          obtain ⟨_,result⟩ := CheckedCall.guard_some rest
          have eq := congrArg Prod.snd (Option.some.inj result)
          exact False.elim (test.2 ((KSort.subst_ground _ _ test.1).symm.trans eq))
      · split
        · exact two h
        · exact Nat.two_pow_pos _
    · exact False.elim (ne bad.1)
  tokens := by
    intro s t _ n hit same
    subst s
    simp only [token,ite_true] at hit
    split at hit
    · rcases hit with ⟨b,_,rfl⟩|⟨_,_,le⟩
      · cases b
        · exact Nat.two_pow_pos _
        · exact two h
      · exact Nat.lt_of_le_of_lt le (two h)
    · rcases hit with ⟨i,_,rfl⟩|⟨_,le⟩
      · have pos := Nat.two_pow_pos q.width
        have lt := Int.emod_lt_of_pos i (show (0 : Int) < (2^q.width : Nat) by omega)
        omega
      · exact Nat.lt_of_le_of_lt le (two h)
  steps := fun _ _ _ e =>
    ⟨fun eq => False.elim (h.distinct (e.1.symm.trans eq)),
     fun eq => False.elim (h.distinct (e.1.symm.trans eq))⟩

theorem scalarOnly (h : Checked q x) {s k} (found : domainName? x.signature s = some k) :
    (k = "INT.Int" ∧ s ≠ q.input) ∨
    (k = "BOOL.Bool" ∧ s = q.input ∧ q.flag = true) := by
  match s with
  | .app n [] =>
    rw [domainName?] at found
    obtain ⟨d,ok,rest⟩ := CheckedCall.bind_some found
    obtain ⟨empty,key⟩ := CheckedCall.guard_some rest
    change hookName? d.attrs = some k at key
    have p := (sorts h ok).2.1
    rw [key] at p
    simp [List.isEmpty_iff.mp empty] at p
    exact p
  | .app _ (_::_) | .var _ => contradiction

def ints (h : Checked q x) {s} (found : domainName? x.signature s = some integers.hook)
    (more : Bool) : Representation integers (q.model more) s where
  encode := Loose.encode
  injective := Loose.enc_inj
  carrier z := ⟨fun _ => Loose.enc_onto z,fun _ eq =>
    False.elim (((scalarOnly h found).resolve_right (by simp)).2 eq)⟩
  tokens := by
    intro t _ z
    have ne := ((scalarOnly h found).resolve_right (by simp)).2
    simp only [model,token,ne,ite_false]

theorem bools (h : Checked q x) : Interprets booleans x.signature (q.model more) := by
  intro s _ dom
  obtain ⟨_,rfl,on⟩ := (scalarOnly h dom).resolve_left (by simp)
  have width : q.width = 1 := by
    have good := h.good
    cases e : q.source <;> simp [sourceOK,flag,e] at good on
    exact good.1.1
  refine ⟨⟨Bool.toNat,fun a b eq => ?_,fun n => ?_,?_⟩⟩
  · cases a <;> cases b <;> first | rfl | contradiction
  · change Nat at n
    change (q.input = q.input → (n : Nat) < 2^q.width) ↔ ∃ a : Bool, a.toNat = n
    simp [width,Bool.exists_bool]
    omega
  · rintro t ⟨a,ha⟩ n
    change t = toString (a : Bool) at ha
    change q.token _ _ _ ↔ ∃ b : Bool, t = toString b ∧ b.toNat = n
    simp only [token,ite_true,on]
    exact or_iff_left (by rintro ⟨u,v,_⟩; cases a; exact v ha; exact u ha)

theorem isolated (h : Checked q x) : Isolated x.signature (q.model more) := by
  constructor
  · intro s k found
    rcases scalarOnly h found with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · exact bools h
  · intro s
    match s with
    | .app n [] =>
      cases found : x.signature.sorts[n]? with
      | some d => exact (sorts h found).1
      | none => simp [Text.hookless,found]
    | .app _ (_::_) | .var _ => rfl
  · intro d mem k key
    have p := (attributesOf h mem).2.1
    rw [key] at p
    simp at p
    rcases p.2 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · exact fun _ _ found => ⟨ints h found more⟩
  · intro d _ decl key
    have p := (attributesOf h decl.1).2.1
    rw [key] at p
    simp [addSpec] at p
  · intro d _ decl key
    have p := (attributesOf h decl.1).2.1
    rw [key] at p
    simp at p
  · intro d _ decl key
    have p := (attributesOf h decl.1).2.1
    rw [key] at p
    simp [Division.spec] at p
  · intro _ _ _ _ ⟨d,decl,key⟩
    have p := (attributesOf h decl.1).2.1
    rw [key] at p
    simp [Arithmetic.Slice.rule,Arithmetic.Slice.key] at p
  · intro _ found
    have bad := scalarOnly h found
    simp at bad
  · intro _ found
    have bad := scalarOnly h found
    simp [Collections.Kind.hook] at bad
  · intro _ _ _ _ _ _ _ found
    have bad := scalarOnly h found
    simp [Collections.Kind.hook] at bad

theorem width_unique (h : Checked q x) (ext : ExtendsReadings c x.readings)
    {s w} (width : MInt.Width x.signature c s w) :
    s = q.input ∧ w = q.width ∧ q.flag = false := by
  obtain ⟨_,_,m,n,d,ts,rfl,found,_,key,_,y,lookup,_,shape,mark⟩ := width
  have empty := shape.resolve_right (by simp [h.simpleWidths])
  subst ts
  have p := (sorts h found).2.1
  rw [key] at p
  simp at p
  obtain ⟨rfl,_,off⟩ := p
  have lim := (sorts h lookup).2.2
  rcases mark.nullary with (⟨name,_⟩|⟨_,name⟩|⟨bad,_⟩)|⟨silent,_,lit⟩
  · simpa [name,off,eq_comm] using lim.1
  · simpa [name,off,eq_comm] using lim.1
  · rw [ext _ _ h.byName] at bad
    contradiction
  · rcases lim.2 silent with empty|⟨eq,mem⟩
    · exact False.elim (List.not_mem_nil (empty ▸ lit.1))
    · exact ⟨eq,(Option.some.inj (mem.symm.trans (MInt.one_iff.mpr lit))).symm,off⟩

def wordRep (q : Branch) (more : Bool) (off : q.flag = false) (c : Choice) :
    Representation (MInt.words q.width c) (q.model more) q.input where
  encode := BitVec.toNat
  injective := fun _ _ eq => BitVec.toNat_inj.mp eq
  carrier n := by
    change Nat at n
    change (q.input = q.input → (n : Nat) < 2^q.width) ↔ ∃ a : BitVec q.width, a.toNat = n
    exact ⟨fun lt => ⟨BitVec.ofNatLT n (lt rfl),rfl⟩,by rintro ⟨a,rfl⟩ _; exact a.isLt⟩
  tokens := by
    rintro t ⟨a,i,parts,fits,bits⟩ z
    change q.token _ _ _ ↔ ∃ b : BitVec q.width, _ ∧ b.toNat = z
    simp only [token,ite_true,off,Bool.false_eq_true,ite_false]
    constructor
    · rintro (⟨j,p,rfl⟩|⟨bad,_⟩)
      · cases Option.some.inj (p.symm.trans parts)
        exact ⟨a,⟨_,parts,fits,bits⟩,bits⟩
      · simp [mismatch,parts] at bad
    · rintro ⟨b,⟨j,p,_,eq⟩,rfl⟩
      exact .inl ⟨j,p,eq.symm⟩

theorem marked (h : Checked q x) {g ts t k} (named : Collections.Named x.signature g ts t k) :
    g.name = q.op ∧ ((k = "MINT.uvalue" ∧ q.mask = false) ∨ (k = "MINT.and" ∧ q.mask = true)) := by
  obtain ⟨d,decl,key⟩ := named
  have p := (attributesOf h decl.1).2.1
  rw [key] at p
  simp at p
  exact ⟨(congrArg (fun f : Operation => f.head.name) decl.2.2.2).trans p.1,p.2⟩

theorem mint (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    MInt.Laws x.signature c (q.model more) := by
  have bound : MInt.LiteralBound x.signature (q.model more) := by
    intro _ _ test
    obtain ⟨_,_,ts,_,_,rfl,found,key,lookup,silent,_,shape,ne,off⟩ := MInt.family test
    have empty := shape.resolve_right (by simp [h.simpleWidths])
    subst ts
    have p := (sorts h found).2.1
    rw [key] at p
    simp at p
    obtain ⟨rfl,_⟩ := p
    have hit := ((sorts h lookup).2.2.2 (silent.resolve_left (fun full => full rfl))).resolve_left ne
    rw [hit.2] at off
    contradiction
  refine ⟨index h,(isolated h).ints,bools h,bound,?_⟩
  intro s w width
  obtain ⟨rfl,rfl,off⟩ := width_unique h ext width
  refine ⟨⟨wordRep q more off c,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro op g t named dom rep a z
    obtain ⟨name,tag⟩ := marked h named
    have ne : g ≠ q.wrap := fun eq => h.opWrap (name.symm.trans (congrArg Head.name eq))
    cases op <;> simp [MInt.Observe.key] at tag
    rw [Representation.unique Bytes.intCodec rep (ints h dom more)]
    simp [model,ne,output,name,tag,wordRep,ints,MInt.Observe.measure,List.headD]
  · intro _ _ named
    have k := (marked h named).2
    simp at k
  · intro _ _ _ named
    have k := (marked h named).2
    simp at k
  · intro op _ named
    have k := (marked h named).2
    cases op <;> simp [MInt.Unary.key] at k
  · intro op _ _ named
    have k := (marked h named).2
    cases op <;> simp [MInt.Compare.key] at k
  · intro op g named a b _ z
    obtain ⟨name,tag⟩ := marked h named
    have ne : g ≠ q.wrap := fun eq => h.opWrap (name.symm.trans (congrArg Head.name eq))
    cases op <;> simp [MInt.Binary.key] at tag
    rw [MInt.singleton (MInt.Binary.graph_iff .band a b)]
    simp [model,ne,output,name,tag,wordRep,MInt.Binary.eval,List.headD,List.tail,
      ← BitVec.toNat_and,Nat.mod_eq_of_lt (a &&& b).isLt]
  · intro _ op _ named div
    have k := (marked h named).2
    cases op <;> simp [MInt.Binary.key,MInt.Binary.divides] at k div
  · intro _ op _ named div
    have k := (marked h named).2
    cases op <;> simp [MInt.Binary.key,MInt.Binary.modulus] at k div

theorem floats (h : Checked q x) : BinaryFloat.Laws x.signature c (q.model more) := by
  have absent {s} (f : domainName? x.signature s = some "FLOAT.Float") : False := by
    have a := scalarOnly h f
    simp at a
  let r : BinaryFloat.Interpretation x.signature c (q.model more) :=
    ⟨fun _ _ _ => False, fun _ _ hook => False.elim (absent hook),
      (isolated h).ints,bools h,(isolated h).interprets _ (by decide),fun _ _ _ => False,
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
  have total (f : Operation) : (q.model more).Total f := fun xs _ => ⟨_,.inl rfl⟩
  have shape {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
      q.image = false ∧ ((f.head.name = q.start ∧ f.args.length = 0) ∨
        (f.head = q.wrap ∧ f.args.length = 1)) := by
    obtain ⟨off,left|right⟩ := (attributesOf h decl.1).2.2.1 mark
    · rw [decl.2.2.2]
      exact ⟨off,.inl ⟨left.1,by simp [SymbolDecl.operation,left.2]⟩⟩
    · obtain ⟨name,ps,len⟩ := right
      have eq := List.length_eq_zero_iff.mp (decl.2.1.trans (by simp [ps]))
      rw [decl.2.2.2]
      refine ⟨off,.inr ⟨?_,by simp [SymbolDecl.operation,len]⟩⟩
      change Head.mk d.name f.head.sorts = q.wrap
      rw [name,eq,← h.plain off]
  have one {d f} (decl : Declared x.signature d f)
      (reason : hasAttr d.attrs "function" = true ∨ constructorTerm d = true ∨
        bare d.attrs "functional" = true ∨ bare d.attrs "injective" = true) :
      (q.model more).Functional f := by
    have no : f.head = q.wrap → q.image = true → False := by
      intro tag yes
      have name : f.head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
      obtain ⟨ctor,fn,func⟩ := (attributesOf h decl.1).2.2.2
        (name.symm.trans (congrArg Head.name tag)) yes
      rcases reason with a|a|a|a
      · simp [a] at fn
      · simp [a] at ctor
      · simp [a] at func
      · exact Bool.false_ne_true ((shape decl (.inr a)).1.symm.trans yes)
    refine ⟨total f,?_⟩
    rintro xs _ y z (a|⟨tag,on,_⟩) (b|⟨tag',on',_⟩)
    · exact Eq.trans (Eq.symm a) b
    · exact False.elim (no tag' on')
    · exact False.elim (no tag on)
    · exact False.elim (no tag on)
  have start {g : Head} (tag : g.name = q.start) (xs : List Nat) : q.output g xs = 0 := by
    have ne : g ≠ q.wrap := fun eq => h.ne (eq ▸ tag)
    simp [output,ne,tag,h.opStart.symm,h.es.symm]
  have mono {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
      (q.model more).Injective f := by
    intro xs ys hx hy z ax ay
    obtain ⟨off,info⟩ := shape decl mark
    have eq := Eq.trans (ax.resolve_right (by simp [off])) (ay.resolve_right (by simp [off])).symm
    have len {ts vs} (ht : (q.model more).TypedArgs ts vs) : vs.length = ts.length := by
      induction ts generalizing vs with
      | nil => cases vs <;> first | rfl | contradiction
      | cons _ _ ih =>
        cases vs with
        | nil => contradiction
        | cons => exact congrArg Nat.succ (ih ht.2)
    rcases info with ⟨_,n⟩|⟨tag,n⟩
    · rw [List.length_eq_zero_iff.mp ((len hx).trans n),List.length_eq_zero_iff.mp ((len hy).trans n)]
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ((len hx).trans n)
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp ((len hy).trans n)
      simp [output,tag,off,List.headD] at eq
      rw [eq]
  refine {
    presentation := by
      intro on
      cases flag : q.flag with
      | true => exact False.elim (Presentation.domain_excluded h.presents on (h.boolean flag))
      | false =>
        obtain ⟨_,_,_,_,_,_,_,found,_,key,_⟩ := MInt.agreedWidth_sound ext (h.word flag)
        exact False.elim (Presentation.hook_excluded h.presents on found key)
    algebraic := Algebra.absent (fun d mem => by
      have ok := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).1)
    functionBoundAt := by
      intro d f decl fn
      apply (one decl (.inl ?_)).2
      rcases fn with mark|⟨_,mark⟩
      · exact List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp mark, by simp⟩
      · exact mark
    totalBound := fun _ f _ _ _ => total f
    ctorTotal := fun _ f _ _ => total f
    ctorCount := fun _ _ decl mark _ => one decl (.inr (.inl mark))
    functional := fun _ _ decl mark _ => one decl (.inr (.inr (.inl mark)))
    uniqueOutput := fun _ _ decl mark _ => one decl (.inr (.inr (.inr mark)))
    injective := fun _ _ decl mark _ => mono decl (.inr mark)
    constructorTotal := fun _ f _ => total f
    monoAt := fun _ ⟨_,decl,mark,_⟩ _ => mono decl (.inl mark)
    apartAt := ?_
    cover := by intro _ _ ok; simp [count,h.opposed] at ok
    finite := by intro _ _ ok; simp [count] at ok }
  rintro f g first site _ _ ne _ z ⟨xs,_,a⟩ ⟨ys,_,b⟩
  obtain ⟨_,df,mf⟩ := constructor_of_flat (fun _ _ => noBelow h) first
  obtain ⟨_,dg,mg⟩ := site.constructor fun _ _ => noBelow h
  obtain ⟨off,l⟩ := shape df (.inl mf)
  have eq := Eq.trans (a.resolve_right (by simp [off])) (b.resolve_right (by simp [off])).symm
  rcases l with ⟨i,_⟩|⟨i,_⟩ <;> rcases (shape dg (.inl mg)).2 with ⟨j,_⟩|⟨j,_⟩
  · exact ne (i.trans j.symm)
  · rw [start i,j] at eq; simp [output,off] at eq
  · rw [start j,i] at eq; simp [output,off] at eq
  · exact ne (congrArg Head.name (i.trans j.symm))

theorem fixed (h : Checked q x) (σ : SortEnv) : q.wrap.subst σ = q.wrap :=
  Head.subst_ground σ _ (List.all_eq_true.mp h.wrapG)

theorem seed (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (z : Nat) :
    (q.model more).denote σ ρ (Split.constant q.start) z ↔ z = 0 := by
  have diff : Head.mk q.start [] ≠ q.wrap := fun e => h.ne (congrArg Head.name e.symm)
  rw [Split.constant,Model.app_nullary]
  simp [model,output,Head.subst,KSort.substList,diff,h.opStart.symm,h.es.symm]
  exact eq_comm

theorem wrapped (h : Checked q x) (off : q.image = false)
    (σ : SortEnv) (ρ : Valuation (q.model more)) (p : Pat) (z : Nat) :
    (q.model more).denote σ ρ (.app q.wrap [p]) z ↔
      ∃ a : Nat, (q.model more).denote σ ρ p a ∧ a + 1 = z := by
  rw [Model.app_unary,fixed h]
  simp [model,output,off,List.headD]

theorem fact (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (p : Pat)
    (ok : q.law p = true) (z : Nat)
    (hz : ∀ t, x.signature.result? p = some t → (q.model more).carrier (t.subst σ) z) :
    (q.model more).denote σ ρ p z := by
  unfold law at ok
  split at ok
  · contradiction
  next off =>
    have no := Bool.eq_false_iff.mpr off
    split at ok
    next _ v _ _ a b =>
      simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Bool.or_eq_true] at ok
      obtain ⟨⟨⟨rfl,elem⟩,ty⟩,shape⟩ := ok
      have car (n : Nat) : (q.model more).carrier (v.ty.subst σ) n := by
        rw [ty,KSort.subst_ground σ _ h.ground]
        exact fun eq => False.elim (h.distinct eq)
      rcases shape with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,app⟩
      · refine ⟨(0 : Nat),car 0,?_,fun y => ?_⟩
        · exact hz _ rfl
        rw [seed h]
        simp [Model.denote,elem,Valuation.put]
      · refine ⟨(0 : Nat),car 0,?_,fun y => ?_⟩
        · exact hz _ rfl
        rw [seed h]
        simp [Model.denote,elem,Valuation.put]
      · split at app
        next _ _ i =>
          simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at app
          obtain ⟨⟨rfl,el⟩,ne⟩ := app
          refine ⟨_,car ((ρ.elem i : Nat) + 1),?_,fun y => ?_⟩
          · exact hz _ rfl
          rw [wrapped h no]
          simp [Model.denote,elem,el,ne,Valuation.put]
          exact eq_comm
        next => contradiction
    next =>
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
      obtain ⟨⟨ne,diff⟩,same⟩ := ok
      refine ⟨?_,?_⟩
      · exact hz _ rfl
      rintro ⟨⟨a,_⟩,b⟩
      have l := Model.app_nullary.mp a
      have r := Model.app_nullary.mp b
      have empty (g : Head) (u : Nat) (ne : g.name ≠ q.extra) (diff : g.name ≠ q.wrap.name)
          (r : (q.model more).rel (g.subst σ) [] u) : u = 0 := by
        have d : g.subst σ ≠ q.wrap := fun eq => diff (show (g.subst σ).name = _ from congrArg Head.name eq)
        simp only [model,no,output,d,ite_false,false_and,or_false] at r
        symm
        subst u
        simp [Head.subst,ne,List.headD,Loose.encode]
      have zero := empty _ _ ne diff l
      subst z
      simp [no,output,Head.subst,same,h.eo,List.headD] at r
    next =>
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      refine ⟨?_,?_⟩
      · exact hz _ rfl
      rintro ⟨a,b⟩
      obtain ⟨v,_,hv⟩ := (wrapped h no _ _ _ _).mp b
      have hz := (seed h _ _ _).mp a
      omega
    next =>
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
      refine ⟨?_,?_⟩
      · exact hz _ rfl
      rintro ⟨a,b⟩
      obtain ⟨u,hu,lu⟩ := (wrapped h no _ _ _ _).mp a
      obtain ⟨v,hv,lv⟩ := (wrapped h no _ _ _ _).mp b
      obtain rfl := Nat.succ.inj (lu.trans lv.symm)
      exact (wrapped h no _ _ _ _).mpr ⟨u,⟨hu,hv⟩,lu⟩
    next =>
      simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
      obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,el⟩,g⟩,ne⟩,rfl⟩ := ok
      cases z with
      | zero => exact .inl ((seed h _ _ _).mpr rfl)
      | succ n =>
        refine .inr (.inl ⟨n,?_,(wrapped h no _ _ _ _).mpr ⟨n,?_,rfl⟩⟩)
        · rw [KSort.subst_ground σ _ g]
          exact fun eq => False.elim (ne eq)
        · simp [Model.denote,el,Valuation.put]
    next => contradiction

variable {ps : Registry.Table} {priority : Choice → Formula → Option Nat}

theorem structural (h : Checked q x) : Structural.Laws x.signature c (q.model more) := by
  have blocked : Generation.plain x.signature ≠ true := by
    intro plain
    cases fl : q.flag with
    | true =>
      have dom := h.boolean fl
      match qi : q.input with
      | .app n [] =>
        rw [qi,domainName?] at dom
        obtain ⟨d,found,rest⟩ := CheckedCall.bind_some dom
        obtain ⟨_,hook⟩ := CheckedCall.guard_some rest
        obtain ⟨_,pr⟩ := h.presents
        have mem := ((pr.sort _ _).mp found).1
        have clean := List.all_eq_true.mp plain _ ((pr.text _).mpr mem)
        change (!d.hooked && !hookForm d.attrs && !d.hasDomainValues) = true at clean
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at clean
        have empty : hookStrings d.attrs = [] := by simpa [hookForm] using clean.1.2
        change hookName? d.attrs = some "BOOL.Bool" at hook
        rw [hookName?,empty] at hook
        contradiction
      | .app _ (_::_) | .var _ => rw [qi] at dom; contradiction
    | false =>
      have ok := h.word fl
      unfold MInt.agreedWidth? at ok
      split at ok
      · contradiction
      · replace ok := (Option.filter_eq_some_iff.mp ok).1
        unfold MInt.semanticWidth? MInt.widthWith? at ok
        split at ok
        next m n ts =>
          obtain ⟨_,rest⟩ := CheckedCall.guard_some ok
          obtain ⟨d,found,rest⟩ := CheckedCall.bind_some rest
          obtain ⟨⟨_,hook⟩,_⟩ := CheckedCall.guard_some rest
          obtain ⟨_,pr⟩ := h.presents
          have mem := ((pr.sort _ _).mp found).1
          have clean := List.all_eq_true.mp plain _ ((pr.text _).mpr mem)
          change (!d.hooked && !hookForm d.attrs && !d.hasDomainValues) = true at clean
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at clean
          have empty : hookStrings d.attrs = [] := by simpa [hookForm] using clean.1.2
          rw [hookName?,empty] at hook
          contradiction
        next => contradiction
  have data : Collapse.LocalCover x.signature c (q.model more) := by
    intro _ s d mem site
    simp only [Collapse.sole,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at site
    obtain ⟨⟨⟨⟨⟨⟨mark,rfl⟩,args⟩,outside⟩,_⟩,_⟩,allSent⟩ := site
    have shape := (attributesOf h mem).2.2.1 (.inl (Bool.and_eq_true_iff.mp mark).1)
    rcases shape.2 with ⟨eq,_⟩|⟨_,_,len⟩
    · have dSent := List.all_eq_true.mp allSent _ (Signature.mem_declarations.mp mem)
      have emptyParams : d.params = [] := by
        simp only [Bool.and_eq_true,List.isEmpty_iff] at dSent
        exact dSent.1.1.1.1.1
      obtain ⟨_,pr⟩ := h.presents
      have lookup : x.signature.symbols[d.name]? = some d :=
        (pr.symbol d.name d).mpr ⟨.inl ((pr.text _).mp (Signature.mem_declarations.mp mem)),rfl⟩
      have isStart : q.initial = Split.constant q.start := by
        unfold initial
        cases hs : q.source <;> simp [image,hs] at shape ⊢
      have ty := h.ty
      rw [h.start,isStart,Split.constant,← eq] at ty
      simp [Signature.result?,Signature.profile?,lookup,emptyParams,guard,Option.bind_some,
        Option.map_some] at ty
      have env : KSort.inst [] [] = KSort.var := funext fun _ => rfl
      rw [env,KSort.subst_id] at ty
      simp [h.rules,rule,ty] at outside
    · simp [args] at len
  have images : HookImages.Laws x.signature c (q.model more) := by
    apply HookImages.unnamed
    intro d m k key test
    have ok := (isolated (more := more) h).allowed d m k key
    simp only [List.mem_cons,List.not_mem_nil,or_false] at test
    rcases test with rfl|rfl <;> revert ok <;> decide
  have alg : Algebra.Laws x.signature (q.model more) :=
    Algebra.absent fun d mem => by
      have ok := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
      simpa only [marks,Bool.and_eq_true,Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).1
  refine ⟨images,fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),data,
    fun _ dom => False.elim ((isolated (more := more) h).impossible dom (by decide)),
    (isolated h).partialMake c,
    ⟨fun p => False.elim (blocked p),fun p => False.elim (blocked p),fun p => False.elim (blocked p)⟩,
    ⟨fun _ _ _ below => False.elim (noBelow h below),fun _ _ below => False.elim (noBelow h below),
      fun _ _ _ _ _ _ _ _ member => False.elim (noFamily h member)⟩,
    alg, ?_⟩
  intro _ _ d _ _ _ _ _ decl hook
  have info := (attributesOf h decl.1).2.1
  rw [hook] at info
  rcases info with _|⟨_,⟨_,_⟩|⟨_,_⟩⟩ <;> simp_all

theorem text (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    ModelsText (Structural.standard (Split.std ps priority)) x.signature c (fun _ => 50) (q.model more) where
  sorted := sorted h
  sentences := fun _ mem active _ => EquationOrder.of_satisfies
    (fun _ out σ _ ρ _ z hz => fact h σ ρ _ ((sentence h mem).2.2 active) z
      (fun _ eq => by cases Option.some.inj (eq.symm.trans out); exact hz))
  aliases := fun d l r mem => False.elim (noAlias h d l r mem)
  attributes := attributes h ext
  units := Units.absent (fun _ mem => (attributesOf h mem).1)
  injections := injections h _
  builtin := (isolated h).runtime (index h) (injections h _) (mint h ext) (floats h)
  extra := ⟨trivial,structural h⟩

theorem image_zero (h : Checked q x) (on : q.image = true) (off : q.flag = false)
    {t} (parse : q.parsed t 0 = true) (σ : SortEnv) (ρ : Valuation (q.model more)) (z : Nat) :
    (q.model more).denote σ ρ (.app q.wrap [.dv q.input t]) z ↔ z = 0 := by
  cases parts : MInt.parts? t with
  | none => simp [parsed,parts] at parse
  | some pair =>
    obtain ⟨i,w⟩ := pair
    simp [parsed,parts] at parse
    obtain ⟨⟨rfl,rfl⟩,_⟩ := parse
    rw [Model.app_unary,fixed h]
    simp [Model.denote,model,token,KSort.subst_ground σ _ h.inputG,off,parts,mismatch,
      output,on,List.headD]
    exact eq_comm

theorem left (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (z : Nat) :
    ((q.model more).denote σ ρ q.rule.lhs z ↔ z = 0) ∧
    ((q.model more).denote σ ρ q.initial z ↔ z = 0) := by
  have ok := h.good
  cases e : q.source <;> simp only [rule,initial,e]
  · exact ⟨seed h _ _ _,seed h _ _ _⟩
  · exact ⟨seed h _ _ _,seed h _ _ _⟩
  · exact ⟨seed h _ _ _,seed h _ _ _⟩
  · simp only [sourceOK,e,Bool.and_eq_true] at ok
    have go := @image_zero q x more h (by simp [image,e]) (by simp [flag,e])
    exact ⟨go ok.1.2 σ ρ z,go ok.1.1 σ ρ z⟩

theorem right (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more))
    (n : Nat) (hn : n = 1 ∨ n = q.other) : (q.model more).denote σ ρ q.rule.rhs n := by
  have good := h.good
  have dv {t m} (off : q.flag = false) (bad : q.mismatch t = true) (le : m ≤ 1) :
      (q.model more).denote σ ρ (.dv q.input t) m := by
    simp only [Model.denote,token,KSort.subst_ground σ _ h.inputG,ite_true,
      off,Bool.false_eq_true,ite_false]
    exact .inr ⟨bad,le⟩
  have opNe {g : Head} (name : g.name = q.op) : g.subst σ ≠ q.wrap := by
    intro eq
    have same := congrArg Head.name eq
    exact h.opWrap (name.symm.trans same)
  cases e : q.source with
  | flag t =>
    simp only [rule,e]
    simp [other,e] at hn
    simp [sourceOK,e] at good
    rw [wrapped h (by simp [image,e])]
    refine ⟨n-1,?_,by omega⟩
    simp only [Model.denote,token,KSort.subst_ground σ _ h.inputG,ite_true,flag,e]
    exact .inr ⟨good.1.2,good.2,by omega⟩
  | unsigned g t =>
    simp only [rule,e]
    simp [other,e] at hn
    simp only [sourceOK,e] at good
    rw [wrapped h (by simp [image,e])]
    refine ⟨2*(n-1)/2,Model.app_unary.mpr ⟨n/2, dv (by simp [flag,e]) good (show n/2 ≤ 1 by omega),.inl ?_⟩,
      by omega⟩
    have name : g.name = q.op := by simp [op,e]
    have eq : (g.subst σ).name = q.op := name
    rcases hn with rfl|rfl <;> simp [output,opNe name,eq,mask,e,Loose.encode,List.headD]
  | mask g a b =>
    simp only [rule,e]
    simp [other,e] at hn
    simp only [sourceOK,e,Bool.and_eq_true] at good
    rw [wrapped h (by simp [image,e])]
    have le : n-1 ≤ 1 := by omega
    have off : q.flag = false := by simp [flag,e]
    refine ⟨n-1,Model.app_binary.mpr ⟨n-1,n-1,dv off good.1 le,dv off good.2 le,.inl ?_⟩,
      by omega⟩
    have name : g.name = q.op := by simp [op,e]
    have eq : (g.subst σ).name = q.op := name
    simp [output,opNe name,eq,mask,e,List.headD,List.tail,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (two h))]
  | image a b t =>
    simp only [rule,e]
    simp [other,e] at hn
    simp only [sourceOK,e,Bool.and_eq_true] at good
    cases parts : MInt.parts? t with
    | none => simp [parts] at good
    | some pair =>
      obtain ⟨i,w⟩ := pair
      simp [parts] at good
      obtain ⟨_,⟨rfl,pos⟩,lt⟩ := good
      rw [Model.app_unary,fixed h]
      refine ⟨i.toNat,?_,?_⟩
      · simp only [Model.denote,token,KSort.subst_ground σ _ h.inputG,ite_true,flag,e,
          Bool.false_eq_true,ite_false]
        exact .inl ⟨i,parts,by rw [Int.emod_eq_of_lt (by omega) (show i < (2^q.width : Nat) by simpa using lt)]⟩
      · have ne : i.toNat ≠ 0 := by omega
        simp [output,image,e,List.headD,ne]
        omega

def fork (q : Branch) : ForkModel :=
  ⟨q.sort,q.initial,q.rule.lhs,q.rule.rhs,q.attrs,q.other,
    (q.model false).carrier,(q.model false).rel,q.token⟩

theorem sound (h : Checked q x) (modelExists : P3 (Structural.standard (Split.std ps priority)) x) :
    ¬ ∃ fs, Writable x fs ∧ P2 (Structural.standard (Split.std ps priority)) x fs := by
  refine ForkModel.sound (q := q.fork) ?_ modelExists
  refine ⟨h.ground,h.start,h.ty,h.rules,?_,?_,fun _ _ => Nat.two_pow_pos _,rfl,
    fun {_ m} => text (more := m) h,fun {m} => left (more := m) h,
    fun {m} => right (more := m) h⟩
  · cases e : q.source <;> simp [fork,other,e]
  · cases e : q.source <;> simp [fork,other,e]

theorem verified {id : String} {host : Exec.HostCompiler} (rules : Judgments)
    (ok : Exec.verify host x ⟨.undetermined id,.branch q⟩ = true) :
    (catalogueFor Backend.runtime (Structural.standard (Split.std ps priority)) rules).Holds x (.undetermined id) := by
  cases v : P1.refusal x with
  | some => simp [Exec.verify,v] at ok
  | none =>
    simp only [Exec.verify,v,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨.inr (.inr (.inr ⟨ok.1,.inr (.inr (.inl ⟨q,ok.2⟩))⟩)),sound (checked ((P1.refusal_none x).mp v) ok.2)⟩

end KoreLean.Rulings.Branch
