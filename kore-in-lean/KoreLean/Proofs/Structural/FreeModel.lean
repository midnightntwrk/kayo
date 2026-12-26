import KoreLean.Proofs.Structural.Encoding
import KoreLean.Proofs.Diagnostic.Isolated
import KoreLean.Proofs.Primitive.Domains
import KoreLean.Rulings.FreePart
import KoreLean.Registry.Witness

namespace KoreLean.Rulings.FreePart
open Builtin Collections
open Held (pack)
set_option synthInstance.maxSize 4096

variable {q : FreePart} {x : Request} {c : Choice}

structure Checked (q : FreePart) (x : Request) : Prop where
  start : x.start = q.rule.lhs
  rules : x.signature.rules = [q.rule]
  ty : x.signature.result? x.start = some q.state
  ground : q.state.ground = true
  all : x.signature.sentences.all (q.profile x.signature) = true
  opposed : unopposed x.signature = false
  ctor : (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings
  accepts : Registry.accepts Registry.parameters x.readings = true
  num : domainName? x.signature q.num = some integers.hook
  list : domainName? x.signature q.list = some Kind.list.hook
  make : Named x.signature ⟨q.make,[]⟩ [q.num,item] q.list "LIST.make"
  count : intToken? q.count = some 0
  literal : (intToken? q.literal).isSome = true
  numFree : q.plain q.num = true
  flagFree : q.flag.all q.plain = true
  itemFree : q.plain item = true
  diff : if q.direct then q.mid = q.state ∧ q.second ≠ q.base ∧ q.flag = none else q.mid ≠ q.state
  lm : q.list ≠ q.mid
  ls : q.list ≠ q.state
  number : q.small q.num = false
  wide : q.small q.list = false
  state : q.small q.state = false
  wrappers : q.outer ≠ q.inner
  key : q.identity q.key = true
  first : q.second ≠ some q.start
  elements : ∀ n ∈ q.elements, n ≠ q.outer ∧ n ≠ q.inner
  sizes : ∀ n ∈ q.sizes, n ≠ q.outer ∧ n ≠ q.inner ∧ n ∉ q.elements
  im : q.inner ≠ q.make
  sibling : q.sibling.all (fun t => q.direct && (intToken? t).isSome) = true
  presents : ∃ V, x.signature.Presents V

theorem checked (valid : P1.Answerable x) {s id v p}
    (yes : q.checks x s id v p = true) :
    Checked q x ∧ v.ty = q.list ∧ v.isSet = false ∧ id = Rulings.offRange ∧ p = q.wrap (.var v) := by
  unfold checks at yes
  obtain ⟨rfl,ty,elem,id',wrap,a,b,d,e,f,g,i,j,k,l,m,n,o,r,t,u,w,y,z,A,B,C,D,E,F,G,H,I,J⟩ :=
    of_decide_eq_true yes
  refine ⟨⟨a,b,d,e,f,g,i,j,k,l,named_sound m,n,o,r,t,u,w,y,z,A,B,C,D,E,F,?_,?_,I,J,_,valid.1.requestPresents x⟩,
    ty,elem,id',wrap⟩
  · simpa [List.all_eq_true] using G
  · simpa [List.all_eq_true,checks.identityExceptSize,and_assoc] using H

noncomputable def lengthCode (n : Nat) : Nat := by
  classical
  exact if h : ∃ xs, pack xs = n then (Classical.choose h).length else 0

theorem length_pack (xs : List Nat) : lengthCode (pack xs) = xs.length := by
  have e : ∃ ys, pack ys = pack xs := ⟨xs,rfl⟩
  rw [lengthCode,dite_eq_left e,Held.pack_injective (Classical.choose_spec e)]

def tag (q : FreePart) (n : String) : Nat := if q.second = some n then 1 else 0

def embed (q : FreePart) (z : Nat) : Nat :=
  if q.flag.isSome then if z = 0 then 1 else 0 else if q.direct then z+1 else z+2

def target (q : FreePart) :=
  match q.sibling with
  | some t => Held.pair 0 (Loose.encode ((intToken? t).getD 0)) + 1
  | none => if q.direct then q.embed 0 else q.embed 0 + 1

theorem directFacts (h : Checked q x) (on : q.direct = true) :
    q.mid = q.state ∧ q.second ≠ q.base ∧ q.flag = none := by simpa [on] using h.diff

theorem target_ne (h : Checked q x) : q.target ≠ 0 := by
  unfold target
  split
  · exact Nat.succ_ne_zero _
  split
  next on => simp [embed,on,(directFacts h on).2.2]
  next => exact Nat.succ_ne_zero _

noncomputable def unary (q : FreePart) (name : String) (a : Nat) :=
  if name = q.outer then a + 1
  else if name = q.inner then q.embed a
  else if name ∈ q.elements then pack [a]
  else if name ∈ q.sizes then Loose.encode (lengthCode a : Int)
  else a

noncomputable def output (q : FreePart) (name : String) : List Nat → Option Nat
  | [] => some (q.tag name)
  | [a] => some (q.unary name a)
  | [a,b] => if name = q.make then
      (Sequence.makeWindow (Loose.decode a)).front.map fun n => pack (List.replicate n b)
    else if name = q.inner then some (Held.pair a b + 1) else some 0
  | _ => some 0

def carrier (q : FreePart) (s : KSort) (n : Nat) := q.small s = true → n ≤ 1

noncomputable abbrev model (q : FreePart) : Model where
  Val := Nat
  carrier := q.carrier
  rel h xs z := q.output h.name xs = some z
  token s t z := (s = q.num ∧ ∃ i, intToken? t = some i ∧ Loose.encode i = z) ∨
    (q.flag = some s ∧ ∃ b : Bool, t = toString b ∧ b.toNat = z)
  step s a b := s = q.state ∧ a = 0 ∧ b = q.target

theorem ident {n} (h : q.identity n = true) (a : Nat) : q.unary n a = a := by
  simp [identity] at h
  simp [unary,h]

theorem inner_eq (h : Checked q x) (a : Nat) : q.unary q.inner a = q.embed a := by
  simp [unary,Ne.symm h.wrappers]

theorem elem (h : Checked q x) {n} (mem : n ∈ q.elements) (a : Nat) : q.unary n a = pack [a] := by
  simp [unary,mem,h.elements _ mem]

theorem size (h : Checked q x) {n} (mem : n ∈ q.sizes) (xs : List Nat) :
    q.unary n (pack xs) = Loose.encode (xs.length : Int) := by
  simp [unary,mem,h.sizes _ mem,length_pack]

theorem typedUnary (h : Checked q x) {n s t a} (ok : q.narrow n s t = true) (ty : q.carrier s a) :
    q.carrier t (q.unary n a) := by
  intro small
  simp [narrow,small] at ok
  rcases ok with ⟨b,i⟩|⟨rfl,f⟩
  · rw [ident i]; exact ty b
  · rw [inner_eq h,embed,ite_eq_left f]; split <;> decide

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
    hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false ∧ (asserted f = true → q.law x.signature f.body = true) :=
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

theorem injections (h : Checked q x) (M : Model) : M.InjectionLaws x.signature := by
  exact ⟨fun _ _ k => False.elim (noBelow h k),fun _ _ k => False.elim (noBelow h k),
    fun _ _ _ k => False.elim (noBelow h k),fun _ _ k => False.elim (noBelow h k),
    fun _ _ _ k => False.elim (noBelow h k)⟩

theorem marksOf (h : Checked q x) {d : SymbolDecl} (mem : d ∈ x.signature.declarations) :
    q.Allowed d :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem))).1).1

theorem op {d f} (h : Checked q x) (decl : Declared x.signature d f) :
    f.head.name = d.name ∧ f.args = d.args ∧ f.result = d.result := by
  obtain ⟨_,out,args,_⟩ := marksOf h decl.1
  rw [decl.2.2.2]
  simp [SymbolDecl.operation,← KSort.substList_map,KSort.substList_ground _ _ (List.all_eq_true.mp args),
    KSort.subst_ground _ _ out]

theorem symbols (h : Checked q x) {g ts s} (found : x.signature.profile? g = some (ts,s)) :
    ∃ d ∈ x.signature.declarations, g.name = d.name ∧ ts = d.args ∧ s = d.result := by
  unfold Signature.profile? at found
  obtain ⟨d,ok,rest⟩ := CheckedCall.bind_some found
  obtain ⟨_,eq⟩ := CheckedCall.guard_some rest
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨src,name⟩ := (pr.symbol _ _).mp ok
  rcases src with sym|⟨l,r,a⟩
  · have mem := Signature.mem_declarations.mpr ((pr.text _).mpr sym)
    obtain ⟨_,out,args,_⟩ := marksOf h mem
    refine ⟨d,mem,name.symm,?_⟩
    have same := Option.some.inj eq
    rw [KSort.substList_ground _ _ (List.all_eq_true.mp args),KSort.subst_ground _ _ out] at same
    exact Prod.mk.inj same.symm
  · exact False.elim (noAlias h _ _ _ ((pr.text _).mpr a))

theorem sorted (h : Checked q x) : q.model.Sorted x.signature where
  nonempty := fun _ _ => ⟨(0:Nat),fun _ => by decide⟩
  steps := by
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    exact ⟨fun _ => by decide,fun bad => nomatch h.state.symm.trans bad⟩
  tokens := by
    rintro _ _ _ _ (⟨rfl,_⟩|⟨_,b,_,rfl⟩)
    · exact fun bad => nomatch h.number.symm.trans bad
    · intro _; cases b <;> decide
  symbols := by
    intro g ts s found _ xs typed z rel small
    obtain ⟨d,mem,name,rfl,rfl⟩ := symbols h found
    obtain ⟨_,_,_,_,_,_,limit,_⟩ := marksOf h mem
    change q.output g.name xs = some z at rel
    rw [name] at rel
    rcases limit small with nil|⟨one,ok⟩
    · rw [nil] at typed
      cases xs <;> try contradiction
      cases Option.some.inj rel
      unfold tag; split <;> decide
    · obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp one
      rw [eq] at typed ok
      cases xs with
      | nil => contradiction
      | cons b bs =>
        obtain ⟨hb,rest⟩ := typed
        cases bs <;> try contradiction
        cases Option.some.inj rel
        exact typedUnary h ok hb small

theorem sorts (h : Checked q x) {n : String} {d : SortDecl}
    (found : x.signature.sorts[n]? = some d) :
    Text.hookless x.signature (.app n []) = false ∧
      (hookName? d.attrs = none ∨ (hookName? d.attrs = some "INT.Int" ∧ KSort.app n [] = q.num) ∨
        (hookName? d.attrs = some "LIST.List" ∧ KSort.app n [] = q.list) ∨
        (hookName? d.attrs = some "BOOL.Bool" ∧ some (KSort.app n []) = q.flag)) := by
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨mem,name⟩ := (pr.sort _ _).mp found
  rw [← name]
  exact of_decide_eq_true (List.all_eq_true.mp h.all _ ((pr.text _).mpr mem))

theorem scalarOnly (h : Checked q x) {s k} (found : domainName? x.signature s = some k) :
    (k = "INT.Int" ∧ s = q.num) ∨ (k = "LIST.List" ∧ s = q.list) ∨
    (k = "BOOL.Bool" ∧ some s = q.flag) := by
  match s with
  | .app n [] =>
    rw [domainName?] at found
    obtain ⟨d,ok,rest⟩ := CheckedCall.bind_some found
    obtain ⟨_,key⟩ := CheckedCall.guard_some rest
    change hookName? d.attrs = some k at key
    simpa [key] using (sorts h ok).2
  | .app _ (_::_) | .var _ => contradiction

theorem hooks (h : Checked q x) {g as s k} (named : Named x.signature g as s k) :
    (k = "LIST.make" ∧ g.name = q.make) ∨ (k = "LIST.element" ∧ g.name ∈ q.elements) ∨
      (k = "LIST.size" ∧ g.name ∈ q.sizes) := by
  obtain ⟨d,decl,key⟩ := named
  have name : g.name = d.name := (op h decl).1
  simpa [key,name] using (marksOf h decl.1).2.2.2.1

theorem notFlag (h : Checked q x) : q.flag ≠ some q.num := by
  intro eq
  have a := h.number
  simp [small,eq] at a

noncomputable def intRep (h : Checked q x) : Representation integers q.model q.num where
  encode := Loose.encode
  injective := Loose.enc_inj
  carrier z := ⟨fun _ => Loose.enc_onto z,fun _ bad => nomatch h.number.symm.trans bad⟩
  tokens := by
    intro t _ z
    change _ ↔ ∃ i : Int, intToken? t = some i ∧ Loose.encode i = z
    simp [notFlag h]

noncomputable def boolRep (h : Checked q x) {s} (eq : some s = q.flag) :
    Representation booleans q.model s where
  encode := Bool.toNat
  injective := by intro a b; cases a <;> cases b <;> simp
  carrier z := by
    change (q.small s = true → z ≤ 1) ↔ ∃ a : Bool, a.toNat = z
    simp [small,← eq,Bool.exists_bool]
    omega
  tokens := by
    intro t _ z
    have ne : s ≠ q.num := fun e => notFlag h (eq.symm.trans (congrArg some e))
    change _ ↔ ∃ b : Bool, t = toString b ∧ b.toNat = z
    simp [eq,ne]

theorem encoded (h : Checked q x) {t} (dom : domainName? x.signature t = some integers.hook)
    (ri : Representation integers q.model t) (n : Int) : ri.encode n = Loose.encode n := by
  rcases scalarOnly h dom with ⟨_,rfl⟩|⟨bad,_⟩|⟨bad,_⟩ <;> try contradiction
  rw [Representation.unique Bytes.intCodec ri (intRep h)]
  rfl

theorem made (h : Checked q x) {g as s} (named : Named x.signature g as s "LIST.make")
    {t} (dom : domainName? x.signature t = some integers.hook)
    (ri : Representation integers q.model t) (n : Int) (hn : 0 ≤ n) (b z : Nat) :
    q.model.rel g [ri.encode n,b] z ↔ pack (List.replicate n.toNat b) = z := by
  have name := hooks h named
  simp at name
  rw [encoded h dom ri]
  change q.output g.name [Loose.encode n,b] = some z ↔ _
  simp [output,name,Loose.decode_encode,Sequence.makeWindow,hn]

theorem partialMake (h : Checked q x) : PartialMake x.signature c q.model := by
  intro _ g t s named dom _ _ n neg
  rcases scalarOnly h dom with ⟨_,rfl⟩|⟨bad,_⟩|⟨bad,_⟩ <;> try contradiction
  refine ⟨Loose.encode n,(fun bad => nomatch h.number.symm.trans bad),.inl ⟨rfl,n,intToken?_repr n,rfl⟩,?_⟩
  intro b _ z
  have name := hooks h named
  simp at name
  change q.output g.name [Loose.encode n,b] ≠ some z
  simp [output,name,Loose.decode_encode,Sequence.makeWindow,Int.not_le.mpr neg]

theorem sized (h : Checked q x) {g as t} (named : Named x.signature g as t "LIST.size")
    (dom : domainName? x.signature t = some integers.hook)
    (ri : Representation integers q.model t) (xs : List Nat) (z : Nat) :
    q.model.rel g [pack xs] z ↔ ri.encode (Int.ofNat xs.length) = z := by
  have mem := hooks h named
  simp at mem
  rw [encoded h dom ri]
  exact Option.some_inj.trans (by rw [size h mem]; rfl)

theorem observers (h : Checked q x) : Sequence.Observers.Laws x.signature q.model := by
  intro s _ _ _ _
  refine ⟨⟨pack,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro _ key; have := hooks h key; simp at this
  · intro g key a _ z
    have mem := hooks h key
    simp at mem
    exact Option.some_inj.trans (by rw [elem h mem])
  · intro _ key; have := hooks h key; simp at this
  · intro _ key; have := hooks h key; simp at this
  · intro _ _ key dom ri n b hn _ z; exact made h key dom ri n hn b z
  · intro _ _ key dom ri xs _ z; exact sized h key dom ri xs z
  · intro _ _ _ key; have := hooks h key; simp at this
  · intro _ _ key; have := hooks h key; simp at this

theorem lists (h : Checked q x) : ListLaw x.signature q.model := by
  intro s dom _
  rcases scalarOnly h dom with ⟨bad,_⟩|⟨_,rfl⟩|⟨bad,_⟩ <;> try contradiction
  refine ⟨(0 : Nat),fun _ => by decide,fun _ _ k t ri b _ z => made h k t ri 0 (by decide) b z,?_,?_⟩
  · intro _ _ k t ri n hn b _
    refine ⟨pack (List.replicate n.toNat b),(fun bad => nomatch h.wide.symm.trans bad),
      fun z => made h k t ri n hn b z,?_⟩
    intro g t key d r z
    simpa [show max n 0 = n by omega] using sized h key d r (List.replicate n.toNat b) z
  · rintro _ ⟨d,decl,unit⟩
    have eq := (op h decl).2.1
    have casesL := (marksOf h decl.1).2.2.2.2.2.2.2.2.2 (op h decl).2.2.symm
    rcases casesL with same|⟨_,len⟩|⟨_,_,off⟩
    · have one := (marksOf h decl.1).2.2.2.2.1 same
      have few := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp decl.1))).1).2
      have someKey := one.2.1
      simp only [hookForm,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at few
      rcases few with empty | single
      · simp at empty; simp [empty] at unit
      · obtain ⟨key,e⟩ := List.length_eq_one_iff.mp single
        simp [e] at unit someKey
        exact False.elim ((by decide : "LIST.make" ≠ "LIST.unit") (someKey.trans unit.symm))
    · rw [← eq] at len; contradiction
    · exact False.elim (off unit)

theorem isolated (h : Checked q x) : Isolated x.signature q.model := by
  constructor
  · intro s k found
    rcases scalarOnly h found with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · intro s _ found
    rcases scalarOnly h found with ⟨bad,_⟩|⟨bad,_⟩|⟨_,e⟩ <;> try contradiction
    exact ⟨boolRep h e⟩
  · intro s
    match s with
    | .app n [] =>
      cases found : x.signature.sorts[n]? with
      | some d => exact (sorts h found).1
      | none => simp [Text.hookless,found]
    | .app _ (_::_) | .var _ => rfl
  · intro d mem k key
    have p := (marksOf h mem).2.2.2.1
    simp [key] at p
    rcases p with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  · intro s _ found
    rcases scalarOnly h found with ⟨_,rfl⟩|⟨bad,_⟩|⟨bad,_⟩ <;> try contradiction
    exact ⟨intRep h⟩
  · intro d _ decl key
    have p := (marksOf h decl.1).2.2.2.1
    simp [key,addSpec] at p
  · intro d _ decl key
    have p := (marksOf h decl.1).2.2.2.1
    simp [key] at p
  · intro d _ decl key
    have p := (marksOf h decl.1).2.2.2.1
    simp [key,Division.spec] at p
  · intro _ _ _ _ ⟨d,decl,key⟩
    have p := (marksOf h decl.1).2.2.2.1
    simp [key,Arithmetic.Slice.rule,Arithmetic.Slice.key] at p
  · exact observers h
  · exact lists h
  · exact fun _ => partialMake h

theorem mint (h : Checked q x) : MInt.Laws x.signature c (q.model) := by
  have bound : ∀ (m : String) (d : SortDecl), x.signature.sorts[m]? = some d → hookName? d.attrs ≠ some "MINT.MInt" := by
    intro _ _ found key
    have p := (sorts h found).2
    simp [key] at p
  refine ⟨index h,(isolated h).ints,(isolated h).bools,MInt.LiteralBound.absent bound,?_⟩
  rintro _ _ ⟨_,_,_,_,_,_,rfl,found,_,key,_⟩
  have p := (sorts h found).2
  simp [key] at p

theorem floats (h : Checked q x) : BinaryFloat.Laws x.signature c (q.model) := by
  have absent {s} (f : domainName? x.signature s = some "FLOAT.Float") : False := by
    have a := scalarOnly h f
    simp at a
  let r : BinaryFloat.Interpretation x.signature c (q.model) :=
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

end KoreLean.Rulings.FreePart
