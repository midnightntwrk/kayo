import KoreLean.Proofs.Diagnostic.Isolated
import KoreLean.Proofs.Primitive.Domains
import KoreLean.Proofs.Diagnostic.Split

namespace KoreLean.Presentation
open Builtin
variable {sig : Signature}

theorem hook_excluded (pr : ∃ V, sig.Presents V) (on : active sig = true)
    {n k : String} {d : SortDecl} (found : sig.sorts[n]? = some d) (key : hookName? d.attrs = some k) : False := by
  obtain ⟨_,pr⟩ := pr
  have mem := ((pr.sort _ _).mp found).1
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp on).2 _ ((pr.text _).mpr mem)
  have empty : hookStrings d.attrs = [] := by
    simpa [hookForm] using (Bool.and_eq_true_iff.mp ok).1
  rw [hookName?,empty] at key
  contradiction

theorem domain_excluded (pr : ∃ V, sig.Presents V) (on : active sig = true)
    {s k} (dom : domainName? sig s = some k) : False := by
  match s with
  | .app n [] =>
    rw [domainName?] at dom
    obtain ⟨_,found,rest⟩ := CheckedCall.bind_some dom
    obtain ⟨_,key⟩ := CheckedCall.guard_some rest
    exact hook_excluded pr on found key
  | .app _ (_::_) | .var _ => contradiction

end KoreLean.Presentation

namespace KoreLean.Rulings.Loose

open Builtin

def other (q : Loose) := if q.offset.isSome then 3 else 2

/-- All represented float numbers can share zero in this fragment. The
    graph laws require only the specified images. A non-lexical token
    has two possible witnesses, and the wrapper is injective. -/
def edges (q : Loose) (more : Bool) (s : KSort) (a b : Nat) :=
  s = q.sort ∧ a = 0 ∧ (b = 1 ∨ (more = true ∧ b = q.other))

def encode (i : Int) : Nat := if 0 ≤ i then 2 * i.toNat else 2 * (-i).toNat - 1
theorem enc_inj (a b : Int) (eq : encode a = encode b) : a = b := by
  unfold encode at eq
  split at eq <;> split at eq <;> omega
theorem enc_onto (z : Nat) : ∃ a, encode a = z := by
  by_cases even : z % 2 = 0
  · exact ⟨(z / 2 : Nat), by unfold encode; split <;> omega⟩
  · exact ⟨-((z / 2 : Nat) : Int) - 1, by unfold encode; split <;> omega⟩

def decode (n : Nat) : Int :=
  if n % 2 = 0 then (n / 2 : Nat) else -((n / 2 : Nat) : Int) - 1

theorem decode_encode (a : Int) : decode (encode a) = a := by
  unfold decode encode
  split <;> split <;> omega

def output (q : Loose) (name : String) (xs : List Nat) : Nat :=
  if name = q.wrap then (xs.headD 0) + 1
  else if name = q.start then 0
  else if q.partialOp then
    let a := decode (xs.headD 0)
    let b := decode (xs.tail.headD 0)
    encode (if name = q.op then
      match xs with
      | [_,_,w] => Arithmetic.Slice.spec .unsigned a b.toNat (decode w).toNat
      | _ => a.tdiv b
    else a * b)
  else if name = q.op && q.addend.isSome then
    encode (decode (xs.headD 0) + decode (xs.tail.headD 0))
  else xs.headD 0

/-- On a partial integer operation arity distinguishes an unsigned
    slice from a truncating quotient. -/
def defined : List Nat → Prop
  | [_,i,w] => 0 ≤ decode i ∧ 0 ≤ decode w
  | xs => decode (xs.tail.headD 0) ≠ 0

/-- An invalid integer token can denote all integers at an operand sort.
    At unrelated sorts choose zero, so a separate assertion about the same
    spelling can still denote a single value. -/
def model (q : Loose) (more : Bool) : Model where
  Val := Nat
  carrier _ _ := True
  rel h xs z := (q.output h.name xs = z ∧
    (q.partialOp = true → h.name = q.op → defined xs)) ∨ (q.word = true ∧ h.name = q.op ∧ (z = 0 ∨ z = 1))
  token s t z := if q.integral then
      (q.foreign = true ∧ s = q.input) ∨
      (intToken? t = none ∧ (s = q.input ∨ q.addend.map Prod.fst = some s ∨ z = 0)) ∨
      ∃ i, intToken? t = some i ∧ encode i = z
    else z = 0 ∨ (BinaryFloat.invalidSyntax t = true ∧ z = 1)
  step := q.edges more

variable {q : Loose} {x : Request} {c : Choice} {more : Bool}

structure Checked (q : Loose) (x : Request) : Prop where
  simpleWidths : MInt.compound x.signature = false
  ne : q.wrap ≠ q.start
  wrap : q.op ≠ q.wrap
  op : q.op ≠ q.start
  ground : q.sort.ground = true
  start : x.start = Split.constant q.start
  ty : x.signature.result? x.start = some q.sort
  rules : x.signature.rules = [q.rule]
  all : x.signature.sentences.all (q.profile x.signature) = true
  reading : (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings
  validity : (outsideDomain.key,"no-sentence") ∈ x.readings
  opposed : unopposed x.signature = false
  invalid : q.inputs x.signature = true
  unobserved : q.integral = false → BinaryFloat.observesLiterals x.signature = false
  offset : q.offset.isSome = true → q.partialOp = true ∧ q.offset.bind intToken? = some 0 ∧
    (q.addend.bind fun p => intToken? p.2).any (· > 0) = true
  div : q.partialOp = true → q.word = false ∧ q.foreign = false ∧ q.addend.isSome = true ∧
      intToken? q.token = none ∧ (q.addend.bind fun p => intToken? p.2).any (· != 0) = true
  presents : ∃ V, x.signature.Presents V

theorem checked (valid : P1.Answerable x) (ok : q.checks x = true) : Checked q x := by
  unfold checks at ok
  obtain ⟨simpleWidths,a,b,d,g,s,t,r,p,n,v,u,f,unobserved,offset,div⟩ := of_decide_eq_true ok
  exact ⟨simpleWidths,a,b,d,g,s,t,r,p,n,v,u,f,unobserved,offset,div,_,valid.1.requestPresents x⟩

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
hasUnit d.attrs = false ∧
      ((hookName? d.attrs = none ∨
        (d.name = q.op ∧ (hookName? d.attrs = some "FLOAT.abs" ∨
          hookName? d.attrs = some "MINT.integer" ∨
          (hookName? d.attrs = some "INT.add" ∧ q.addend.isSome = true ∧ q.word = false ∧
           q.partialOp = false) ∨ ((hookName? d.attrs = some "INT.tdiv" ∨
            hookName? d.attrs = some "INT.bitRange") ∧ q.partialOp = true))) ∨
        (hookName? d.attrs = some "INT.mul" ∧ q.partialOp = true ∧
          d.name ≠ q.op ∧ d.name ≠ q.wrap ∧ d.name ≠ q.start))) ∧
      (q.partialOp = true → d.name = q.op → bare d.attrs "total" = false ∧
        constructorTerm d = false ∧ bare d.attrs "functional" = false) ∧
      (q.word = true → d.name = q.op → hasAttr d.attrs "function" = false ∧
        constructorTerm d = false ∧ bare d.attrs "functional" = false) ∧
      ((bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) →
        ((d.name = q.start ∧ d.args.length = 0) ∨ (d.name = q.wrap ∧ d.args.length = 1))) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem))).2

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

theorem plainSort (h : Checked q x) {n : String} {d : SortDecl}
    (found : x.signature.sorts[n]? = some d) :
    (hookName? d.attrs = none ∨ hookName? d.attrs = some q.scalar ∨
      (hookName? d.attrs = some "MINT.MInt" ∧ q.word = true ∧ d.params.length = 1 ∧ n = q.family)) ∧
    Text.hookless x.signature (.app n []) = false ∧ MInt.name? n = none ∧
    MInt.nat? d = none ∧ MInt.census x.signature (.app q.family [.app n []]) = [] := by
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨mem,name⟩ := (pr.sort _ _).mp found
  rw [← name]
  exact of_decide_eq_true (List.all_eq_true.mp h.all _ ((pr.text _).mpr mem))

theorem scalarOnly (h : Checked q x) {s k} (found : domainName? x.signature s = some k) :
    k = q.scalar := by
  match s with
  | .app n [] =>
    rw [domainName?] at found
    obtain ⟨d,ok,rest⟩ := CheckedCall.bind_some found
    obtain ⟨empty,key⟩ := CheckedCall.guard_some rest
    change hookName? d.attrs = some k at key
    have p := (plainSort h ok).1
    rw [key] at p
    rcases p with bad|eq|⟨_,_,len,_⟩
    · contradiction
    · exact Option.some.inj eq
    · simp [List.isEmpty_iff.mp empty] at len
  | .app _ (_::_) | .var _ => contradiction

theorem available (h : Checked q x) {s : KSort}
    (found : domainName? x.signature s = some integers.hook) : q.integral = true := by
  have p := scalarOnly h found
  cases e : q.integral <;> simp [scalar,e] at p ⊢

def intRep (h : Checked q x) (more : Bool) {s : KSort}
    (found : domainName? x.signature s = some integers.hook) :
    Representation integers (q.model more) s where
  encode := encode
  injective := enc_inj
  carrier z := ⟨fun _ => enc_onto z,fun _ => trivial⟩
  tokens := by
    rintro t ⟨a,ha⟩ z
    change intToken? t = some a at ha
    have real : ¬ (q.foreign = true ∧ s = q.input) := by
      rintro ⟨fr,rfl⟩
      have test := h.invalid
      unfold inputs at test
      split at test <;> simp [fr,found] at test
    change _ ↔ ∃ i : Int, intToken? t = some i ∧ encode i = z
    simp [model,available h found,real,ha]

theorem domain (h : Checked q x) : Isolated x.signature (q.model more) := by
  constructor
  · intro s k found
    rw [scalarOnly h found]
    cases e : q.integral <;> simp [scalar,e,scalarKeys]
  · intro s _ found
    have impossible := scalarOnly h found
    cases e : q.integral <;> simp [scalar,e] at impossible
  · intro s
    match s with
    | .app n [] =>
      cases found : x.signature.sorts[n]? with
      | some d => exact (plainSort h found).2.1
      | none => simp [Text.hookless,found]
    | .app _ (_::_) | .var _ => rfl
  · intro d mem k key
    have p := (marks h mem).2.1
    rw [key] at p
    simp [isolatedKeys] at p ⊢
    rcases p with ⟨_,a|a|⟨a,_⟩|⟨a|a,_⟩⟩|⟨a,_⟩ <;> simp [a]
  · exact fun _ _ found => ⟨intRep h more found⟩
  · intro d f decl key s t _ hs ht hu l r o a b z
    have p := (marks h decl.1).2.1
    change hookName? d.attrs = some "INT.add" at key
    rw [key] at p
    simp at p
    have tag : f.head.name = q.op :=
      (congrArg (fun o : Operation => o.head.name) decl.2.2.2).trans p.1
    rw [Representation.unique Bytes.intCodec l (intRep h more hs),
        Representation.unique Bytes.intCodec r (intRep h more ht),
        Representation.unique Bytes.intCodec o (intRep h more hu)]
    change (q.model more).rel f.head [encode a,encode b] z ↔
      ∃ v : Int, v = a + b ∧ encode v = z
    simp [model,output,tag,h.wrap,h.op,p.2.1,p.2.2.1,p.2.2.2,List.headD,decode_encode]
  · intro d f decl key s t _ hs ht hu l r o a b z
    have p := (marks h decl.1).2.1
    change hookName? d.attrs = some "INT.mul" at key
    rw [key] at p
    simp at p
    obtain ⟨on,ne,wrap,start⟩ := p
    have tag : f.head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
    rw [Representation.unique Bytes.intCodec l (intRep h more hs),
        Representation.unique Bytes.intCodec r (intRep h more ht),
        Representation.unique Bytes.intCodec o (intRep h more hu)]
    change (q.model more).rel f.head [encode a,encode b] z ↔
      ∃ v : Int, v = a * b ∧ encode v = z
    simp [model,output,tag,ne,wrap,start,on,List.headD,decode_encode]
  · intro d f decl key s t _ hs ht hu l r o a b z
    have p := (marks h decl.1).2.1
    change hookName? d.attrs = some "INT.tdiv" at key
    rw [key] at p
    simp at p
    have tag : f.head.name = q.op :=
      (congrArg (fun o : Operation => o.head.name) decl.2.2.2).trans p.1
    rw [Representation.unique Bytes.intCodec l (intRep h more hs),
        Representation.unique Bytes.intCodec r (intRep h more ht),
        Representation.unique Bytes.intCodec o (intRep h more hu)]
    change (q.model more).rel f.head [encode a,encode b] z ↔
      ∃ v : Int, (b ≠ 0 ∧ v = a.tdiv b) ∧ encode v = z
    simp [model,output,tag,h.wrap,h.op,p.2,(h.div p.2).1,List.headD,decode_encode,defined,and_comm]
    exact ⟨fun p => ⟨_,p.2,rfl,p.1⟩,by rintro ⟨_,eq,rfl,ne⟩; exact ⟨ne,eq⟩⟩

  · intro _ g ts t named dom out a xs args result graph z
    obtain ⟨d,decl,key⟩ := named
    have p := (marks h decl.1).2.1
    change hookName? d.attrs = some "INT.bitRange" at key
    rw [key] at p
    simp at p
    have tag : g.name = q.op :=
      (congrArg (fun o : Operation => o.head.name) decl.2.2.2).trans p.1
    obtain ⟨_,_,l,_,_,hl,rfl,_,_,m,_,_,hm,rfl,_,_,r,_,_,hr,rfl,_,rfl⟩ := args
    rw [Representation.unique Bytes.intCodec l (intRep h more hl),
        Representation.unique Bytes.intCodec m (intRep h more hm),
        Representation.unique Bytes.intCodec r (intRep h more hr),
        Representation.unique Bytes.intCodec out (intRep h more dom)]
    rcases graph with ⟨valid,rfl⟩|⟨invalid,rfl⟩
    · simp [model,output,tag,h.wrap,h.op,p.2,(h.div p.2).1,defined,List.headD,List.tail,
        intRep,decode_encode,valid.1,show (0 : Int) ≤ a.2.2.1 from valid.2]
    · change ¬ (0 ≤ (a.2.1 : Int) ∧ 0 ≤ (a.2.2.1 : Int)) at invalid
      simp [model,p.2,(h.div p.2).1,tag,defined,intRep,decode_encode,invalid]
  · intro _ found
    have bad := scalarOnly h found
    cases e : q.integral <;> simp [scalar,e] at bad
  · intro _ found
    have bad := scalarOnly h found
    cases e : q.integral <;> simp [scalar,e,Collections.Kind.hook] at bad
  · intro _ _ _ _ _ _ _ found
    have bad := scalarOnly h found
    cases e : q.integral <;> simp [scalar,e,Collections.Kind.hook] at bad

theorem mint (h : Checked q x) : MInt.Laws x.signature c (q.model more) := by
  have bound : MInt.LiteralBound x.signature (q.model more) := by
    intro _ _ test
    obtain ⟨_,_,ts,_,_,rfl,found,key,lookup,_,_,shape,ne,_⟩ := MInt.family test
    have empty := shape.resolve_right (by simp [h.simpleWidths])
    subst ts
    have p := (plainSort h found).1
    rw [key] at p
    obtain ⟨_,_,_,rfl⟩ := p.resolve_left (by simp) |>.resolve_left (by
      cases e : q.integral <;> simp [scalar,e])
    exact False.elim (ne (plainSort h lookup).2.2.2.2)
  refine ⟨index h,(domain h).ints,(domain h).bools,bound,?_⟩
  rintro _ _ ⟨_,_,m,n,d,ts,rfl,found,_,key,_,y,lookup,_,shape,mark⟩
  have empty := shape.resolve_right (by simp [h.simpleWidths])
  subst ts
  have p := (plainSort h found).1
  rw [key] at p
  obtain ⟨_,_,_,rfl⟩ := p.resolve_left (by simp) |>.resolve_left (by
    cases e : q.integral <;> simp [scalar,e])
  obtain ⟨_,_,name,nat,census⟩ := plainSort h lookup
  simp [MInt.Marked,MInt.Mark,name,nat,MInt.Literals,census] at mark

theorem floats (h : Checked q x) : BinaryFloat.Laws x.signature c (q.model more) := by
  have noBool := (domain (more := more) h).bools
  have noText := (domain (more := more) h).interprets strings (by decide)
  have ints := (domain (more := more) h).ints
  have floatsOnly {s} (key : domainName? x.signature s = some "FLOAT.Float") : q.integral = false := by
    have same := scalarOnly h key
    cases e : q.integral <;> simp [scalar,e] at same ⊢
  let r : BinaryFloat.Interpretation x.signature c (q.model more) :=
    ⟨fun _ _ v => v = (0 : Nat),by
      rintro _ _ key _ _ ⟨_,_,lex,_⟩
      exact ⟨(0 : Nat),rfl,fun z => by simp [model,BinaryFloat.validSyntax lex,floatsOnly key]; exact eq_comm⟩,
      ints,noBool,noText,fun _ _ _ => True,
      fun see _ key => False.elim (Bool.false_ne_true ((h.unobserved (floatsOnly key)).symm.trans see)),
      fun see _ key => False.elim (Bool.false_ne_true ((h.unobserved (floatsOnly key)).symm.trans see))⟩
  refine ⟨index h,r,?_⟩
  rintro head _ _ keyName ⟨d,decl,key⟩ _ result graph vs args v rep
  have marked := (marks h decl.1).2.1
  rw [key] at marked
  have off : q.integral = false := by
    have need := graph.needsFloat
    cases result with
    | fp | spread => exact floatsOnly rep.1
    | text =>
      obtain ⟨_, dom⟩ := graph.textFloat args
      exact floatsOnly dom
    | int | bool =>
      cases args with
      | nil => contradiction
      | @cons _ a _ _ _ _ arg _ =>
        cases a with
        | fp | spread => exact floatsOnly arg.1
        | int | bool | text => contradiction
  have name : head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
  have div : q.partialOp = false := Bool.eq_false_iff.mpr fun on => by
    simp [integral,(h.div on).2.2.1] at off
  simp [div] at marked
  have op := name.trans marked.1
  have hookCase := marked.2
  have no := off
  simp [integral] at no
  have relHead : ∀ z, (q.model more).rel head vs z ↔ vs.headD (0 : Nat) = z := by
    intro z
    simp [model,div,no.1,no.2,op,output,h.wrap,h.op]
  have keyEq : keyName = "FLOAT.abs" ∨ keyName = "MINT.integer" := by
    rcases hookCase with h1 | h2 | ⟨_, hadd, _⟩
    · exact .inl h1
    · exact .inr h2
    · simp [no.2] at hadd
  cases result with
  | int _ | bool _ | text _ =>
    have impossible := scalarOnly h rep.1
    simp [scalar,off] at impossible
  | fp _ =>
    intro z
    rw [rep.2, relHead z]
    cases args with
    | nil => rfl
    | @cons _ a _ _ _ _ hz _ =>
      cases a with
      | fp => change _ = z ↔ (0 : Nat) = z; rw [hz.2]; rfl
      | int | bool | text =>
        have impossible := scalarOnly h hz.1
        simp [scalar,off] at impossible
      | spread _ =>
        cases graph with
        | special s => cases s
        | conversionOf s => cases s
        | _ => contradiction
  | spread k =>
    cases k with
    | some => exact ⟨vs.headD (0 : Nat), fun y => (relHead y).trans eq_comm⟩
    | nan _ | anyNaN _ => exact ⟨vs.headD (0 : Nat), fun y => (relHead y).trans eq_comm, trivial⟩
    | none =>
      exfalso
      cases graph with
      | special s => cases s
      | conversionOf s => cases s
      | observation s => cases s
      | offSyntax => rcases keyEq with h1 | h2 <;> contradiction
      | mixed hm => rcases keyEq with rfl | rfl <;> simp [BinaryFloat.mixedKeys] at hm
      | unnamed u =>
        cases u with
        | arith hm => rcases keyEq with rfl | rfl <;> simp [BinaryFloat.arithKeys] at hm
        | select op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | function op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | bound op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | _ => rcases keyEq with h1 | h2 <;> contradiction
    | zero _ =>
      exfalso
      cases graph with
      | special s => cases s
      | conversionOf s => cases s
      | observation s => cases s
      | mixed hm => rcases keyEq with rfl | rfl <;> simp [BinaryFloat.mixedKeys] at hm
      | unnamed u =>
        cases u with
        | arith hm => rcases keyEq with rfl | rfl <;> simp [BinaryFloat.arithKeys] at hm
        | select op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | function op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | totalZero op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | functionZero op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | integral op => cases op <;> (rcases keyEq with h1 | h2 <;> contradiction)
        | _ => rcases keyEq with h1 | h2 <;> contradiction

theorem attributes (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    AttributeLaws x.signature c (q.model more) := by
  have count := ext _ _ h.reading
  have total {d f} (decl : Declared x.signature d f)
      (reason : bare d.attrs "total" = true ∨ constructorTerm d = true ∨
        bare d.attrs "functional" = true ∨ bare d.attrs "injective" = true ∨
        bare d.attrs "constructor" = true) : (q.model more).Total f := by
    intro xs _
    refine ⟨_,.inl ⟨rfl,?_⟩⟩
    intro on tag
    have name : f.head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
    rw [name] at tag
    obtain ⟨tot,ctor,func⟩ := (marks h decl.1).2.2.1 on tag
    rcases reason with a|a|a|a|a
    · simp [a] at tot
    · simp [a] at ctor
    · simp [a] at func
    all_goals
      have marked : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true := by
        first | exact .inl a | exact .inr a
      rcases (marks h decl.1).2.2.2.2 marked with ⟨e,_⟩|⟨e,_⟩
      · exact False.elim (h.op (tag.symm.trans e))
      · exact False.elim (h.wrap (tag.symm.trans e))
  have one {d f} (decl : Declared x.signature d f)
      (reason : hasAttr d.attrs "function" = true ∨ constructorTerm d = true ∨
        bare d.attrs "functional" = true ∨ bare d.attrs "injective" = true) :
      (q.model more).SingleValued f := by
    have no : q.word = true → f.head.name ≠ q.op := by
      intro word eq
      have name : f.head.name = d.name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
      rw [name] at eq
      have p := (marks h decl.1).2.2.2
      obtain ⟨fn,ctor,func⟩ := p.1 word eq
      rcases reason with a|a|a|a
      · simp [a] at fn
      · simp [a] at ctor
      · simp [a] at func
      rcases p.2 (.inr a) with ⟨e,_⟩|⟨e,_⟩
      · exact h.op (eq.symm.trans e)
      · exact h.wrap (eq.symm.trans e)
    rintro xs _ y z (a|⟨w,e,_⟩) (b|⟨w',e',_⟩)
    · exact Eq.trans (Eq.symm a.1) b.1
    · exact False.elim (no w' e')
    · exact False.elim (no w e)
    · exact False.elim (no w e)
  have shape {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
      (f.head.name = q.start ∧ f.args.length = 0) ∨ (f.head.name = q.wrap ∧ f.args.length = 1) := by
    have p := (marks h decl.1).2.2.2.2 mark
    rw [decl.2.2.2]
    simpa [SymbolDecl.operation] using p
  have normal {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true)
      {xs z} (a : (q.model more).rel f.head xs z) : q.output f.head.name xs = z := by
    rcases a with a|⟨_,eq,_⟩
    · exact a.1
    rcases shape decl mark with ⟨e,_⟩|⟨e,_⟩
    · exact False.elim (h.op (eq.symm.trans e))
    · exact False.elim (h.wrap (eq.symm.trans e))
  have mono {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
      (q.model more).Injective f := by
    intro xs ys hx hy z ax ay
    have eq : q.output f.head.name xs = q.output f.head.name ys :=
      Eq.trans (normal decl mark ax) (normal decl mark ay).symm
    have len {ts vs} (ht : (q.model more).TypedArgs ts vs) : vs.length = ts.length := by
      induction ts generalizing vs with
      | nil => cases vs <;> first | rfl | contradiction
      | cons _ _ ih =>
        cases vs with
        | nil => contradiction
        | cons => exact congrArg Nat.succ (ih ht.2)
    rcases shape decl mark with ⟨_,n⟩|⟨tag,n⟩
    · rw [List.length_eq_zero_iff.mp ((len hx).trans n),List.length_eq_zero_iff.mp ((len hy).trans n)]
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ((len hx).trans n)
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp ((len hy).trans n)
      simp [output,tag] at eq
      change a = b at eq
      rw [eq]
  refine {
    presentation := by
      intro on
      have check := h.invalid
      unfold inputs at check
      split at check
      · exact False.elim (Presentation.domain_excluded h.presents on
          (eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2))
      · exact False.elim (Presentation.domain_excluded h.presents on
          (eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2))
    algebraic := Algebra.absent (fun d mem => by
      have ok := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).1)
    functionBoundAt := by
      intro d f decl fn
      apply one decl (.inl ?_)
      rcases fn with mark|⟨_,mark⟩
      · exact List.any_eq_true.mpr ⟨_, List.contains_iff_mem.mp mark, by simp⟩
      · exact mark
    totalBound := fun _ _ decl mark _ => total decl (.inl mark)
    ctorTotal := fun _ _ decl mark => total decl (.inr (.inl mark))
    ctorCount := fun _ _ decl mark _ =>
      ⟨total decl (.inr (.inl mark)),one decl (.inr (.inl mark))⟩
    functional := fun _ _ decl mark _ =>
      ⟨total decl (.inr (.inr (.inl mark))),one decl (.inr (.inr (.inl mark)))⟩
    uniqueOutput := fun _ _ decl mark _ =>
      ⟨total decl (.inr (.inr (.inr (.inl mark)))),one decl (.inr (.inr (.inr mark)))⟩
    injective := fun _ _ decl mark _ => mono decl (.inr mark)
    constructorTotal := fun _ _ ⟨_,decl,mark,_⟩ => total decl (.inr (.inr (.inr (.inr mark))))
    monoAt := fun _ ⟨_,decl,mark,_⟩ _ => mono decl (.inl mark)
    apartAt := ?_
    cover := by intro _ _ ok; simp [count,h.opposed] at ok
    finite := by intro _ _ ok; simp [count] at ok }
  rintro f g first site _ _ ne _ z ⟨xs,_,a⟩ ⟨ys,_,b⟩
  obtain ⟨_,df,mf⟩ := constructor_of_flat (fun _ _ => noBelow h) first
  obtain ⟨_,dg,mg⟩ := site.constructor fun _ _ => noBelow h
  have eq : q.output f.head.name xs = q.output g.head.name ys :=
    Eq.trans (normal df (.inl mf) a) (normal dg (.inl mg) b).symm
  rcases shape df (.inl mf) with ⟨i,_⟩|⟨i,_⟩ <;>
    rcases shape dg (.inl mg) with ⟨j,_⟩|⟨j,_⟩ <;>
    simp [output,i,j,h.ne.symm] at ne eq

theorem ternary {M : Model} {σ : SortEnv} {ρ : Valuation M} {a b c : Pat} {g : Head} {z} :
    M.denote σ ρ (.app g [a,b,c]) z ↔
      ∃ i j k, M.denote σ ρ a i ∧ M.denote σ ρ b j ∧ M.denote σ ρ c k ∧
        M.rel (g.subst σ) [i,j,k] z := by
  simp only [Model.denote,Model.denoteArgs]
  constructor
  · rintro ⟨_,⟨i,_,rfl,x,j,_,rfl,y,k,_,rfl,t,rfl⟩,h⟩
    exact ⟨i,j,k,x,y,t,h⟩
  · rintro ⟨i,j,k,x,y,t,h⟩
    exact ⟨_,⟨i,_,rfl,x,j,_,rfl,y,k,_,rfl,t,rfl⟩,h⟩

theorem fact (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (p : Pat)
    (ok : q.law p = true) (z : Nat) : (q.model more).denote σ ρ p z := by
  unfold law at ok
  split at ok
  next v _ _ _ head =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
    obtain ⟨⟨rfl,off⟩,diff⟩ := ok
    refine ⟨q.output head.name [],trivial,trivial,fun y => ?_⟩
    simp [Model.denote,off,Valuation.put,Model.denoteArgs,model,Head.subst,diff]
    exact eq_comm
  next v _ _ _ head arg =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨rfl,off⟩,elem⟩,ne⟩,extra⟩ := ok
    refine ⟨q.output head.name [ρ.elem arg],trivial,trivial,fun y => ?_⟩
    rw [Model.app_unary]
    by_cases diff : head.name = q.op
    · simp [diff] at extra
      simp [Model.denote,off,elem,ne,Valuation.put,model,Head.subst,extra.1,extra.2]
      exact eq_comm
    · simp [Model.denote,off,elem,ne,Valuation.put,model,Head.subst,diff]
      exact eq_comm
  next v _ _ _ head i j =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
    obtain ⟨⟨⟨⟨⟨⟨rfl,off⟩,ei⟩,ej⟩,ni⟩,nj⟩,extra⟩ := ok
    refine ⟨q.output head.name [ρ.elem i,ρ.elem j],trivial,trivial,fun y => ?_⟩
    rw [Model.app_binary]
    by_cases diff : head.name = q.op
    · simp [diff] at extra
      simp [Model.denote,off,ei,ej,ni,nj,Valuation.put,model,Head.subst,extra.1,extra.2]
      exact eq_comm
    · simp [Model.denote,off,ei,ej,ni,nj,Valuation.put,model,Head.subst,diff]
      exact eq_comm
  next =>
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,tag⟩ := ok
    refine ⟨trivial,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨v,_,hv⟩ := Model.app_unary.mp b
    have hz := Model.app_nullary.mp a
    simp [model,Head.subst,output,tag,h.ne.symm,h.wrap.symm,h.op.symm] at hz hv
    omega
  next =>
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨tag,second⟩,third⟩,rfl⟩,rfl⟩ := ok
    refine ⟨trivial,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨u,hu,lu⟩ := Model.app_unary.mp a
    obtain ⟨v,hv,lv⟩ := Model.app_unary.mp b
    simp [model,Head.subst,output,tag,second,h.wrap.symm,List.headD] at lu lv
    have eq : u = v := Nat.succ.inj (lu.trans lv.symm)
    subst v
    apply Model.app_unary.mpr
    exact ⟨u,⟨hu,hv⟩,by simpa [model,Head.subst,output,third,h.wrap.symm,List.headD] using lu⟩
  next =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨rfl,rfl⟩,off⟩,tag⟩ := ok
    cases z with
    | zero => exact .inl (Model.app_nullary.mpr (by simp [model,output,Head.subst,h.ne.symm,h.op.symm]))
    | succ n =>
      refine .inr (.inl ⟨n,trivial,Model.app_unary.mpr ⟨n,?_,?_⟩⟩)
      · simp [Model.denote,off,Valuation.put]; rfl
      · simp [model,output,Head.subst,tag,h.wrap.symm,List.headD]
  next =>
    obtain ⟨on,f,g,a,b⟩ := of_decide_eq_true ok
    obtain ⟨word,foreign,extra,_⟩ := h.div on
    have void {t} (neg : (intToken? t).any (· < 0) = true) {s k}
        (hit : (q.model more).denote σ ρ (.dv s t) k) : decode k < 0 := by
      cases tok : intToken? t with
      | none => simp [tok] at neg
      | some i =>
        simp [tok] at neg
        simp [Model.denote,model,integral,foreign,extra,tok] at hit
        rw [← hit,decode_encode]
        exact neg
    refine ⟨trivial,fun _ => ⟨trivial,fun y => iff_of_false ?_ ?_⟩⟩
    · intro hit
      obtain ⟨i,j,k,_,_,hk,rel⟩ := ternary.mp hit
      exact Int.not_le.mpr (void a hk) (((rel.resolve_right (by simp [word])).2 on f).2)
    · intro hit
      obtain ⟨i,j,k,_,_,hk,rel⟩ := ternary.mp hit
      exact Int.not_le.mpr (void b hk) (((rel.resolve_right (by simp [word])).2 on g).2)
  next =>
    obtain ⟨on,f,g,a,b⟩ := of_decide_eq_true ok
    obtain ⟨word,foreign,extra,_⟩ := h.div on
    refine ⟨trivial,fun _ => ⟨trivial,fun y => ?_⟩⟩
    rw [Model.app_binary,Model.app_binary]
    simp [Model.denote,model,on,word,foreign,integral,extra,Head.subst,f,g,a,b,
      List.headD,defined,decode_encode]
  next _ _ _ _ _ _ v _ t _ _ _ =>
    obtain ⟨on,f,g,wrap,start,rfl,el,rfl,nonzero⟩ := of_decide_eq_true ok
    obtain ⟨word,foreign,extra,_⟩ := h.div on
    cases parse : intToken? t with
    | none => simp [parse] at nonzero
    | some n =>
      simp [parse] at nonzero
      refine ⟨trivial,fun _ => ⟨trivial,fun y => ?_⟩⟩
      rw [Model.app_binary]
      simp only [Model.app_binary]
      obtain ⟨i,hi⟩ := enc_onto (ρ.elem v)
      simp [Model.denote,model,word,foreign,integral,extra,Head.subst,f,g,wrap,start,
        h.wrap,h.op,parse,el,output,on,defined,List.headD,← hi,decode_encode,Int.mul_tdiv_cancel _ nonzero,
        nonzero]
      exact eq_comm
  next =>
    obtain ⟨on,foreign,off,ne,wrap,bad,ground,other,diff⟩ := of_decide_eq_true ok
    refine ⟨trivial,fun _ => ⟨trivial,fun y => ?_⟩⟩
    rw [Model.app_nullary]
    simp [Model.denote,Model.binary,model,output,Head.subst,on,foreign,off,ne,wrap,bad,
      KSort.subst_ground σ _ ground,other,diff]
    exact eq_comm
  next => contradiction

variable {ps : Registry.Table} {priority : Choice → Formula → Option Nat}

theorem structural (h : Checked q x) : Structural.Laws x.signature c (q.model more) := by
  have blocked : Generation.plain x.signature ≠ true := by
    intro plain
    have hasDom : ∃ s k, domainName? x.signature s = some k := by
      have tok := h.invalid
      unfold inputs at tok
      cases e : q.addend with
      | none =>
        simp only [e,Bool.and_eq_true,beq_iff_eq] at tok
        exact ⟨q.input,q.scalar,tok.1.2⟩
      | some p =>
        simp only [e,Bool.and_eq_true,beq_iff_eq] at tok
        exact ⟨p.1,"INT.Int",tok.1.2⟩
    obtain ⟨s,k,dom⟩ := hasDom
    match s with
    | .app n [] =>
      rw [domainName?] at dom
      obtain ⟨d,found,rest⟩ := CheckedCall.bind_some dom
      obtain ⟨_,hook⟩ := CheckedCall.guard_some rest
      obtain ⟨_,pr⟩ := h.presents
      have mem := ((pr.sort _ _).mp found).1
      have clean := List.all_eq_true.mp plain _ ((pr.text _).mpr mem)
      change (!d.hooked && !hookForm d.attrs && !d.hasDomainValues) = true at clean
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at clean
      have empty : hookStrings d.attrs = [] := by simpa [hookForm] using clean.1.2
      change hookName? d.attrs = some k at hook
      rw [hookName?,empty] at hook
      contradiction
    | .app _ (_::_) | .var _ => contradiction
  have data : Collapse.LocalCover x.signature c (q.model more) := by
    intro _ s d mem site
    simp only [Collapse.sole,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at site
    obtain ⟨⟨⟨⟨⟨⟨mark,rfl⟩,args⟩,outside⟩,_⟩,_⟩,allSent⟩ := site
    have shape := (marks h mem).2.2.2.2 (.inl (Bool.and_eq_true_iff.mp mark).1)
    rcases shape with ⟨eq,_⟩|⟨_,len⟩
    · have dSent := List.all_eq_true.mp allSent _ (Signature.mem_declarations.mp mem)
      have emptyParams : d.params = [] := by
        simp only [Bool.and_eq_true,List.isEmpty_iff] at dSent
        exact dSent.1.1.1.1.1
      obtain ⟨_,pr⟩ := h.presents
      have lookup : x.signature.symbols[d.name]? = some d :=
        (pr.symbol d.name d).mpr ⟨.inl ((pr.text _).mp (Signature.mem_declarations.mp mem)),rfl⟩
      have ty := h.ty
      rw [h.start,Split.constant,← eq] at ty
      simp [Signature.result?,Signature.profile?,lookup,emptyParams,guard,Option.bind_some,
        Option.map_some] at ty
      have env : KSort.inst [] [] = KSort.var := funext fun _ => rfl
      rw [env,KSort.subst_id] at ty
      simp [h.rules,rule,ty] at outside
    · simp [args] at len
  have images : HookImages.Laws x.signature c (q.model more) := by
    apply HookImages.unnamed
    intro d m k key test
    have ok := (domain (more := more) h).allowed d m k key
    simp only [List.mem_cons,List.not_mem_nil,or_false] at test
    rcases test with rfl|rfl <;> revert ok <;> decide
  have alg : Algebra.Laws x.signature (q.model more) :=
    Algebra.absent fun d mem => by
      have ok := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp ok).1
  refine ⟨images,fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),data,
    fun _ dom => False.elim ((domain (more := more) h).impossible dom (by decide)),
    (domain h).partialMake c,
    ⟨fun p => False.elim (blocked p),fun p => False.elim (blocked p),fun p => False.elim (blocked p)⟩,
    ⟨fun _ _ _ below => False.elim (noBelow h below),fun _ _ below => False.elim (noBelow h below),
      fun _ _ _ _ _ _ _ _ member => False.elim (noFamily h member)⟩,
    alg, ?_⟩
  intro _ _ d _ _ _ _ _ decl hook
  have info := (marks h decl.1).2.1
  rw [hook] at info
  rcases info with ⟨_|⟨_,_|_|⟨_,_⟩|⟨_|_,_⟩⟩⟩|⟨_,_⟩ <;> simp_all

theorem text (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    ModelsText (Structural.standard (Split.std ps priority)) x.signature c (fun _ => 50) (q.model more) where
  sorted := ⟨fun _ _ => ⟨(0 : Nat),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  sentences := fun _ mem active _ => EquationOrder.of_satisfies
    (fun _ _ σ _ ρ _ z _ => fact h σ ρ _ ((sentence h mem).2.2 active) z)
  aliases := fun d l r mem => False.elim (noAlias h d l r mem)
  attributes := attributes h ext
  units := Units.absent (fun _ mem => (marks h mem).1)
  injections := injections h _
  builtin := (domain h).runtime (index h) (injections h _) (mint h) (floats h)
  extra := ⟨trivial,structural h⟩

theorem left (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more)) (y : Nat) :
    (q.model more).denote σ ρ q.rule.lhs y ↔ y = 0 := by
  simp [rule,Rule.lhs,Split.constant,Model.denote,Model.denoteArgs,model,output,Head.subst,h.ne.symm,h.op.symm]
  exact eq_comm

theorem right (h : Checked q x) (σ : SortEnv) (ρ : Valuation (q.model more))
    (n : Nat) (hn : n = 0 ∨ n + 1 = q.other) : (q.model more).denote σ ρ q.rule.rhs (n + 1) := by
  apply Model.app_unary.mpr
  refine ⟨n,?_,.inl (by simp [Head.subst,output,List.headD,h.wrap.symm])⟩
  have tok := h.invalid
  unfold inputs at tok
  change (q.model more).denote σ ρ (.app ⟨q.op,q.params⟩ q.args) n
  unfold args
  cases offset : q.offset with
  | some t =>
    obtain ⟨on,zero,pos⟩ := h.offset (by simp [offset])
    have invalid := (h.div on).2.2.2.1
    simp [offset] at zero
    cases extra : q.addend with
    | none => simp [extra] at pos
    | some pair =>
      obtain ⟨s,w⟩ := pair
      simp [extra] at pos
      simp only [extra,Bool.and_eq_true] at tok
      have ground := tok.1.1.1.1.2
      cases parse : intToken? w with
      | none => simp [parse] at pos
      | some width =>
        simp [parse] at pos
        simp [other,offset] at hn
        have realize (a : Int) (lo : 0 ≤ a) (hi : a < (2^width.toNat : Nat)) (eq : encode a = n) :
            (q.model more).denote σ ρ (.app ⟨q.op,q.params⟩
              [.dv q.input q.token,.dv q.input t,.dv s w]) n := by
          refine ternary.mpr ⟨encode a,encode 0,encode width,?_,?_,?_,.inl ?_⟩
          · simp [Model.denote,model,integral,extra,KSort.subst_ground σ _ ground,invalid]
          · simp [Model.denote,model,integral,extra,zero]
          · simp [Model.denote,model,integral,extra,parse]
          · simp [Head.subst,output,on,h.wrap,h.op,defined,List.tail,List.headD,
              decode_encode,Arithmetic.Slice.spec,Int.le_of_lt pos]
            rw [Int.emod_eq_of_lt lo (by simpa using hi),eq]
        have large := Nat.one_lt_two_pow (show width.toNat ≠ 0 by omega)
        rcases hn with a|a
        · exact realize 0 (by decide) (by omega) (by rw [a]; rfl)
        · exact realize 1 (by decide) (by omega) (by rw [show n = 2 by omega]; rfl)
  | none =>
    simp [other,offset] at hn
    have hn : n = 0 ∨ n = 1 := by omega
    cases extra : q.addend with
    | none =>
      simp only [extra, Bool.and_eq_true,Bool.not_eq_true'] at tok
      have off : q.partialOp = false := Bool.eq_false_iff.mpr fun on => by
        have sel := (h.div on).2.2.1
        simp [extra] at sel
      apply Model.app_unary.mpr
      cases word : q.word with
      | false =>
        simp [word] at tok
        exact ⟨n,by simp [Model.denote,model,integral,extra,word,tok.2]; exact hn,
          .inl (by simp [Head.subst,output,off,extra,h.wrap,h.op,List.headD])⟩
      | true =>
        simp [word,Option.isSome_iff_exists] at tok
        obtain ⟨i,hi⟩ := tok.2
        exact ⟨encode i,by simp [Model.denote,model,integral,word]; exact .inr (.inr ⟨i,hi,rfl⟩),
          .inr ⟨word,rfl,hn⟩⟩
    | some pair =>
      obtain ⟨s,t⟩ := pair
      simp only [extra,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
        Option.isNone_iff_eq_none] at tok
      obtain ⟨⟨⟨⟨⟨word,ground⟩,gs⟩,_⟩,_⟩,bad⟩ := tok
      obtain ⟨target,ht⟩ := enc_onto n
      by_cases on : q.partialOp = true
      · obtain ⟨_,_,_,invalid,divisor⟩ := h.div on
        simp only [extra,Option.bind_some] at divisor
        cases parse : intToken? t with
        | none => simp [parse] at divisor
        | some i =>
          simp [parse] at divisor
          refine Model.app_binary.mpr ⟨encode (target*i),encode i,?_,?_,.inl ?_⟩
          · simp [Model.denote,model,integral,extra,KSort.subst_ground σ _ ground,invalid]
          · simp [Model.denote,model,integral,extra,parse]
          · simp [Head.subst,output,on,h.wrap,h.op,defined,List.tail,List.headD,decode_encode,divisor,
              Int.mul_tdiv_cancel _ divisor,ht]
      have existsInput (p) : ∃ i : Int, intToken? p = none ∨ intToken? p = some i := by
        cases read : intToken? p with
        | none => exact ⟨0,.inl rfl⟩
        | some a => exact ⟨a,.inr rfl⟩
      have make (a b : Int) (sum : a + b = target)
          (la : q.foreign = true ∨ intToken? q.token = none ∨ intToken? q.token = some a)
          (lb : intToken? t = none ∨ intToken? t = some b) :
          (q.model more).denote σ ρ (.app ⟨q.op,q.params⟩ [.dv q.input q.token,.dv s t]) n := by
        refine Model.app_binary.mpr ⟨encode a,encode b,?_,?_,.inl ?_⟩
        · simp only [Model.denote,model,KSort.subst_ground σ _ ground,integral,extra,
            Option.isSome_some,Bool.or_true,ite_true]
          exact la.imp (fun k => ⟨k,trivial⟩) (fun e => e.imp (fun k => ⟨k,.inl trivial⟩) fun k => ⟨a,k,rfl⟩)
        · simp only [Model.denote,model,KSort.subst_ground σ _ gs,integral,extra,
            Option.isSome_some,Bool.or_true,ite_true]
          exact .inr (lb.imp (fun k => ⟨k,.inr (.inl rfl)⟩) fun k => ⟨b,k,rfl⟩)
        · simp [Head.subst,output,h.wrap,h.op,on,extra,List.tail,List.headD,decode_encode,sum,ht]
      rcases bad with first|second
      · obtain ⟨b,hb⟩ := existsInput t
        exact make (target-b) b (by omega) (first.imp_right .inl) hb
      · obtain ⟨a,ha⟩ := existsInput q.token
        exact make a (target-a) (by omega) (.inr ha) (.inl second)

def fork (q : Loose) : ForkModel :=
  ⟨q.sort,Split.constant q.start,q.rule.lhs,q.rule.rhs,q.attrs,q.other,
    (q.model false).carrier,(q.model false).rel,(q.model false).token⟩

theorem sound (h : Checked q x) (existsModel : P3 (Structural.standard (Split.std ps priority)) x) :
    ¬ ∃ fs, Writable x fs ∧ P2 (Structural.standard (Split.std ps priority)) x fs := by
  refine ForkModel.sound (q := q.fork) ?_ existsModel
  refine ⟨h.ground,h.start,h.ty,h.rules,?_,?_,fun _ => trivial,rfl,
    fun {_ m} => text (more := m) h,fun {m} σ ρ z =>
      ⟨left (more := m) h σ ρ z,left (more := m) h σ ρ z⟩,?_⟩
  · simp [fork,other]; split <;> decide
  · simp [fork,other]; split <;> decide
  · intro m σ ρ n hn
    change n = 1 ∨ n = q.other at hn
    have pos : 0 < q.other := by unfold other; split <;> decide
    have eq : n-1+1 = n := by omega
    exact eq ▸ right (more := m) h σ ρ (n-1) (by omega)

theorem verified {id : String} {host : Exec.HostCompiler} (rules : Judgments)
    (ok : Exec.verify host x ⟨.undetermined id,.loose q⟩ = true) :
    (catalogueFor Backend.runtime (Structural.standard (Split.std ps priority)) rules).Holds x (.undetermined id) := by
  cases v : P1.refusal x with
  | some => simp [Exec.verify,v] at ok
  | none =>
    simp only [Exec.verify,v,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨.inr (.inr (.inr ⟨ok.1,.inr (.inl ⟨q,ok.2⟩)⟩)),sound (checked ((P1.refusal_none x).mp v) ok.2)⟩

end KoreLean.Rulings.Loose
