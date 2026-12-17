import KoreLean.Builtins.EmptyArgument
import KoreLean.Builtins.Collections.Sequence.Observers
import KoreLean.Builtins.RangeMap.Spine
import KoreLean.Builtins.ListUnit

namespace KoreLean.Builtin.Collections.ListView

open Sequence.Observers (Graph)
open RangeMap.Runtime (ternary)

/-- t34. The items of a concatenation survive a change of list sort.
    The two sorts need not use the same representation. -/
def Cross (sig : Signature) (M : Model) : Prop :=
  ∀ cat a b, Named sig cat [b,b] a "LIST.concat" → a ≠ b →
    domainName? sig a = some "LIST.List" → domainName? sig b = some "LIST.List" →
    libraryElement sig .list a = true → libraryElement sig .list b = true →
    ∃ (dst : Graph sig M a) (src : Graph sig M b),
      ∀ xs ys, (∀ x ∈ xs ++ ys, M.carrier item x) →
        ∀ z, M.rel cat [src.pack xs,src.pack ys] z ↔ dst.pack (xs ++ ys) = z

structure Facts (u : Equality.Runtime) (choice : Choice) (M : Model) (ρ : Valuation M) : Prop where
  basis : Equality.Basis u choice M ρ
  cross : Cross u.sig M
  lists : Sequence.Observers.Laws u.sig M
  written : EmptyArgument.Facts u.sig M

variable {u : Equality.Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

/-- A slice may need the element writer of the result sort even when
    its entire contents came from one branch of a foreign concatenation. -/
def slice (u : Equality.Runtime) (c : Call) : Result :=
  match c.args with
  | [.app cat [.app e [p],.app d [q]],.dv n x,.dv t y] =>
    let a := c.op.result
    match u.sig.result? (.app e [p]), element? u.sig a with
    | some b, some w =>
      if c.op.args = [a,n,n] ∧ t = n ∧ domainName? u.sig n = some integers.hook ∧
          a ≠ b ∧ named u.sig cat [b,b] a "LIST.concat" = true ∧
          domainName? u.sig a = some "LIST.List" ∧ domainName? u.sig b = some "LIST.List" ∧
          libraryElement u.sig .list a = true ∧ libraryElement u.sig .list b = true ∧
          named u.sig e [item] b "LIST.element" = true ∧ named u.sig d [item] b "LIST.element" = true ∧
          named u.sig w [item] a "LIST.element" = true ∧
          u.accept item p = true ∧ u.accept item q = true ∧
          intToken? x = some 0 ∧ intToken? y = some 1 then .value (.app w [p])
      else .unknown
    | _,_ => .unknown
  | _ => .unknown

theorem slice_sound (f : Facts u choice M ρ) (checked : CheckedCall u.sig c)
    (key : c.key = "LIST.range") : CorrectResult M ρ c (slice u c) := by
  unfold slice
  split
  next cat e p d q n x t y args =>
    dsimp only
    split
    next b w _ _ =>
      split
      next yes =>
        obtain ⟨types,rfl,dom,ne,concat,da,db,ea,eb,ep,eq,write,hp,hq,zero,one⟩ := yes
        obtain ⟨dst,src,join⟩ := f.cross _ _ _ (named_sound concat) ne da db ea eb
        obtain ⟨i,ti,vi⟩ := f.basis.accepted hp
        obtain ⟨j,tj,vj⟩ := f.basis.accepted hq
        have left : Value M ρ (.app e [p]) (src.pack [i]) := fun z =>
          (vi.unary _ z).trans (src.elem _ (named_sound ep) i ti z)
        have right : Value M ρ (.app d [q]) (src.pack [j]) := fun z =>
          (vj.unary _ z).trans (src.elem _ (named_sound eq) j tj z)
        have typed : ∀ a ∈ [i,j], M.carrier item a := by simp [ti,tj]
        have both : Value M ρ (.app cat [.app e [p],.app d [q]]) (dst.pack [i,j]) :=
          fun z => (left.binary right _ z).trans (join [i] [j] typed z)
        have good := List.all_eq_true.mp checked.operands t (by rw [types]; simp)
        obtain ⟨r⟩ := f.basis.laws.scalar.ints _ good dom
        have first : Value M ρ (.dv t x) (r.encode 0) := (Scalar.Spells.int zero).denotes r ρ
        have last : Value M ρ (.dv t y) (r.encode 1) := (Scalar.Spells.int one).denotes r ρ
        intro z
        rw [args,ternary both first last,vi.unary,dst.elem _ (named_sound write) i ti]
        exact dst.range _ _ _ (named_for checked types rfl key) dom dom r r [i,j]
          0 1 typed (by decide) (by decide) (by change (0 : Int) + 1 ≤ 2; decide) z
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

/-- A parameterized concat can supply an empty list of its result sort
    when only the source sort has a unit. Check the actual instance. -/
structure Writer (sig : Signature) (a : KSort) where
  b : KSort
  cat : Head
  nil : Head
  concat : Named sig cat [b,b] a "LIST.concat"
  unit : Named sig nil [] b "LIST.unit"
  other : a ≠ b
  domain : domainName? sig b = some "LIST.List"
  elem : libraryElement sig .list b = true

def foreign? (sig : Signature) (a : KSort) : Option (Writer sig a) :=
  sig.declarations.attach.findSome? fun d => do
    let [b,_] ← some d.val.args | none
    let ts := d.val.params.map fun _ => b
    let cat : Head := ⟨d.val.name,ts⟩
    if ok : a ≠ b ∧ domainName? sig b = some "LIST.List" ∧ libraryElement sig .list b = true ∧
        hookName? d.val.attrs = some "LIST.concat" ∧ ts.all (sig.sortOK []) = true ∧
        Operation.mk cat [b,b] a = d.val.operation ts then
      let nil ← writer? sig .list b "unit" []
      if good : named sig nil [] b "LIST.unit" = true then
        return ⟨b,cat,nil,⟨d.val,⟨d.property,List.length_map _,ok.2.2.2.2.1,ok.2.2.2.2.2⟩,
          ok.2.2.2.1⟩,named_sound good,ok.1,ok.2.1,ok.2.2.1⟩
      else none
    else none

def Names (sig : Signature) (s n : KSort) (e h : Head) : Prop :=
  ∀ {M : Model} {ρ : Valuation M}, M.Sorted sig → EmptyArgument.Facts sig M →
    domainName? sig n = some integers.hook → Named sig e [item] s "LIST.element" →
    ∀ (_ri : Representation integers M n) (g : Graph sig M s), Value M ρ (.app h []) (g.pack [])

/-- A written equality can supply a name for the empty list even with no
    unit symbol. Require the range, element and name at the same sort. -/
def constant? (sig : Signature) (s n : KSort) (e : Head) : Option {h // Names sig s n e h} :=
  sig.axioms.attach.findSome? fun f => do
    let .cmp .eq _ _ (.app h []) (.app cut [.app _ [.var x],_,_]) ← some f.val.body | none
    let [r] ← some f.val.params | none
    let σ : SortEnv := fun _ => s
    if ok : f.val.body = .cmp .eq s (.var r) (.app h [])
          (.app cut [.app e [.var x],.dv n "1",.dv n "0"]) ∧
        factAxiom sig f.val = true ∧ sig.sortOK [] s = true ∧ sig.sortOK [] item = true ∧
        x.ty = item ∧ x.isSet = false ∧ sig.profile? h = some ([],s) ∧
        h.subst σ = h ∧ e.subst σ = e ∧ cut.subst σ = cut ∧ n.subst σ = n ∧
        named sig cut [s,n,n] s "LIST.range" = true then
      return ⟨h,by
        intro M ρ sorted facts dom elem ri g
        obtain ⟨body,active,good,it,ty,kind,_,sh,se,sc,sn,range⟩ := ok
        obtain ⟨z,hz⟩ := sorted.nonempty s good
        obtain ⟨η,hη⟩ := Exec.valuation_exists sorted σ z
        have tx : M.carrier item (η.elem x) := by
          have eq : x.ty.subst σ = item := by rw [ty]; rfl
          rw [← eq] at it ⊢
          exact (hη x it).1
        have ax := facts f.val f.property active (.var r) (by rw [body]; rfl)
          σ (fun _ _ => good) η hη z hz
        rw [body,Model.denote,Model.compareRegion] at ax
        intro y
        have eq := ax.2 y
        rw [Model.app_nullary,sh,Model.denote] at eq
        rw [Model.denotes,Model.app_nullary,Head.subst_id,eq]
        have one : ∀ v, M.token n "1" v ↔ ri.encode 1 = v := by
          intro v
          have h := (Scalar.Spells.printInt 1).denotes ri ρ v
          rwa [Model.denotes,Model.denote,KSort.subst_id] at h
        have zero : ∀ v, M.token n "0" v ↔ ri.encode 0 = v := by
          intro v
          have h := (Scalar.Spells.printInt 0).denotes ri ρ v
          rwa [Model.denotes,Model.denote,KSort.subst_id] at h
        have law := g.range _ _ _ (named_sound range) dom dom ri ri [η.elem x] 1 0
          (by simp [tx]) (by decide) (by decide) (by change (1 : Int) + 0 ≤ 1; decide) y
        simp [Model.denoteArgs,Model.denote,se,sc,sn,one,zero,kind,g.elem e elem _ tx,law]⟩
    else none

def make (u : Equality.Runtime) (c : Call) : Result :=
  match c.args,element? u.sig c.op.result with
  | [.dv n t,p],some e =>
    if c.op.args = [n,item] ∧ domainName? u.sig n = some integers.hook ∧ intToken? t = some 0 ∧
        domainName? u.sig c.op.result = some "LIST.List" ∧
        named u.sig e [item] c.op.result "LIST.element" = true ∧ u.accept item p = true ∧
        Rulings.Unwritten.unitless u.sig c.op.result = true then
      match constant? u.sig c.op.result n e with
      | some h => .singleton (.app h.val [])
      | none =>
        match foreign? u.sig c.op.result with
        | some w => .singleton (.app w.cat [.app w.nil [],.app w.nil []])
        | none => .singleton (.app c.op.head c.args)
    else .unknown
  | _,_ => .unknown

theorem make_sound (f : Facts u choice M ρ) (checked : CheckedCall u.sig c)
    (key : c.key = "LIST.make") : CorrectResult M ρ c (make u c) := by
  unfold make
  split
  next n t p e args mark =>
    split
    next ok =>
      obtain ⟨types,num,zero,dom,elem,hp,_⟩ := ok
      have good := List.all_eq_true.mp checked.operands n (by rw [types]; simp)
      obtain ⟨ri⟩ := f.basis.laws.scalar.ints _ good num
      obtain ⟨i,ti,vi⟩ := f.basis.accepted hp
      have count : Value M ρ (.dv n t) (ri.encode 0) := (Scalar.Spells.int zero).denotes ri ρ
      have whole (g : Graph u.sig M c.op.result) : Value M ρ (.app c.op.head c.args) (g.pack []) := by
        rw [args]
        exact fun z => (count.binary vi _ z).trans
          (g.make _ _ (named_for checked types rfl key) num ri 0 i (by decide) ti z)
      have known := named_sound elem
      obtain ⟨g⟩ := f.lists _ dom _ mark known
      split
      next h _ =>
        have val := h.property (ρ := ρ) f.basis.sorted f.written num known ri g
        exact ⟨fun z => (whole g z).trans (val z).symm,_,fun z => (whole g z).trans eq_comm⟩
      next =>
        split
        next w _ =>
          have active : libraryElement u.sig .list c.op.result = true := by
            rw [libraryElement,mark]; exact elem
          obtain ⟨dst,src,join⟩ := f.cross _ _ _ w.concat w.other dom w.domain active w.elem
          have unit : Value M ρ (.app w.nil []) (src.pack []) := by
            intro z
            rw [Model.denotes,Model.app_nullary,Head.subst_id]
            exact src.unit w.nil w.unit z
          exact ⟨fun z => (whole dst z).trans
            ((unit.binary unit _ z).trans (join [] [] (by simp) z)).symm,
            _,fun z => (whole dst z).trans eq_comm⟩
        next => exact ⟨fun _ => Iff.rfl,_,fun z => (whole g z).trans eq_comm⟩
    next => exact True.intro
  next => exact True.intro

def plugin (cache : Equality.Cache) : Plugin where
  spec := fun sig choice M => Equality.Laws cache sig choice M ∧ Cross sig M ∧
    Sequence.Observers.Laws sig M ∧ EmptyArgument.Facts sig M
  host := fun sig rs c =>
    if c.key = "LIST.make" then make ⟨sig,rs,cache⟩ c
    else if c.key = "LIST.range" then slice ⟨sig,rs,cache⟩ c
    else .unknown

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Equality.Laws cache sig choice M ∧ Cross sig M ∧
    Sequence.Observers.Laws sig M ∧ EmptyArgument.Facts sig M at spec
  have checked := CheckedCall.of_call spec.1.scalar.index ok
  have f : Facts ⟨sig,rs,cache⟩ choice M ρ :=
    ⟨⟨ext,spec.1,sorted,typed⟩,spec.2.1,spec.2.2.1,spec.2.2.2⟩
  simp only [plugin]
  split
  · exact make_sound f checked (by assumption)
  · split
    · exact slice_sound f checked (by assumption)
    · exact True.intro

end KoreLean.Builtin.Collections.ListView
