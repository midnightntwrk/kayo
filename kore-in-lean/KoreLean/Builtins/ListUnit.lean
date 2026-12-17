import KoreLean.Rulings.Unwritten
import KoreLean.Builtins.Equality.Singleton

namespace KoreLean.Builtin.ListUnit
open Collections (item Value)
open Rulings (WritesUnit ListLaw)

/-- Pick the least declared name with an applicable ground instance.
    Result parameters are forced by the target sort. Remaining parameters
    can use the already checked count sort. -/
def writer (sig : Signature) (s n : KSort) :
    Option { h : Head // WritesUnit sig s "LIST.unit" h } :=
  let units := sig.declarations.attach.filter fun d => Rulings.Unwritten.writesUnit s d.val
  (units.mergeSort (fun a b => a.val.name ≤ b.val.name)).findSome? fun decl =>
    let d : SymbolDecl := decl.val
    if mark : hasHook d.attrs "LIST.unit" = true then
      let ts := d.params.map fun p => if d.result = .var p then s else n
      let h : Head := ⟨d.name,ts⟩
      if ok : ts.all (sig.sortOK []) = true ∧ Operation.mk h [] s = d.operation ts then
        some ⟨h,d,⟨decl.property,List.length_map _,ok.1,ok.2⟩,List.contains_iff_mem.mp mark⟩
      else none
    else none

def run (u : Equality.Runtime) (c : Call) : Result :=
  match c.args with
  | [.dv n t,p] =>
    if c.key = "LIST.make" ∧ c.op.args = [n,item] ∧ intToken? t = some 0 ∧
        domainName? u.sig n = some integers.hook ∧
        domainName? u.sig c.op.result = some Collections.Kind.list.hook ∧
        Collections.libraryElement u.sig .list c.op.result = true ∧ u.accept item p = true then
      match writer u.sig c.op.result n with
      | some w => .singleton (.app w.val [])
      | none => .singleton (.app c.op.head c.args)
    else .unknown
  | _ => .unknown

theorem run_sound {u : Equality.Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
    (laws : ListLaw u.sig M) (b : Equality.Basis u choice M ρ) (checked : CheckedCall u.sig c) :
    CorrectResult M ρ c (run u c) := by
  unfold run
  split
  next n t p args =>
    split
    next ok =>
      obtain ⟨key,types,zero,number,list,mark,accepted⟩ := ok
      have sorted := checked.operands
      rw [types] at sorted
      obtain ⟨ri⟩ := b.laws.scalar.ints n (List.all_eq_true.mp sorted n (.head _)) number
      have count : Value M ρ (.dv n t) (ri.encode 0) := (Scalar.Spells.int zero).denotes ri ρ
      obtain ⟨a,member,value⟩ := b.accepted accepted
      obtain ⟨z,_,made,_,unit⟩ := laws _ list mark
      have whole : Value M ρ (.app c.op.head c.args) z := by
        rw [args]
        exact fun y => (count.binary value _ y).trans
          (made _ _ (Collections.named_for checked types rfl key) number ri a member y)
      split
      next w _ =>
        refine ⟨?_,z,fun y => (whole y).trans eq_comm⟩
        intro y
        refine (whole y).trans ?_
        rw [Model.denotes,Model.app_nullary,Head.subst_id]
        exact (unit _ w.property y).symm
      next => exact ⟨fun _ => Iff.rfl,z,fun y => (whole y).trans eq_comm⟩
    next => exact True.intro
  next => exact True.intro

/-- A consumer may discard the entire list. In particular a large count
    need never allocate a list, even in a library with no writers. -/
def size (u : Equality.Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s], [.app h [.dv n t,p]] =>
    match intToken? t with
    | some k =>
      if c.key = "LIST.size" ∧ Collections.named u.sig h [n,item] s "LIST.make" = true ∧
          u.sig.sortOK [] n = true ∧ domainName? u.sig n = some integers.hook ∧
          domainName? u.sig s = some Collections.Kind.list.hook ∧ Collections.libraryElement u.sig .list s = true ∧
          domainName? u.sig c.op.result = some integers.hook ∧
          0 ≤ k ∧ u.accept item p = true then
        .singleton (.dv c.op.result (toString k))
      else .unknown
    | none => .unknown
  | _, _ => .unknown

theorem size_sound {u : Equality.Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
    (laws : ListLaw u.sig M) (b : Equality.Basis u choice M ρ) (checked : CheckedCall u.sig c) :
    CorrectResult M ρ c (size u c) := by
  unfold size
  split
  next s h n t p types args =>
    split
    next k token =>
      split
      next ok =>
        obtain ⟨key,make,sorted,number,list,mark,out,nonneg,accepted⟩ := ok
        obtain ⟨ri⟩ := b.laws.scalar.ints n sorted number
        obtain ⟨ro⟩ := b.laws.scalar.ints _ checked.output out
        obtain ⟨a,member,value⟩ := b.accepted accepted
        obtain ⟨_,_,_,length,_⟩ := laws _ list mark
        obtain ⟨l,_,made,read⟩ := length _ _ (Collections.named_sound make) number ri k nonneg a member
        have count : Value M ρ (.dv n t) (ri.encode k) := (Scalar.Spells.int token).denotes ri ρ
        have inner : Value M ρ (.app h [.dv n t,p]) l :=
          fun y => (count.binary value _ y).trans (made y)
        have whole : Value M ρ (.app c.op.head c.args) (ro.encode k) := by
          rw [args]
          exact fun y => (inner.unary _ y).trans
            (read _ _ (Collections.named_for checked types rfl key) out ro y)
        have result := (Scalar.Spells.int (intToken?_repr k)).denotes ro ρ
        exact ⟨fun y => (whole y).trans (result y).symm,_,fun y => (whole y).trans eq_comm⟩
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def plugin (cache : Equality.Cache) : Plugin :=
  ⟨fun sig choice M => ListLaw sig M ∧ Equality.Laws cache sig choice M,
    fun sig rs c => if c.key == "LIST.make" then run ⟨sig,rs,cache⟩ c
      else if c.key == "LIST.size" then size ⟨sig,rs,cache⟩ c else .unknown⟩

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change ListLaw sig M ∧ Equality.Laws cache sig choice M at spec
  unfold plugin
  dsimp only
  split
  · exact run_sound spec.1 ⟨ext,spec.2,sorted,typed⟩ (CheckedCall.of_call spec.2.scalar.index ok)
  · split
    · exact size_sound spec.1 ⟨ext,spec.2,sorted,typed⟩ (CheckedCall.of_call spec.2.scalar.index ok)
    · exact True.intro

end KoreLean.Builtin.ListUnit
