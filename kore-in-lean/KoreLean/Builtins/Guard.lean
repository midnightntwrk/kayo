import KoreLean.Builtins.Commuted
import KoreLean.Builtins.Equality.Operations

/-! A discarded argument must still have a value. Keep this as a ceil
    even for a token whose spelling has no stipulated interpretation. -/
namespace KoreLean.Builtin.Guard

open Collections (Value named_for)

def guarded (s : KSort) (p : Pat) (t : KSort) (q : Pat) : Pat :=
  .bin .conj s p (.test .ceil t s q)

variable {M : Model} {ρ : Valuation M} {s t : KSort} {p q : Pat}

theorem guarded_iff (tx : Included (M.denotes ρ p) (M.carrier s)) (z : M.Val) :
    M.denotes ρ (guarded s p t q) z ↔ M.denotes ρ p z ∧ Inhabits (M.denotes ρ q) := by
  rw [guarded,Model.denotes,Model.denote,Model.binary]
  change M.denotes ρ p z ∧ M.denotes ρ (.test .ceil t s q) z ↔ _
  rw [show M.denotes ρ (.test .ceil t s q) z ↔ M.carrier s z ∧ Inhabits (M.denotes ρ q) by
    rw [Model.denotes,Model.denote,Model.testRegion,KSort.subst_id]; exact Iff.rfl]
  exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,tx _ a,b⟩⟩

def mul : BinarySpec integers integers integers := ⟨"INT.mul",fun x y z => z = x * y⟩

def zero (sig : Signature) (c : Call) : Result :=
  match c.args with
  | [.dv s x,.dv t y] =>
    if c.key = mul.key ∧ s = t ∧ domainName? sig s = some integers.hook ∧
        domainName? sig c.op.result = some integers.hook ∧ intToken? y = some 0 then
      .value (guarded c.op.result (.dv c.op.result "0") s (.dv s x))
    else .unknown
  | _ => .unknown

theorem zero_sound {sig : Signature} {c : Call} (laws : ScalarLaws sig M)
    (sorted : M.Sorted sig) (checked : CheckedCall sig c) : CorrectResult M ρ c (zero sig c) := by
  unfold zero
  split
  next s x t y args =>
    split
    next ok =>
      obtain ⟨key,rfl,dom,out,token⟩ := ok
      obtain ⟨types,good,_⟩ := checked.binary args
      obtain ⟨ri⟩ := laws.ints s good dom
      obtain ⟨ro⟩ := laws.ints _ checked.output out
      obtain ⟨d,m,hk⟩ := checked.symbol
      rw [key] at hk
      have law := laws.arithmetic mul (.tail _ (.tail _ (.head _))) d _ m hk s s types dom dom out ri ri ro
      have right : Value M ρ (.dv s y) (ri.encode 0) := (Scalar.Spells.int token).denotes ri ρ
      have result : Value M ρ (.dv c.op.result "0") (ro.encode 0) :=
        (Scalar.Spells.printInt 0).denotes ro ρ
      have input : Included (M.denotes ρ (.dv s x)) (M.carrier s) := by
        rw [Model.denotes,Model.denote,KSort.subst_id]
        exact sorted.tokens s x good
      have output : Included (M.denotes ρ (.dv c.op.result "0")) (M.carrier c.op.result) := by
        rw [Model.denotes,Model.denote,KSort.subst_id]
        exact sorted.tokens _ _ checked.output
      intro z
      rw [args,Commuted.binary_iff,guarded_iff output,result]
      constructor
      · rintro ⟨a,b,ha,hb,rel⟩
        obtain ⟨n,rfl⟩ := (ri.carrier a).mp (input a ha)
        rw [← (right b).mp hb] at rel
        obtain ⟨v,graph,rfl⟩ := (law n 0 z).mp rel
        have e : (v : Int) = 0 := graph.trans (Int.mul_zero n)
        exact ⟨e ▸ rfl,_,ha⟩
      · rintro ⟨rfl,a,ha⟩
        obtain ⟨n,rfl⟩ := (ri.carrier a).mp (input a ha)
        exact ⟨_,_,ha,(right _).mpr rfl,(law n 0 _).mpr ⟨0,(Int.mul_zero n).symm,rfl⟩⟩
    next => exact True.intro
  next => exact True.intro

variable {u : Equality.Runtime} {choice : Choice}

def requirement (u : Equality.Runtime) : Pat → Option (KSort × Pat)
  | .dv a t => some (a,.dv a t)
  | .app h [p,q] =>
    if u.cache.one h && p == q then
      match p with
      | .dv a t => some (a,.dv a t)
      | _ => none
    else none
  | _ => none

theorem required (b : Equality.Basis u choice M ρ) (typed : p.every (P1.nodeOK u.sig []) = true)
    (test : requirement u p = some (t,q)) : Inhabits (M.denotes ρ p) ↔ Inhabits (M.denotes ρ q) := by
  unfold requirement at test
  split at test
  next =>
    cases test
    exact Iff.rfl
  next h a d =>
    split at test
    next ok =>
      obtain ⟨one,eq⟩ := Bool.and_eq_true_iff.mp ok
      obtain rfl := eq_of_beq eq
      split at test
      next sa text =>
        cases test
        obtain ⟨ts,s,profile,args,kids⟩ := Exec.Context.app_profile typed
        constructor
        · rintro ⟨z,hz⟩
          rw [Model.denotes,Model.app_binary] at hz
          obtain ⟨x,_,v,_⟩ := hz
          exact ⟨x,v⟩
        · rintro ⟨x,v⟩
          have den : M.denoteArgs KSort.var ρ [.dv t text,.dv t text] [x,x] :=
            ⟨x,[x],rfl,v,x,[],rfl,v,rfl⟩
          have tuple := b.sorted.args_of_every _ _ kids args _ b.typed _ den
          obtain ⟨z,hz,_⟩ := M.functional_unique (b.laws.heads.1 _ profile one) tuple
          refine ⟨z,?_⟩
          rw [Model.denotes,Model.denote,Head.subst_id]
          exact ⟨_,den,hz⟩
      next => contradiction
    next => contradiction
  next => contradiction

def branch (u : Equality.Runtime) (c : Call) : Result :=
  match c.args with
  | [.dv t text,p,q] =>
    if c.op.args = [t,c.op.result,c.op.result] ∧ domainName? u.sig t = some booleans.hook ∧
        p.every (P1.nodeOK u.sig []) = true ∧ q.every (P1.nodeOK u.sig []) = true then
      match Scalar.bool? text with
      | some a =>
        match requirement u (if a then q else p) with
        | some (s,m) => .value (guarded c.op.result (if a then p else q) s m)
        | none => .unknown
      | none => .unknown
    else .unknown
  | _ => .unknown

theorem branch_sound {c : Call} (b : Equality.Basis u choice M ρ) (laws : Equality.Operations u.sig M)
    (checked : CheckedCall u.sig c) (key : c.key = "KEQUAL.ite") :
    CorrectResult M ρ c (branch u c) := by
  unfold branch
  split
  next t text p q args =>
    split
    next ok =>
      obtain ⟨types,dom,lp,lq⟩ := ok
      have prof := checked.profile
      rw [args,types] at prof
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at prof
      have hp := b.sorted.of_every _ _ lp prof.2.1 ρ b.typed
      have hq := b.sorted.of_every _ _ lq prof.2.2 ρ b.typed
      split
      next a token =>
        split
        next s m found =>
          have good := List.all_eq_true.mp checked.operands t (by rw [types]; simp)
          obtain ⟨r⟩ := b.laws.scalar.bools _ good dom
          have test : Value M ρ (.dv t text) (r.encode a) := (Scalar.Spells.bool token).denotes r ρ
          have law := laws.branch _ _ _ (named_for checked types rfl key) dom r a
          have keep : Included (M.denotes ρ (if a then p else q)) (M.carrier c.op.result) := by
            split <;> assumption
          have kids : (if a then q else p).every (P1.nodeOK u.sig []) = true := by
            split <;> assumption
          intro z
          rw [args,guarded_iff keep,← required b kids found]
          exact Equality.conditional test hp hq law z
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

/-- A held call in a start can stand as written. Expose the strictness
    condition for calls written in rule results, where it participates in
    the image and must be available to the cardinality check. -/
def writtenResult (sig : Signature) (c : Call) : Bool :=
  sig.axioms.any fun f => match f.body with
    | .bin .rewrites _ _ rhs => !rhs.every fun p => p != .app c.op.head c.args
    | _ => false

def plugin (cache : Equality.Cache) : Plugin where
  spec := fun sig choice M => Equality.Laws cache sig choice M ∧ Equality.Operations sig M
  host := fun sig rs c => if c.key = "KEQUAL.ite" ∧ writtenResult sig c = true then branch ⟨sig,rs,cache⟩ c else zero sig c

theorem plugin_sound (cache : Equality.Cache) : (plugin cache).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Equality.Laws cache sig choice M ∧ Equality.Operations sig M at spec
  have checked := CheckedCall.of_call spec.1.scalar.index ok
  simp only [plugin]
  split
  next ok => exact branch_sound ⟨ext,spec.1,sorted,typed⟩ spec.2 checked ok.1
  · exact zero_sound spec.1.scalar sorted checked

end KoreLean.Builtin.Guard
