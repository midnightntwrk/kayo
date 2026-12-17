import KoreLean.Builtins.EmptyArgument
import KoreLean.Builtins.Commuted

namespace KoreLean.Builtin.IntegerName

open Collections (Value Named named named_sound named_for)

structure Facts (sig : Signature) (M : Model) : Prop where
  scalar : ScalarLaws sig M
  written : EmptyArgument.Facts sig M
  units : Units.Holds sig M

variable {sig : Signature} {M : Model} {s : KSort} {h : Head} {ρ : Valuation M}

def add : BinarySpec integers integers integers := ⟨"INT.add",fun x y z => z = x + y⟩

theorem sum (laws : ScalarLaws sig M) (dom : domainName? sig s = some integers.hook)
    (op : Named sig h [s,s] s add.key) (ri : Representation integers M s) (a b : Int) (z : M.Val) :
    M.rel h [ri.encode a,ri.encode b] z ↔ ri.encode (a + b) = z := by
  obtain ⟨d,mem,key⟩ := op
  have law := laws.arithmetic add (.head _) d _ mem key s s rfl dom dom dom ri ri ri
  exact ⟨fun r => by
    obtain ⟨n,eq,rfl⟩ := (law a b z).mp r
    exact congrArg ri.encode eq.symm, fun eq => (law a b z).mpr ⟨_,rfl,eq⟩⟩

def Names (sig : Signature) (s : KSort) (h : Head) (n : Int) : Prop :=
  ∀ {M : Model} {ρ : Valuation M}, Facts sig M → M.Sorted sig → sig.sortOK [] s = true →
    domainName? sig s = some integers.hook → ∀ ri : Representation integers M s,
      Value M ρ (.app h []) (ri.encode n)

/-- Transport an integer spelling through a retained literal equality.
    Both orientations are admissible. -/
def literal? (sig : Signature) (s : KSort) (h : Head) : Option {n // Names sig s h n} :=
  sig.axioms.attach.findSome? fun f => do
    let .cmp .eq _ (.var r) a b ← some f.val.body | none
    let .dv _ t ← some (if a == .app h [] then b else a) | none
    let n ← (intToken? t).attach
    let σ : SortEnv := fun _ => s
    if ok : factAxiom sig f.val = true ∧ s.subst σ = s ∧ h.subst σ = h ∧
        (f.val.body = .cmp .eq s (.var r) (.dv s t) (.app h []) ∨
         f.val.body = .cmp .eq s (.var r) (.app h []) (.dv s t)) then
      return ⟨n.val,by
        intro M ρ facts sorted good _ ri z
        obtain ⟨active,ss,sh,eq⟩ := ok
        obtain ⟨u,hu⟩ := sorted.nonempty s good
        obtain ⟨η,hη⟩ := Exec.valuation_exists sorted σ u
        have sat := facts.written _ f.property active (.var r)
          (by rcases eq with e|e <;> rw [e] <;> rfl) σ (fun _ _ => good) η hη u hu
        have val := (Scalar.Spells.int n.property).denotes ri ρ z
        rw [Model.denotes,Model.denote,KSort.subst_id] at val
        rw [Model.denotes,Model.app_nullary,Head.subst_id]
        rcases eq with e|e <;> rw [e,Model.denote,Model.compareRegion] at sat <;>
          have same := sat.2 z <;> rw [Model.app_nullary,Model.denote,ss,sh] at same
        · exact same.symm.trans val
        · exact same.trans val⟩
    else none

/-- The left identity equation at zero identifies the unit of every
    same-sort additive hook, even under a different symbol name. -/
def unit? (sig : Signature) (s : KSort) (h : Head) : Option {n // Names sig s h n} :=
  (Units.laws sig).attach.findSome? fun f => do
    let .cmp .eq _ (.var r) (.app g [_,.var x]) _ ← some f.val.body | none
    let σ : SortEnv := fun _ => s
    if ok : f.val.body = .cmp .eq s (.var r) (.app g [.app h [],.var x]) (.var x) ∧
        x.ty = s ∧ x.isSet = false ∧ P1.patternOK sig f.val.params f.val.body = true ∧
        s.subst σ = s ∧ h.subst σ = h ∧ g.subst σ = g ∧ named sig g [s,s] s add.key = true ∧
        sig.profile? h = some ([],s) ∧ h.sorts.all (sig.sortOK []) = true then
      return ⟨0,by
        intro M ρ facts sorted good dom ri z
        obtain ⟨eq,ty,kind,active,ss,sh,sg,op,profile,ground⟩ := ok
        have zero := (ri.carrier _).mpr ⟨0,rfl⟩
        obtain ⟨η,hη⟩ := Exec.valuation_exists sorted σ (ri.encode 0)
        have typed := hη.put (x := x) (v := ri.encode 0) (by rw [ty,ss]; exact zero)
        have sat := facts.units _ f.property active (.var r) (by rw [eq]; rfl)
          σ (fun _ _ => good) _ typed (ri.encode 0) zero
        rw [eq,Model.denote,Model.compareRegion] at sat
        have same := sat.2 z
        rw [Model.app_binary,sg] at same
        have left : ∀ y, M.denote σ (η.put x (ri.encode 0)) (.app h []) y ↔ M.rel h [] y :=
          fun y => by rw [Model.app_nullary,sh]
        have right : ∀ y, M.denote σ (η.put x (ri.encode 0)) (.var x) y ↔ y = ri.encode 0 :=
          fun y => by rw [Model.elem_iff kind]; simp [Valuation.put]
        have identity (y : M.Val) (hy : M.rel h [] y) : M.rel g [y,ri.encode 0] z ↔ y = z := by
          obtain ⟨i,rfl⟩ := (ri.carrier y).mp (sorted.symbols _ _ _ profile ground [] trivial y hy)
          rw [sum facts.scalar dom (named_sound op) ri i 0,Int.add_zero]
        rw [Model.denotes,Model.app_nullary,Head.subst_id]
        rw [right] at same
        constructor
        · intro rel
          exact ((same.mp ⟨z,_,(left z).mpr rel,(right _).mpr rfl,(identity z rel).mpr rfl⟩)).symm
        · intro e
          obtain ⟨y,v,hy,hv,r⟩ := same.mpr e.symm
          rw [(right v).mp hv] at r
          have rel := (left y).mp hy
          exact (identity y rel).mp r ▸ rel⟩
    else none

def run (sig : Signature) (c : Call) : Result :=
  match c.args with
  | [.app k [],.dv a t] =>
    if c.key = add.key ∧ c.op.args = [a,a] ∧ c.op.result = a ∧ domainName? sig a = some integers.hook then
      match literal? sig a k <|> unit? sig a k, intToken? t with
      | some n, some m => .value (.dv a (toString (n.val + m)))
      | _,_ => .unknown
    else .unknown
  | _ => .unknown

def plugin : Plugin := ⟨fun sig _ => Facts sig,fun sig _ => run sig⟩

theorem plugin_sound : plugin.Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Facts sig M at spec
  have checked := CheckedCall.of_call spec.scalar.index ok
  change CorrectResult M ρ c (run sig c)
  unfold run
  split
  next k a t args =>
    split
    next yes =>
      obtain ⟨key,types,out,dom⟩ := yes
      have good : sig.sortOK [] a = true := out ▸ checked.output
      obtain ⟨ri⟩ := spec.scalar.ints _ good dom
      split
      next n m _ token =>
        have left := n.property (ρ := ρ) spec sorted good dom ri
        have right := (Scalar.Spells.int token).denotes ri ρ
        intro z
        rw [args,left.binary right,sum spec.scalar dom (named_for checked types out key) ri]
        exact ((Scalar.Spells.printInt (n.val + m)).denotes ri ρ z).symm
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.IntegerName
