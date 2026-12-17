import KoreLean.Builtins.WordBytes.Graph

namespace KoreLean.Builtin.WordBytes

open Collections (Value named_for)
open MInt (Runtime Basis)

variable {u : Runtime} {c : Choice} {M : Model} {ρ : Valuation M} {call : Call}
  {s : KSort} {w : Nat}

def argument (u : Runtime) (w : Nat) (text : String) (use : Int → Result) : Result :=
  match MInt.parse? u.rs w text with
  | none => .unknown
  | some x =>
    match number u.rs x with
    | none => .unknown
    | some n => use n.val

theorem argument_correct (b : Basis u c M call) (g : MInt.Operations u.sig c M s w)
    {text : String} {use : Int → Result}
    (step : ∀ (x : BitVec w) n, Reading c x n → Value M ρ (.dv s text) (g.rep.encode x) →
      CorrectResult M ρ call (use n)) :
    CorrectResult M ρ call (argument u w text use) := by
  unfold argument
  cases parsed : MInt.parse? u.rs w text with
  | none => exact True.intro
  | some x =>
    dsimp only
    cases read : number u.rs x with
    | none => exact True.intro
    | some n =>
      exact step x n.val (n.property c b.selected) ((MInt.spells b.selected parsed).denotes g.rep ρ)

def output (s : KSort) : Option ByteArray → Result
  | none => .undefined
  | some bs => .value (.dv s (Bytes.encode bs))

theorem output_correct (rb : Representation Bytes.domain M call.op.result)
    (out : Option ByteArray)
    (graph : ∀ z, M.denotes ρ (.app call.op.head call.args) z ↔
      ∃ bs, out = some bs ∧ rb.encode bs = z) :
    CorrectResult M ρ call (output call.op.result out) := by
  cases out with
  | none =>
    rintro ⟨z,hz⟩
    obtain ⟨_,bad,_⟩ := (graph z).mp hz
    contradiction
  | some bs =>
    intro z
    refine (graph z).trans (Iff.trans ?_ (Bytes.written rb bs ρ z).symm)
    constructor
    · rintro ⟨a,eq,rel⟩
      rw [Option.some.inj eq]
      exact rel
    · exact fun h => ⟨bs,rfl,h⟩

/-- t473 names one direction at a single width. The reverse conversion
    and every other width have unnamed values under totality. -/
def convert (u : Runtime) (call : Call) : Result :=
  match call.args with
  | [.dv s t] =>
    if domainName? u.sig call.op.result = some Bytes.domain.hook then
      u.withWidth s fun n =>
        if n = 256 then
          match MInt.parse? u.rs n t with
          | none => .unknown
          | some x =>
            .value (.dv call.op.result (Bytes.encode (Octets.toBytes .big 32 (Int.ofNat x.toNat))))
        else .unknown
    else .unknown
  | _ => .unknown

theorem convert_correct (b : Basis u c M call) (laws : Laws u.sig c M)
    (key : call.key = "MINT.MInt2bytes") :
    CorrectResult M ρ call (convert u call) := by
  unfold convert
  split
  next s t args =>
    split
    next domain =>
      obtain ⟨rb⟩ := laws.bytes _ b.checked.output domain
      apply MInt.Runtime.withWidth_correct b
      intro w width g
      split
      next exactWidth =>
        cases test : MInt.parse? u.rs w t with
        | none => exact True.intro
        | some x =>
          have val : Value M ρ (.dv s t) (g.rep.encode x) :=
            (MInt.spells b.selected test).denotes g.rep ρ
          have rel := laws.convert s w width exactWidth _ _
            (named_for b.checked (b.checked.unary args) rfl key) domain g.rep rb x _
            (Octets.writes .big 32 (Int.ofNat x.toNat))
          intro z
          rw [args]
          exact (val.unary _ z).trans ((rel z).trans (Bytes.written rb _ ρ z).symm)
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.WordBytes
