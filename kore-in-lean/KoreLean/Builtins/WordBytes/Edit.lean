import KoreLean.Builtins.WordBytes.Interface

namespace KoreLean.Builtin.WordBytes

open Collections (Value named_for)
open MInt (Runtime Basis)
open RangeMap.Runtime (ternary)

variable {u : Runtime} {c : Choice} {M : Model} {ρ : Valuation M} {call : Call}

def edit (op : Edit) (u : Runtime) (call : Call) : Result :=
  match call.args with
  | [.dv s t,.dv m p,.dv n q] =>
    if s = call.op.result ∧ m = n ∧ call.op.args = [s,m,m] ∧
        domainName? u.sig s = some Bytes.domain.hook then
      match Bytes.decode t with
      | none => .unknown
      | some bs =>
        u.withWidth m fun w =>
        argument u w p fun i =>
        argument u w q fun j =>
          match Edit.calculate u.rs bs i j op with
          | none => .unknown
          | some result => output call.op.result result.val
    else .unknown
  | _ => .unknown

theorem edit_correct (op : Edit) (b : Basis u c M call) (laws : Laws u.sig c M)
    (key : call.key = op.key) : CorrectResult M ρ call (edit op u call) := by
  unfold edit
  split
  next s t m p n q args =>
    split
    next guards =>
      obtain ⟨out,same,types,domain⟩ := guards
      subst s
      subst n
      obtain ⟨rb⟩ := laws.bytes _ b.checked.output domain
      cases decoded : Bytes.decode t with
      | none => exact True.intro
      | some bs =>
        have val : Value M ρ (.dv call.op.result t) (rb.encode bs) :=
          (Bytes.spells decoded).denotes rb ρ
        apply MInt.Runtime.withWidth_correct b
        intro w width g
        apply argument_correct b g
        intro x i first vx
        apply argument_correct b g
        intro y j second vy
        cases computed : Edit.calculate u.rs bs i j op with
        | none => exact True.intro
        | some result =>
          have rel := laws.edit op _ _ width _ _ (named_for b.checked types rfl key)
            domain g.rep rb bs x y i j first second result.val (result.property c b.selected)
          apply output_correct rb
          intro z
          rw [args]
          exact (ternary val vx vy _ z).trans (rel z)
    next => exact True.intro
  next => exact True.intro

def replace (u : Runtime) (call : Call) : Result :=
  match call.args with
  | [.dv s t,.dv m p,.dv n q] =>
    if s = call.op.result ∧ s = n ∧ call.op.args = [s,m,s] ∧
        domainName? u.sig s = some Bytes.domain.hook then
      match Bytes.decode t, Bytes.decode q with
      | some bs, some src =>
        u.withWidth m fun w =>
        argument u w p fun i =>
          match Octets.replaceAnswer u.rs (bs,i,src,()) with
          | none => .unknown
          | some result => output call.op.result result.val
      | _, _ => .unknown
    else .unknown
  | _ => .unknown

theorem replace_correct (b : Basis u c M call) (laws : Laws u.sig c M)
    (key : call.key = "BYTES.replaceAtMInt") :
    CorrectResult M ρ call (replace u call) := by
  unfold replace
  split
  next s t m p n q args =>
    split
    next guards =>
      obtain ⟨out,same,types,domain⟩ := guards
      subst n
      subst s
      obtain ⟨rb⟩ := laws.bytes _ b.checked.output domain
      split
      next bs src decoded source =>
        have val : Value M ρ (.dv call.op.result t) (rb.encode bs) :=
          (Bytes.spells decoded).denotes rb ρ
        have vs : Value M ρ (.dv call.op.result q) (rb.encode src) :=
          (Bytes.spells source).denotes rb ρ
        apply MInt.Runtime.withWidth_correct b
        intro w width g
        apply argument_correct b g
        intro x i num vx
        cases computed : Octets.replaceAnswer u.rs (bs,i,src,()) with
        | none => exact True.intro
        | some result =>
          have rel := laws.replace _ _ width _ _ (named_for b.checked types rfl key)
            domain g.rep rb bs src x i num result.val (result.property c b.selected)
          apply output_correct rb
          intro z
          rw [args]
          exact (ternary val vx vs _ z).trans (rel z)
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.WordBytes
