import KoreLean.Builtins.WordBytes.Interface

namespace KoreLean.Builtin.WordBytes

open Collections (Value named_for)
open MInt (Runtime Basis)

variable {u : Runtime} {c : Choice} {M : Model} {ρ : Valuation M} {call : Call}

/-- A mathematical length that the result sort cannot represent
    under the selected reading is a silent point of a total function. -/
def length (u : Runtime) (call : Call) : Result :=
  match call.args with
  | [.dv s t] =>
    if domainName? u.sig s = some Bytes.domain.hook then
      match Bytes.decode t with
      | none => .unknown
      | some bs =>
        u.withWidth call.op.result fun w =>
          match number u.rs (BitVec.ofNat w bs.size) with
          | none => .unknown
          | some n =>
            if n.val = Int.ofNat bs.size then
              MInt.emit u.rs call.op.result (BitVec.ofNat w bs.size)
            else .unknown
    else .unknown
  | _ => .unknown

theorem length_correct (b : Basis u c M call) (laws : Laws u.sig c M)
    (key : call.key = "BYTES.lengthMInt") :
    CorrectResult M ρ call (length u call) := by
  unfold length
  split
  next s t args =>
    split
    next domain =>
      have types := b.checked.unary args
      have ok : u.sig.sortOK [] s = true :=
        List.all_eq_true.mp b.checked.operands _ (by rw [types]; simp)
      obtain ⟨rb⟩ := laws.bytes s ok domain
      cases decoded : Bytes.decode t with
      | none => exact True.intro
      | some bs =>
        have val : Value M ρ (.dv s t) (rb.encode bs) := (Bytes.spells decoded).denotes rb ρ
        apply MInt.Runtime.withWidth_correct b
        intro w width g
        cases reading : number u.rs (BitVec.ofNat w bs.size) with
        | none => exact True.intro
        | some n =>
          dsimp only
          split
          next eq =>
            have num := n.property c b.selected
            rw [eq] at num
            have rel := laws.length _ _ width _ _ (named_for b.checked types rfl key)
              domain g.rep rb bs _ num
            apply MInt.emit_sound b.selected g.rep
            intro z
            rw [args]
            exact (val.unary _ z).trans (rel z)
          next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def get (u : Runtime) (call : Call) : Result :=
  match call.args with
  | [.dv s t,.dv m v] =>
    if call.op.result = m ∧ domainName? u.sig s = some Bytes.domain.hook then
      match Bytes.decode t with
      | none => .unknown
      | some bs =>
        u.withWidth call.op.result fun w =>
        argument u w v fun i =>
          match Bytes.get bs i with
          | none => .undefined
          | some n =>
            if Int.ofNat (BitVec.ofNat w n.toNat).toNat = n then
              MInt.emit u.rs call.op.result (BitVec.ofNat w n.toNat)
            else .unknown
    else .unknown
  | _ => .unknown

theorem get_correct (b : Basis u c M call) (laws : Laws u.sig c M)
    (key : call.key = "BYTES.getMInt") :
    CorrectResult M ρ call (get u call) := by
  unfold get
  split
  next s t m v args =>
    split
    next guards =>
      obtain ⟨out,domain⟩ := guards
      subst m
      obtain ⟨types,ok,_⟩ := b.checked.binary args
      obtain ⟨rb⟩ := laws.bytes s ok domain
      cases decoded : Bytes.decode t with
      | none => exact True.intro
      | some bs =>
        have val : Value M ρ (.dv s t) (rb.encode bs) := (Bytes.spells decoded).denotes rb ρ
        apply MInt.Runtime.withWidth_correct b
        intro w width g
        apply argument_correct b g
        intro x i num index
        have named := named_for b.checked types rfl key
        cases found : Bytes.get bs i with
        | none =>
          have absent : ∀ n, ¬ Bytes.getGraph bs i n := by
            intro n hit
            have impossible := (Bytes.get_iff _ _ _).mpr hit
            rw [found] at impossible
            contradiction
          rintro ⟨z,hz⟩
          rw [args] at hz
          exact laws.missing _ _ width _ _ named domain g.rep rb bs x i num absent z
            ((val.binary index _ z).mp hz)
        | some n =>
          dsimp only
          split
          next eq =>
            have readByte : Bytes.getGraph bs i (Int.ofNat (BitVec.ofNat w n.toNat).toNat) := by
              rw [eq]
              exact (Bytes.get_iff _ _ _).mp found
            have rel := laws.get _ _ width _ _ named domain g.rep rb bs x i num _ readByte
            apply MInt.emit_sound b.selected g.rep
            intro z
            rw [args]
            exact (val.binary index _ z).trans (rel z)
          next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.WordBytes
