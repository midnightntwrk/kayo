import KoreLean.Builtins.Octets.Constants

namespace KoreLean.Builtin.Octets

open Collections (Named Value named_for)
open RangeMap.Runtime (ternary)

/-- The values for the two library sorts come from the nullary symbols.
    This keeps the model free to choose its own representation for them. -/
def Nullary (M : Model) (k : Head) (x : M.Val) : Prop :=
  ∀ z, M.rel k [] z ↔ x = z

theorem Nullary.value {M : Model} {k : Head} {x : M.Val}
    (hx : Nullary M k x) (ρ : Valuation M) : Value M ρ (.app k []) x := by
  intro z
  rw [Model.denotes,Model.app_nullary,Head.subst_id]
  exact hx z

def emptyRead : Point := ⟨"bytes-to-int-empty","kk:t445-bytes2int-empty"⟩

structure WordLaws (sig : Signature) (c : Choice) (M : Model) : Prop where
  index : HookIndex sig
  bytes : Interprets Bytes.domain sig M
  ints : Interprets integers sig M
  put : ∀ h i j e out, Named sig h [i,j,e] out "BYTES.int2bytes" →
    domainName? sig out = some Bytes.domain.hook →
    domainName? sig i = some integers.hook → domainName? sig j = some integers.hook →
    ∀ (ri : Representation integers M i) (rj : Representation integers M j)
      (rb : Representation Bytes.domain M out) (n x : Int), 0 ≤ n →
    ∀ k os, Treated sig c e k Order.label [.little,.big] os →
    ∃ d, Nullary M k d ∧ ∃ o ∈ os, ∀ bs, Writes o n.toNat x bs →
      ∀ z, M.rel h [ri.encode n,rj.encode x,d] z ↔ rb.encode bs = z
  read : ∀ h b e g out, Named sig h [b,e,g] out "BYTES.bytes2int" →
    domainName? sig out = some integers.hook → domainName? sig b = some Bytes.domain.hook →
    ∀ (rb : Representation Bytes.domain M b) (ri : Representation integers M out) (bs : ByteArray),
    (0 < bs.size ∨ c emptyRead.key = "zero") →
    ∀ k l os vs, Treated sig c e k Order.label [.little,.big] os →
    Treated sig c g l Sign.label [.signed,.unsigned] vs →
    ∃ d e, Nullary M k d ∧ Nullary M l e ∧ ∃ o ∈ os, ∃ v ∈ vs,
      ∀ z, M.rel h [rb.encode bs,d,e] z ↔ ri.encode (toInt o v bs) = z

/-- Bound recursion and allocation, leaving the denotation unbounded. -/
def byteLimit : Nat := 65536

def put : Host := fun sig rs c =>
  match c.args, c.op.args with
  | [.dv i t,.dv j u,.app k []], [_,_,e] =>
    if c.op.args = [i,j,e] ∧ domainName? sig c.op.result = some Bytes.domain.hook ∧
        domainName? sig i = some integers.hook ∧ domainName? sig j = some integers.hook then
      match intToken? t, intToken? u, orders? sig rs e k with
      | some n, some x, some (o :: os) =>
        if 0 ≤ n ∧ n.toNat ≤ byteLimit ∧ ∀ o' ∈ os, toBytes o' n.toNat x = toBytes o n.toNat x then
          .value (.dv c.op.result (Bytes.encode (toBytes o n.toNat x)))
        else .unknown
      | _, _, _ => .unknown
    else .unknown
  | _, _ => .unknown

def read : Host := fun sig rs c =>
  match c.args, c.op.args with
  | [.dv b t,.app k [],.app l []], [_,e,g] =>
    if c.op.args = [b,e,g] ∧ domainName? sig c.op.result = some integers.hook ∧
        domainName? sig b = some Bytes.domain.hook then
      match Bytes.decode t, orders? sig rs e k, signs? sig rs g l with
      | some bs, some (o :: os), some (v :: vs) =>
        if bs.size ≤ byteLimit ∧ (0 < bs.size ∨ (emptyRead.key,"zero") ∈ rs) ∧
            ∀ o' ∈ o :: os, ∀ v' ∈ v :: vs, toInt o' v' bs = toInt o v bs then
          .value (.dv c.op.result (toString (toInt o v bs)))
        else .unknown
      | _, _, _ => .unknown
    else .unknown
  | _, _ => .unknown

variable {sig : Signature} {rs : Readings} {c : Choice} {M : Model} {call : Call}

theorem put_correct (ext : ExtendsReadings c rs) (laws : WordLaws sig c M)
    (checked : CheckedCall sig call) (key : call.key = "BYTES.int2bytes") (ρ : Valuation M) :
    CorrectResult M ρ call (put sig rs call) := by
  unfold put
  split
  next i t j u k _ _ e args _ =>
    split
    next guards =>
      obtain ⟨types,out,left,right⟩ := guards
      have valid := checked.operands
      rw [types] at valid
      obtain ⟨ri⟩ := laws.ints i (Bool.and_eq_true_iff.mp valid).1 left
      obtain ⟨rj⟩ := laws.ints j (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp valid).2).1 right
      obtain ⟨rb⟩ := laws.bytes _ checked.output out
      split
      next n x o os hn hx ho =>
        split
        next allowed =>
          obtain ⟨d,nullary,o',mem,rel⟩ := laws.put _ i j e _ (named_for checked types rfl key)
            out left right ri rj rb n x allowed.1 k _ (orders_sound ext ho)
          have same : toBytes o' n.toNat x = toBytes o n.toNat x := by
            rcases List.mem_cons.mp mem with h | h
            · rw [h]
            · exact allowed.2.2 o' h
          intro z
          rw [args]
          exact (ternary ((Scalar.Spells.int hn).denotes ri ρ)
            ((Scalar.Spells.int hx).denotes rj ρ) (nullary.value ρ) _ z).trans
              ((same ▸ rel _ (writes o' n.toNat x) z).trans (Bytes.written rb _ ρ z).symm)
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

theorem read_correct (ext : ExtendsReadings c rs) (laws : WordLaws sig c M)
    (checked : CheckedCall sig call) (key : call.key = "BYTES.bytes2int") (ρ : Valuation M) :
    CorrectResult M ρ call (read sig rs call) := by
  unfold read
  split
  next b t k l _ e g args _ =>
    split
    next guards =>
      obtain ⟨types,out,src⟩ := guards
      have valid := checked.operands
      rw [types] at valid
      obtain ⟨rb⟩ := laws.bytes b (Bool.and_eq_true_iff.mp valid).1 src
      obtain ⟨ri⟩ := laws.ints _ checked.output out
      split
      next bs o os v vs hbs ho hv =>
        split
        next allowed =>
          have supported := allowed.2.1.imp_right (fun selected => ext _ _ selected)
          obtain ⟨d,d',order,sign,o',om,v',vm,rel⟩ := laws.read _ b e g _
            (named_for checked types rfl key) out src rb ri bs supported k l _ _
            (orders_sound ext ho) (signs_sound ext hv)
          have same := allowed.2.2 o' om v' vm
          intro z
          rw [args]
          exact (ternary ((Bytes.spells hbs).denotes rb ρ)
            (order.value ρ) (sign.value ρ) _ z).trans
              ((same ▸ rel z).trans ((Scalar.Spells.printInt _).denotes ri ρ z).symm)
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next => exact True.intro

def wordHost : Host := fun sig rs call =>
  if call.key = "BYTES.int2bytes" then put sig rs call
  else if call.key = "BYTES.bytes2int" then read sig rs call
  else .unknown

def wordsPlugin : Plugin := ⟨WordLaws, wordHost⟩

theorem wordsPlugin_sound : wordsPlugin.Sound := by
  intro sig rs c ext M sorted laws h ps call ok ρ typed
  have checked := CheckedCall.of_call (show WordLaws sig c M from laws).index ok
  change CorrectResult M ρ call (wordHost sig rs call)
  unfold wordHost
  split
  · exact put_correct ext laws checked (by assumption) ρ
  · split
    · exact read_correct ext laws checked (by assumption) ρ
    · exact True.intro

end KoreLean.Builtin.Octets
