import KoreLean.Builtins.Radix
import KoreLean.Builtins.Bytes
import KoreLean.Proofs.Sorting

/-! t30 (1) at an operand no literal names. A call is empty where its
    graph is empty at every element of that operand's sort. -/

namespace KoreLean.Builtin

namespace Vacant

open Collections (named_for)

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  bytes : Bytes.Laws sig M
  radix : Radix.Laws sig c M

/-- t177 at the empty sequence. -/
def noByte (sig : Signature) (key : String) (s : KSort) (t : String) : Bool :=
  key == "BYTES.get" && domainName? sig s == some Bytes.domain.hook &&
    (Bytes.decode t).any (·.size == 0)

/-- t466 (8) at a numeral without a digit. -/
def noDigit (sig : Signature) (key : String) (s : KSort) (t : String) : Bool :=
  key == "STRING.string2base" && domainName? sig s == some strings.hook &&
    (Radix.digits t.toList).isEmpty

def run (sig : Signature) (c : Call) : Result :=
  match c.args, c.op.args with
  | [.dv s t,q], [_,n] =>
    if c.op.args = [s,n] ∧ domainName? sig n = some integers.hook ∧
        domainName? sig c.op.result = some integers.hook ∧
        q.every (P1.nodeOK sig []) = true ∧
        (noByte sig c.key s t = true ∨ noDigit sig c.key s t = true) then .undefined
    else .unknown
  | _, _ => .unknown

variable {sig : Signature} {choice : Choice} {M : Model} {c : Call}

theorem run_sound (laws : Laws sig choice M) (sorted : M.Sorted sig) (ρ : Valuation M)
    (typed : ρ.Sorted sig KSort.var) (checked : CheckedCall sig c) :
    CorrectResult M ρ c (run sig c) := by
  unfold run
  split
  next s t q _ n args _ =>
    split
    next guards =>
      obtain ⟨types, index, out, nodes, test⟩ := guards
      have profile := checked.profile
      have valid := checked.operands
      rw [args, types] at profile
      rw [types] at valid
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at profile
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at valid
      obtain ⟨ri⟩ := laws.bytes.ints n valid.2 index
      obtain ⟨ro⟩ := laws.bytes.ints _ checked.output out
      rintro ⟨z, hz⟩
      rw [args, Model.denotes, Model.app_binary, Head.subst_id] at hz
      obtain ⟨u, v, hu, hv, rel⟩ := hz
      obtain ⟨i, rfl⟩ := (ri.carrier v).mp (sorted.of_every q n nodes profile.2 ρ typed v hv)
      rcases test with get | parse
      · simp only [noByte, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at get
        obtain ⟨⟨key, domain⟩, bs, decoded, size⟩ := get
        obtain ⟨rb⟩ := laws.bytes.byteValues s valid.1 domain
        rw [← ((Bytes.spells decoded).denotes rb ρ u).mp hu] at rel
        obtain ⟨decl, present, attr⟩ := checked.symbol
        rw [key] at attr
        obtain ⟨w, graph, _⟩ := (laws.bytes.get decl _ present attr out ro (bs,i,()) _
          (show Bytes.indexed.represents sig M c.op.args (bs,i,()) [rb.encode bs,ri.encode i] by
            rw [types]
            exact ⟨s,[n],rb,_,rfl,domain,rfl,n,[],ri,[],rfl,index,rfl,rfl,rfl⟩) z).mp rel
        obtain ⟨_, b, hit, _⟩ := graph
        have none : Bytes.contents bs = [] := List.eq_nil_of_length_eq_zero size
        rw [none] at hit
        contradiction
      · simp only [noDigit, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at parse
        obtain ⟨⟨key, domain⟩, bare⟩ := parse
        obtain ⟨rt⟩ := laws.radix.texts s valid.1 domain
        rw [← ((Scalar.Spells.text t).denotes rt ρ u).mp hu] at rel
        have graph : Radix.readRule.graph choice (t,i,()) none :=
          fun x => ⟨nofun, fun reads => absurd bare reads.2.1⟩
        obtain ⟨_, impossible, _⟩ := (laws.radix.stringBase _ _ _
          (named_for checked types rfl key) out ro (t,i,()) [rt.encode t,ri.encode i]
          ⟨s,[n],rt,_,rfl,domain,rfl,n,[],ri,[],rfl,index,rfl,rfl,rfl⟩ none graph z).mp rel
        contradiction
    next => exact True.intro
  next => exact True.intro

end Vacant

def vacantPlugin : Plugin := ⟨Vacant.Laws, fun sig _ => Vacant.run sig⟩

theorem vacantPlugin_sound : vacantPlugin.Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change Vacant.Laws sig choice M at laws
  exact Vacant.run_sound laws sorted ρ typed (CheckedCall.of_call laws.bytes.index ok)

end KoreLean.Builtin
