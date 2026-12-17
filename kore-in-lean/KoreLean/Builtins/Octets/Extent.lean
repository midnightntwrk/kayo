import KoreLean.Builtins.Octets
import KoreLean.Builtins.Float

/-! t180 (1)-(2), t181 and t720 (3). A byte sequence past the host's
    allowance is held. Its length is read from the arguments of the
    operations that build it. -/

namespace KoreLean.Builtin.Octets.Extent

open Collections (Value named_for)
open RangeMap.Runtime (ternary)
open Bytes (contents)

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  bytes : Bytes.Laws sig M
  words : WordLaws sig c M
  edits : Octets.Laws sig c M

def side? (key : String) : Option Side :=
  [Side.left,.right].find? fun side => key == side.key

def concat? (c : Call) (ns : List (Option Nat)) : Option Nat :=
  match c.args, ns with
  | [_,_], [some a,some b] => if c.key = "BYTES.concat" then some (a + b) else none
  | _, _ => none

def put? (sig : Signature) (rs : Readings) (c : Call) : Option Nat :=
  match c.args, c.op.args with
  | [.dv i t,.dv j u,.app k []], [_,_,e] =>
    if c.key = "BYTES.int2bytes" ∧ c.op.args = [i,j,e] ∧
        domainName? sig i = some integers.hook ∧ domainName? sig j = some integers.hook then
      match intToken? t, intToken? u, orders? sig rs e k with
      | some n, some _, some (_ :: _) => if 0 ≤ n then some n.toNat else none
      | _, _, _ => none
    else none
  | _, _ => none

def pad? (sig : Signature) (rs : Readings) (c : Call) (ns : List (Option Nat)) : Option Nat :=
  match c.args, ns, c.op.args with
  | [_,.dv i t,.dv j u], [some a,_,_], [b,_,_] =>
    match side? c.key, intToken? t, intToken? u with
    | some _, some n, some v =>
      if c.op.args = [b,i,j] ∧ domainName? sig i = some integers.hook ∧
          domainName? sig j = some integers.hook ∧ (0 ≤ n ∧ 0 ≤ v ∧ v < 256) ∧
          (padLength.key,"fewest") ∈ rs then
        some (a + (n.toNat - a))
      else none
    | _, _, _ => none
  | _, _, _ => none

/-- The length of the value of an application, from those of its operands. -/
def measure (sig : Signature) (rs : Readings) (h : Head) (ps : List Pat)
    (ns : List (Option Nat)) : Option Nat :=
  match call? sig h ps with
  | none => none
  | some c =>
    if domainName? sig c.op.result = some Bytes.domain.hook then
      match concat? c ns with
      | some n => some n
      | none =>
        match put? sig rs c with
        | some n => some n
        | none => pad? sig rs c ns
    else none

mutual
  def extent (sig : Signature) (rs : Readings) : Pat → Option Nat
    | .dv s t =>
      if domainName? sig s = some Bytes.domain.hook then (Bytes.decode t).map ByteArray.size
      else none
    | .app h ps => measure sig rs h ps (extents sig rs ps)
    | _ => none

  def extents (sig : Signature) (rs : Readings) : List Pat → List (Option Nat)
    | [] => []
    | p :: ps => extent sig rs p :: extents sig rs ps
end

variable {sig : Signature} {rs : Readings} {choice : Choice} {M : Model}

/-- The term denotes one sequence of the stated length at its sort. -/
def Measured (sig : Signature) (M : Model) (ρ : Valuation M) (p : Pat) (n : Nat) : Prop :=
  ∀ s, sig.result? p = some s → sig.sortOK [] s = true →
    domainName? sig s = some Bytes.domain.hook ∧
    ∀ rb : Representation Bytes.domain M s, ∃ bs : ByteArray, bs.size = n ∧
      Value M ρ p (rb.encode bs)

theorem zip_extents {ps : List Pat} {p : Pat} {o : Option Nat}
    (mem : (p,o) ∈ ps.zip (extents sig rs ps)) : p ∈ ps ∧ extent sig rs p = o := by
  induction ps with
  | nil => simp [extents] at mem
  | cons q qs ih =>
    rw [extents, List.zip_cons_cons, List.mem_cons] at mem
    rcases mem with here | later
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj here
      exact ⟨List.mem_cons_self, rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih later).1, (ih later).2⟩

theorem toBytes_size (o : Order) (n : Nat) (x : Int) : (toBytes o n x).size = n := by
  rw [toBytes, List.size_toByteArray]
  cases o
  · exact low_length n x
  · rw [Order.arrange, List.length_reverse]
    exact low_length n x

theorem Side.add_length (side : Side) (xs ys : List UInt8) :
    (side.add xs ys).length = xs.length + ys.length := by
  cases side
  · rw [Side.add, List.length_append, Nat.add_comm]
  · rw [Side.add, List.length_append]

variable {c : Call} {ns : List (Option Nat)} {n : Nat}

theorem concat_sound (laws : Laws sig choice M) (ρ : Valuation M) (checked : CheckedCall sig c)
    (domain : domainName? sig c.op.result = some Bytes.domain.hook)
    (ih : ∀ p m, (p,some m) ∈ c.args.zip ns → Measured sig M ρ p m)
    (ok : concat? c ns = some n) (rb : Representation Bytes.domain M c.op.result) :
    ∃ bs : ByteArray, bs.size = n ∧ Value M ρ (.app c.op.head c.args) (rb.encode bs) := by
  unfold concat? at ok
  split at ok
  next p q a b args =>
    split at ok
    next key =>
      cases ok
      have profile := checked.profile
      have valid := checked.operands
      rw [args] at profile
      cases types : c.op.args with
      | nil => rw [types] at profile; simp at profile
      | cons s rest =>
        cases rest with
        | nil => rw [types] at profile; simp at profile
        | cons t rest =>
          cases rest with
          | cons => rw [types] at profile; simp at profile
          | nil =>
            rw [types] at profile valid
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at profile
            simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at valid
            obtain ⟨ds, left⟩ := ih p a (by rw [args]; simp) s profile.1 valid.1
            obtain ⟨dt, right⟩ := ih q b (by rw [args]; simp) t profile.2 valid.2
            obtain ⟨rs⟩ := laws.bytes.byteValues s valid.1 ds
            obtain ⟨rt⟩ := laws.bytes.byteValues t valid.2 dt
            obtain ⟨x, sx, vx⟩ := left rs
            obtain ⟨y, sy, vy⟩ := right rt
            obtain ⟨decl, present, attr⟩ := checked.symbol
            rw [key] at attr
            have rel := laws.bytes.concat decl _ present attr domain rb (x,y,()) _
              (show Bytes.pair.represents sig M c.op.args (x,y,()) [rs.encode x,rt.encode y] by
                rw [types]
                exact ⟨s,[t],rs,_,rfl,ds,rfl,t,[],rt,[],rfl,dt,rfl,rfl,rfl⟩)
            refine ⟨x ++ y, by rw [ByteArray.size_append, sx, sy], ?_⟩
            intro z
            rw [args]
            refine (vx.binary vy _ z).trans ((rel z).trans ?_)
            constructor
            · rintro ⟨v, graph, enc⟩
              rw [← Option.some.inj ((Bytes.concat_iff x y v).mpr graph)] at enc
              exact enc
            · exact fun enc => ⟨x ++ y, (Bytes.concat_iff x y _).mp rfl, enc⟩
    next => contradiction
  next => contradiction

theorem put_sound (laws : Laws sig choice M) (ext : ExtendsReadings choice rs) (ρ : Valuation M)
    (checked : CheckedCall sig c)
    (domain : domainName? sig c.op.result = some Bytes.domain.hook)
    (ok : put? sig rs c = some n) (rb : Representation Bytes.domain M c.op.result) :
    ∃ bs : ByteArray, bs.size = n ∧ Value M ρ (.app c.op.head c.args) (rb.encode bs) := by
  unfold put? at ok
  split at ok
  next i t j u k _ _ e args _ =>
    split at ok
    next guards =>
      obtain ⟨key, types, left, right⟩ := guards
      have valid := checked.operands
      rw [types] at valid
      obtain ⟨ri⟩ := laws.words.ints i (Bool.and_eq_true_iff.mp valid).1 left
      obtain ⟨rj⟩ := laws.words.ints j (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp valid).2).1 right
      split at ok
      next m x o os hn hx ho =>
        split at ok
        next nonneg =>
          cases ok
          obtain ⟨d, nullary, o', _, rel⟩ := laws.words.put _ i j e _
            (named_for checked types rfl key) domain left right ri rj rb m x nonneg k _
            (orders_sound ext ho)
          refine ⟨toBytes o' m.toNat x, toBytes_size o' m.toNat x, ?_⟩
          intro z
          rw [args]
          exact (ternary ((Scalar.Spells.int hn).denotes ri ρ)
            ((Scalar.Spells.int hx).denotes rj ρ) (nullary.value ρ) _ z).trans
              (rel _ (writes o' m.toNat x) z)
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

theorem pad_sound (laws : Laws sig choice M) (ext : ExtendsReadings choice rs) (ρ : Valuation M)
    (checked : CheckedCall sig c)
    (domain : domainName? sig c.op.result = some Bytes.domain.hook)
    (ih : ∀ p m, (p,some m) ∈ c.args.zip ns → Measured sig M ρ p m)
    (ok : pad? sig rs c ns = some n) (rb : Representation Bytes.domain M c.op.result) :
    ∃ bs : ByteArray, bs.size = n ∧ Value M ρ (.app c.op.head c.args) (rb.encode bs) := by
  unfold pad? at ok
  split at ok
  next p i t j u a _ _ b _ _ args _ =>
    split at ok
    next side m v found hn hv =>
      split at ok
      next guards =>
        cases ok
        obtain ⟨types, left, right, good, policy⟩ := guards
        have key : c.key = side.key := by
          unfold side? at found
          exact eq_of_beq (List.find?_some (p := fun side : Side => c.key == side.key) found)
        have profile := checked.profile
        have valid := checked.operands
        rw [args, types] at profile
        rw [types] at valid
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at profile
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at valid
        obtain ⟨db, source⟩ := ih p a (by rw [args]; simp) b profile.1 valid.1
        obtain ⟨sb⟩ := laws.bytes.byteValues b valid.1 db
        obtain ⟨ri⟩ := laws.edits.ints i valid.2.1 left
        obtain ⟨rj⟩ := laws.edits.ints j valid.2.2 right
        obtain ⟨x, sx, vx⟩ := source sb
        have graph : (pad side).graph choice (x,m,v,()) (some _) :=
          pad_spec side choice x m v good (ext _ _ policy)
        have rel := laws.edits.padding side _ _ _ (named_for checked types rfl key) domain rb
          (x,m,v,()) [sb.encode x,ri.encode m,rj.encode v]
          ⟨b,[i,j],sb,_,rfl,db,rfl,i,[j],ri,_,rfl,left,rfl,j,[],rj,[],rfl,right,rfl,rfl,rfl⟩
          _ graph
        refine ⟨(side.add (contents x) (List.replicate (m.toNat - x.size)
          (UInt8.ofNat v.toNat))).toByteArray, ?_, ?_⟩
        · rw [List.size_toByteArray, Side.add_length, List.length_replicate]
          change x.size + (m.toNat - x.size) = a + (m.toNat - a)
          rw [sx]
        · intro z
          rw [args]
          refine (ternary vx ((Scalar.Spells.int hn).denotes ri ρ)
            ((Scalar.Spells.int hv).denotes rj ρ) _ z).trans ((rel z).trans ?_)
          constructor
          · rintro ⟨y, eq, enc⟩
            rw [← Option.some.inj eq] at enc
            exact enc
          · exact fun enc => ⟨_, rfl, enc⟩
      next => contradiction
    next => contradiction
  next => contradiction

theorem measure_sound (laws : Laws sig choice M) (ext : ExtendsReadings choice rs)
    (ρ : Valuation M) {h : Head} {ps : List Pat}
    (ih : ∀ p m, (p,some m) ∈ ps.zip ns → Measured sig M ρ p m)
    (ok : measure sig rs h ps ns = some n) : Measured sig M ρ (.app h ps) n := by
  unfold measure at ok
  split at ok
  · contradiction
  next c found =>
    obtain ⟨hh, hps, hres⟩ := BinaryFloat.call_shape found
    have checked := CheckedCall.of_call laws.bytes.index found
    split at ok
    next domain =>
      intro s sorted good
      have same : c.op.result = s := Option.some.inj (hres.symm.trans sorted)
      subst same
      refine ⟨domain, fun rb => ?_⟩
      rw [← hps] at ih
      rw [← hh, ← hps]
      split at ok
      next m first =>
        cases ok
        exact concat_sound laws ρ checked domain ih first rb
      next =>
        split at ok
        next m second =>
          cases ok
          exact put_sound laws ext ρ checked domain second rb
        next => exact pad_sound laws ext ρ checked domain ih ok rb
    next => contradiction

theorem extent_sound (laws : Laws sig choice M) (ext : ExtendsReadings choice rs)
    (ρ : Valuation M) (p : Pat) {n : Nat} (ok : extent sig rs p = some n) :
    Measured sig M ρ p n := by
  cases p with
  | dv s t =>
    rw [extent] at ok
    split at ok
    next domain =>
      obtain ⟨bs, decoded, size⟩ := Option.map_eq_some_iff.mp ok
      intro u sorted good
      have same : s = u := Option.some.inj sorted
      subst same
      exact ⟨domain, fun rb => ⟨bs, size, (Bytes.spells decoded).denotes rb ρ⟩⟩
    next => contradiction
  | app h ps =>
    rw [extent] at ok
    refine measure_sound laws ext ρ ?_ ok
    intro q m mem
    have part := zip_extents mem
    exact extent_sound laws ext ρ q part.2
  | _ =>
    unfold extent at ok
    contradiction
termination_by sizeOf p
decreasing_by
  have lt := List.sizeOf_lt_of_mem part.1
  subst_vars
  simp only [Pat.app.sizeOf_spec]
  omega

/-- A length is stated only at a call whose operand is measured. A held
    sequence is one element, which a bound variable can take. -/
def run (sig : Signature) (rs : Readings) (c : Call) : Result :=
  if c.key = "BYTES.length" then
    match c.args with
    | [p] =>
      match extent sig rs p with
      | some n =>
        if domainName? sig c.op.result = some integers.hook then
          .value (.dv c.op.result (toString (Int.ofNat n)))
        else .unknown
      | none => .unknown
    | _ => .unknown
  else
    match extent sig rs (.app c.op.head c.args) with
    | some _ => .singleton (.app c.op.head c.args)
    | none => .unknown

theorem run_sound (laws : Laws sig choice M) (ext : ExtendsReadings choice rs)
    (ρ : Valuation M) (checked : CheckedCall sig c)
    (sorted : sig.result? (.app c.op.head c.args) = some c.op.result) :
    CorrectResult M ρ c (run sig rs c) := by
  unfold run
  split
  next key =>
    split
    next p args =>
      split
      next n measured =>
        split
        next domain =>
          have profile := checked.profile
          have valid := checked.operands
          rw [args] at profile
          cases types : c.op.args with
          | nil => rw [types] at profile; simp at profile
          | cons s rest =>
            cases rest with
            | cons => rw [types] at profile; simp at profile
            | nil =>
              rw [types] at profile valid
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at profile
              simp only [List.all_cons, List.all_nil, Bool.and_true] at valid
              obtain ⟨ds, source⟩ := extent_sound laws ext ρ p measured s profile valid
              obtain ⟨rb⟩ := laws.bytes.byteValues s valid ds
              obtain ⟨ri⟩ := laws.bytes.ints _ checked.output domain
              obtain ⟨x, sx, vx⟩ := source rb
              obtain ⟨decl, present, attr⟩ := checked.symbol
              rw [key] at attr
              have rel := laws.bytes.length decl _ present attr domain ri (x,()) _
                (show Bytes.unary.represents sig M c.op.args (x,()) [rb.encode x] by
                  rw [types]
                  exact ⟨s,[],rb,[],rfl,ds,rfl,rfl,rfl⟩)
              intro z
              rw [args]
              refine (vx.unary _ z).trans ((rel z).trans (Iff.trans ?_
                ((Scalar.Spells.printInt _).denotes ri ρ z).symm))
              have size : Int.ofNat (contents x).length = Int.ofNat n := by
                rw [← sx]
                rfl
              constructor
              · rintro ⟨v, graph, enc⟩
                rw [graph, size] at enc
                exact enc
              · exact fun enc => ⟨_, size.symm, enc⟩
        next => exact True.intro
      next => exact True.intro
    next => exact True.intro
  next =>
    split
    next n measured =>
      obtain ⟨domain, source⟩ := extent_sound laws ext ρ _ measured _ sorted checked.output
      obtain ⟨rb⟩ := laws.bytes.byteValues _ checked.output domain
      obtain ⟨x, _, vx⟩ := source rb
      exact ⟨fun _ => Iff.rfl, rb.encode x, fun y => (vx y).trans eq_comm⟩
    next => exact True.intro

end Extent

def extentPlugin : Plugin := ⟨Extent.Laws, Extent.run⟩

theorem extentPlugin_sound : extentPlugin.Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change Extent.Laws sig choice M at laws
  obtain ⟨hh, hps, hres⟩ := BinaryFloat.call_shape ok
  refine Extent.run_sound laws ext ρ (CheckedCall.of_call laws.bytes.index ok) ?_
  rw [hh, hps]
  exact hres

end KoreLean.Builtin.Octets
