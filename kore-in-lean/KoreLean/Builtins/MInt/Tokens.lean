import KoreLean.Builtins.MInt.Width
import Init.Data.BitVec.Lemmas

namespace KoreLean.Builtin.MInt

open CheckedCall

abbrev Fits (w : Nat) (n : Int) : Prop :=
  -(2 ^ (w - 1) : Int) ≤ n ∧ n < 2 ^ w

/-- The value for an out-of-range integer is present only under
    residue. On the other readings this *positive* relation says
    nothing. Representation.tokens consequently leaves it open. -/
abbrev words (w : Nat) (choice : Choice) : Domain :=
  ⟨"MINT.MInt", BitVec w, fun t x =>
    ∃ i, parts? t = some (i,w) ∧ (Fits w i ∨ choice outOfRange.key = "residue") ∧
      x.toNat = (i % (2 ^ w : Nat)).toNat⟩

/-- Where the parameter carries no mark of its
    own, a written in-range literal retains its cardinality bound.
    This gives neither existence nor a width to the disputed instance.
    A parameter with sort arguments carries no mark under any name. -/
def disputed (sig : Signature) (s : KSort) (t : String) : Bool :=
  match s with
  | .app m [.app n ts] =>
    (sig.sorts[m]?).any fun d => (sig.sorts[n]?).any fun x =>
      (parts? t).any fun (i,w) =>
        decide (d.params.length = 1 ∧ hookName? d.attrs = some "MINT.MInt" ∧
          x.params.length = ts.length ∧ (ts ≠ [] ∨ (silent n = true ∧ natMarks x = [])) ∧
          s.ground = true ∧ (ts = [] ∨ compound sig = true) ∧
          0 < w ∧ Fits w i ∧ w ∈ census sig s ∧ one? (census sig s) = none)
  | _ => false

theorem family {sig : Signature} {s : KSort} {t : String} (h : disputed sig s t = true) :
    ∃ m n ts d x, s = .app m [.app n ts] ∧ sig.sorts[m]? = some d ∧
      hookName? d.attrs = some "MINT.MInt" ∧ sig.sorts[n]? = some x ∧
      (ts ≠ [] ∨ silent n = true) ∧
      s.ground = true ∧ (ts = [] ∨ compound sig = true) ∧
      census sig s ≠ [] ∧ one? (census sig s) = none := by
  unfold disputed at h
  split at h
  next m n ts =>
    simp only [Option.any_eq_true,decide_eq_true_eq] at h
    obtain ⟨d,hd,x,hx,⟨i,w⟩,_,_,hook,_,mark,ground,shape,_,_,mem,off⟩ := h
    exact ⟨m,n,ts,d,x,rfl,hd,hook,hx,mark.imp_right And.left,ground,shape,
      List.ne_nil_of_mem mem,off⟩
  next => contradiction

def parse? (rs : Readings) (w : Nat) (t : String) : Option (BitVec w) := do
  let (i, v) ← parts? t
  guard (v = w)
  guard (Fits w i ∨ (outOfRange.key,"residue") ∈ rs)
  return BitVec.ofInt w i

theorem spells {choice : Choice} {rs : Readings} {w : Nat} {t : String} {x : BitVec w}
    (ext : ExtendsReadings choice rs) (ok : parse? rs w t = some x) :
    Scalar.Spells (words w choice) t x := by
  unfold parse? at ok
  obtain ⟨⟨i,v⟩, parts, rest⟩ := bind_some ok
  obtain ⟨same, rest⟩ := guard_some rest
  obtain ⟨inRange, value⟩ := guard_some rest
  change v = w at same
  subst v
  have eq : BitVec.ofInt w i = x := Option.some.inj value
  subst x
  refine ⟨⟨i, parts, ?_, BitVec.toNat_ofInt i⟩, ?_⟩
  · exact inRange.elim Or.inl (fun active => Or.inr (ext _ _ active))
  · rintro y ⟨j,pair,_,bits⟩
    have numbers := (Prod.mk.inj (Option.some.inj (pair.symm.trans parts))).1
    subst j
    exact BitVec.toNat_inj.mp (bits.trans (BitVec.toNat_ofInt i).symm)

def printWord {w : Nat} (x : BitVec w) : String := toString x.toNat ++ "p" ++ toString w

/-- Recheck the emitted token. This makes printer completeness a
    coverage obligation only. A failed reparse yields unknown. -/
def emit (rs : Readings) (s : KSort) {w : Nat} (x : BitVec w) : Result :=
  let text := printWord x
  if parse? rs w text = some x then .value (.dv s text) else .unknown

theorem emit_sound {choice : Choice} {rs : Readings} {w : Nat} {M : Model} {ρ : Valuation M}
    {c : Call} (ext : ExtendsReadings choice rs)
    (r : Representation (words w choice) M c.op.result) (x : BitVec w)
    (eq : ∀ z, M.denotes ρ (.app c.op.head c.args) z ↔ r.encode x = z) :
    CorrectResult M ρ c (emit rs c.op.result x) := by
  simp only [emit]
  split
  next ok => exact fun z => (eq z).trans ((spells ext ok).denotes r ρ z).symm
  next => exact True.intro

def smallUnsignedFits (n w : Nat) : Bool :=
  decide (0 < w ∧ n.log2 < w)

theorem smallUnsignedFits_iff {n w : Nat} (pos : 0 < w) :
    smallUnsignedFits n w = true ↔ n < 2^w := by
  simp only [smallUnsignedFits, decide_eq_true_eq, pos, true_and]
  by_cases h : n = 0
  · subst n
    simp [pos, Nat.two_pow_pos]
  exact Nat.log2_lt h

def emitSmallUnsigned (s : KSort) (w n : Nat) : Result :=
  let text := toString n ++ "p" ++ toString w
  if smallUnsignedFits n w && parts? text == some (Int.ofNat n,w) then .value (.dv s text)
  else .unknown

theorem emitSmallUnsigned_sound {choice : Choice} {rs : Readings} {w : Nat}
    {M : Model} {ρ : Valuation M} {c : Call} (ext : ExtendsReadings choice rs)
    (r : Representation (words w choice) M c.op.result) (n : Nat)
    (eq : ∀ x : BitVec w, x.toNat = n →
      ∀ z, M.denotes ρ (.app c.op.head c.args) z ↔ r.encode x = z) :
    CorrectResult M ρ c (emitSmallUnsigned c.op.result w n) := by
  unfold emitSmallUnsigned
  dsimp only
  split
  next ok =>
    obtain ⟨fits,parts⟩ := Bool.and_eq_true_iff.mp ok
    have lt := (smallUnsignedFits_iff (of_decide_eq_true fits).1).mp fits
    have range : Fits w (n : Int) := by
      refine ⟨Int.le_trans (Int.neg_nonpos_of_nonneg (Int.pow_nonneg (by decide)))
        (Int.natCast_nonneg n), ?_⟩
      exact_mod_cast lt
    have parsed : parse? rs w (toString n ++ "p" ++ toString w) = some (BitVec.ofNat w n) := by
      rw [parse?, eq_of_beq parts]
      simp [guard, Fits] at range ⊢
      simp [range]
    have bits : (BitVec.ofNat w n).toNat = n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
    exact fun z => (eq _ bits z).trans ((spells ext parsed).denotes r ρ z).symm
  · exact True.intro

end KoreLean.Builtin.MInt
