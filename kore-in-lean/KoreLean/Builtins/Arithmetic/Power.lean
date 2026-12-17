import KoreLean.Builtins.Arithmetic.Bits
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Int.Pow

namespace KoreLean.Builtin.Arithmetic

/-- t203. Reducing by truncating remainder, including for negative
    bases and moduli, is essential. Euclidean reduction changes signs.
    For n > 0 the recursive call consumes one significant bit. -/
def modSquares (x m : Int) : Nat → Nat → Int
  | 0, _ => (1 : Int).tmod m
  | fuel + 1, n =>
    if n = 0 then (1 : Int).tmod m else
    let y := modSquares x m fuel (n / 2)
    let square := (y * y).tmod m
    if n % 2 = 0 then square else (square * x.tmod m).tmod m

theorem modSquares_eq (x m : Int) (fuel n : Nat) (bound : n < 2 ^ fuel) :
    modSquares x m fuel n = (x ^ n).tmod m := by
  induction fuel generalizing n with
  | zero =>
    have eq : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
    subst n
    rw [modSquares, Int.pow_zero]
  | succ fuel ih =>
    rw [modSquares]
    split
    next zero => subst n; rw [Int.pow_zero]
    next =>
      rw [Nat.pow_succ] at bound
      have half := ih (n / 2) ((Nat.div_lt_iff_lt_mul (show 0 < 2 by decide)).mpr bound)
      have decomp := Nat.div_add_mod n 2
      rw [Nat.two_mul] at decomp
      have square :
          (modSquares x m fuel (n/2) * modSquares x m fuel (n/2)).tmod m =
            (x ^ (n/2 + n/2)).tmod m := by
        rw [half, ← Int.mul_tmod, ← Int.pow_add]
      dsimp only
      split
      next even =>
        rw [even, Nat.add_zero] at decomp
        rw [square, decomp]
      next odd =>
        rw [(Nat.mod_two_eq_zero_or_one n).resolve_left odd] at decomp
        have step : ∀ k : Nat, x ^ k * x = x ^ (k + 1) := fun k => (Int.pow_succ x k).symm
        rw [square, ← Int.mul_tmod, step, decomp]

def modPow (x : Int) (n : Nat) (m : Int) := modSquares x m (n.log2 + 1) n

theorem modPow_eq (x : Int) (n : Nat) (m : Int) : modPow x n m = (x ^ n).tmod m :=
  modSquares_eq _ _ _ _ Nat.lt_log2_self

def negativePower : Point := ⟨"int-pow-negative", "kk:t202-int-pow-negative"⟩
def negativeModPower : Point := ⟨"int-powmod-negative", "kk:t208-int-powmod-negative"⟩

/-- t202, t208. Both operations consult their own point. A standard
    admitting both hooks should make the two choices coherent.
    The composite registry policy must itself be explicitly selected. -/
inductive PowerValue (reading : String) (x n : Int) : Option Int → Prop where
  | natural (h : 0 ≤ n) : PowerValue reading x n (some (x ^ n.toNat))
  | unit (h : ¬0 ≤ n) (base : x.natAbs = 1)
      (sel : reading = "integer-power" ∨ reading = "stated-value-else-none") :
      PowerValue reading x n (some (x ^ n.natAbs))
  | absent (h : ¬0 ≤ n)
      (sel : reading = "no-value" ∨ reading = "stated-value-else-none" ∧ x.natAbs ≠ 1) :
      PowerValue reading x n none

def negativeAnswer (p : Point) (rs : Readings) (x n : Int) (neg : ¬0 ≤ n) :
    Option { out : Option Int // ∀ c, ExtendsReadings c rs → PowerValue (c p.key) x n out } :=
  if empty : (p.key,"no-value") ∈ rs then
    some ⟨none, fun _ ext => .absent neg (.inl (ext _ _ empty))⟩
  else if unitBase : x.natAbs = 1 then
    if yes : (p.key,"integer-power") ∈ rs ∨ (p.key,"stated-value-else-none") ∈ rs then
      some ⟨some (x ^ n.natAbs), fun _ ext => .unit neg unitBase
        (yes.elim (fun h => .inl (ext _ _ h)) (fun h => .inr (ext _ _ h)))⟩
    else none
  else if policy : (p.key,"stated-value-else-none") ∈ rs then
    some ⟨none, fun _ ext => .absent neg (.inr ⟨ext _ _ policy,unitBase⟩)⟩
  else none

def power : Text.Rule pair integers :=
  ⟨"INT.pow", fun c a => PowerValue (c negativePower.key) a.1 a.2.1⟩

/-- The allocation bound is a host policy only. Exceeding it declines
    a call without asserting that the mathematical power is absent. -/
def powerAnswer (budget : Nat) (rs : Readings) (a : pair.Args) : power.Answer rs a :=
  let x : Int := a.1
  let n : Int := a.2.1
  if positive : 0 ≤ n then
    if (x.natAbs.log2 + 1) * n.toNat ≤ budget then
      some ⟨some (x ^ n.toNat), fun _ _ => PowerValue.natural positive⟩
    else none
  else negativeAnswer negativePower rs x n positive

def powerMod : Text.Rule triple integers :=
  ⟨"INT.powmod", fun c a out =>
    let m : Int := a.2.2.1
    (m = 0 ∧ out = none) ∨ (m ≠ 0 ∧
      ∃ y, PowerValue (c negativeModPower.key) a.1 a.2.1 y ∧
        out = y.map (fun z => z.tmod m))⟩

def powerModAnswer (rs : Readings) (a : triple.Args) : powerMod.Answer rs a :=
  let x : Int := a.1
  let n : Int := a.2.1
  let m : Int := a.2.2.1
  if zero : m = 0 then
    some ⟨none, fun _ _ => .inl ⟨zero,rfl⟩⟩
  else if positive : 0 ≤ n then
    some ⟨some (modPow x n.toNat m), fun _ _ =>
      .inr ⟨zero,_,PowerValue.natural positive,congrArg some (modPow_eq x n.toNat m)⟩⟩
  else
    match negativeAnswer negativeModPower rs x n positive with
    | none => none
    | some ans => some ⟨ans.val.map (fun z => z.tmod m), fun c ext =>
        .inr ⟨zero,ans.val,ans.property c ext,rfl⟩⟩

end KoreLean.Builtin.Arithmetic
