import KoreLean.Logic
import KayoPrelude
import KayoBridge.Encode
import KayoBridge.Model
import KayoBridge.EqModel.Preservation

/-!
# Signed & Arbitrary-Width Pure-Expression Adequacy (`WB-04`)

Provides:
1. Exact signed & arbitrary-width decimal decoding of KORE `SortInt` domain values
   (`decodeIntDV`), handling negative integers (`-1`, `-2^100`) and widths >64 bits
   (`U256`) without `toNat?.getD 0` truncation.
2. Deep pure-expression semantics (`PureExpr`, `PureVal`, `evalPure`) under the unique
   module path `KayoBridge.EqModel`, compiled to KORE patterns (`compilePureExpr`) and
   evaluated by a KORE equational evaluator (`koreEvalExpr`).
3. Proved operator commutation lemmas (`add`, `sub`, `mul`, `neg`, `u256WrapAdd`,
   `u256WrapSub`, `eqInt`, `ltInt`, `ite`), bidirectional adequacy (`pure_expr_adequacy`),
   and forward/reverse simulation over an explicit realizing `Frame` with inhabited start
   (`pure_forward_sim`, `pure_reverse_sim`, `pure_adequacy_in_frame`).
-/

namespace KayoBridge.EqModel
open KoreLean KoreLean.Bridge KayoSpec

/-- Decode a decimal digit string into a natural number, returning `none` on empty or
    non-digit input. Works for arbitrary-precision (>64-bit) integers. -/
def parseNatDigits (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | _ => cs.foldlM (fun acc c =>
      if '0' ≤ c ∧ c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- Exact signed & arbitrary-width integer parser (supports leading `'-'` for negatives). -/
def parseSignedInt (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | '-' :: rest => (parseNatDigits rest).map (fun n => -(Int.ofNat n))
  | cs => (parseNatDigits cs).map Int.ofNat

/-- Decode a KORE `SortInt` domain value into a Lean `Int`. -/
def decodeIntDV : Pat → Option Int
  | .dv (.app "SortInt" []) s => parseSignedInt s
  | _ => none

/-- Decode a KORE `SortBool` domain value into a Lean `Bool`. -/
def decodeBoolDV : Pat → Option Bool
  | .dv (.app "SortBool" []) "true" => some true
  | .dv (.app "SortBool" []) "false" => some false
  | _ => none

/-- Decode a KORE `LblVInt` value into `(widthTag, signedInt)`. -/
def decodeValInt : Pat → Option (Nat × Int)
  | .app ⟨"LblVInt", []⟩ [w, n] =>
    match decodeIntDV w, decodeIntDV n with
    | some (.ofNat wn), some i => some (wn, i)
    | _, _ => none
  | _ => none

/-- Decode a KORE `LblVU256` value into a `KayoU256` (arbitrary 256-bit unsigned integer). -/
def decodeValU256 : Pat → Option KayoU256
  | .app ⟨"LblVU256", []⟩ [n] =>
    match decodeIntDV n with
    | some (.ofNat v) => if v < KAYO_U256_MOD then some (KayoU256.ofNat v) else none
    | _ => none
  | _ => none

/-- Decode a KORE `LblVBool` value. -/
def decodeValBool : Pat → Option Bool
  | .app ⟨"LblVBool", []⟩ [b] => decodeBoolDV b
  | _ => none

private theorem parseNatDigits_go (cs : List Char) (acc : Nat)
    (hd : ∀ c ∈ cs, '0' ≤ c ∧ c ≤ '9') :
    cs.foldlM (fun a c =>
      if '0' ≤ c ∧ c ≤ '9' then some (a * 10 + (c.toNat - '0'.toNat)) else none) acc =
    some (cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c rest ih =>
    have hc := hd c (by simp)
    simp only [List.foldlM_cons, hc, and_self, ↓reduceIte, bind, Option.bind, List.foldl_cons]
    exact ih _ (fun x hx => hd x (by simp [hx]))

private theorem digitChar_bounds (d : Nat) (hd : d < 10) :
    '0' ≤ Nat.digitChar d ∧ Nat.digitChar d ≤ '9' := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem digitChar_val (d : Nat) (hd : d < 10) :
    (Nat.digitChar d).toNat - '0'.toNat = d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private theorem nat_toDigits_chars (n : Nat) :
    ∀ c ∈ Nat.toDigits 10 n, '0' ≤ c ∧ c ≤ '9' := by
  intro c hc
  have aux : ∀ fuel m ds, (∀ x ∈ ds, '0' ≤ x ∧ x ≤ '9') →
      ∀ x ∈ Nat.toDigitsCore 10 fuel m ds, '0' ≤ x ∧ x ≤ '9' := by
    intro fuel
    induction fuel with
    | zero => intro m ds hds x hx; exact hds x hx
    | succ f ih =>
      intro m ds hds x hx
      unfold Nat.toDigitsCore at hx
      dsimp only at hx
      have hdigit := digitChar_bounds (m % 10) (Nat.mod_lt m (by decide))
      split at hx
      · rcases List.mem_cons.mp hx with rfl | hmem
        · exact hdigit
        · exact hds x hmem
      · exact ih (m / 10) (Nat.digitChar (m % 10) :: ds) (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hmem
          · exact hdigit
          · exact hds y hmem) x hx
  exact aux (n + 1) n [] (by intro x hx; cases hx) c hc

private theorem nat_toDigits_nonempty (n : Nat) : Nat.toDigits 10 n ≠ [] := by
  have aux : ∀ fuel m ds, fuel > 0 → Nat.toDigitsCore 10 fuel m ds ≠ [] := by
    intro fuel
    induction fuel with
    | zero => intro _ _ h; omega
    | succ f ih =>
      intro m ds _
      unfold Nat.toDigitsCore
      dsimp only
      split
      · simp
      · cases f with
        | zero => simp [Nat.toDigitsCore]
        | succ f' => exact ih (m / 10) _ (Nat.succ_pos _)
  exact aux (n + 1) n [] (Nat.succ_pos n)

private theorem nat_toDigits_head_not_minus (n : Nat) :
    ∀ rest, Nat.toDigits 10 n ≠ '-' :: rest := by
  intro rest heq
  have hmem : '-' ∈ Nat.toDigits 10 n := by simp [heq]
  have hb := nat_toDigits_chars n '-' hmem
  exact absurd hb (by decide)

private theorem foldl_digits_value (cs : List Char) (a b : Nat) :
    cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) (a + b) =
    a * 10 ^ cs.length + cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) b := by
  induction cs generalizing a b with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 : (a + b) * 10 + (c.toNat - '0'.toNat) = a * 10 + (b * 10 + (c.toNat - '0'.toNat)) := by
      omega
    rw [h1, ih (a * 10) (b * 10 + (c.toNat - '0'.toNat))]
    have hpow : a * 10 * 10 ^ rest.length = a * 10 ^ (rest.length + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10 (10 ^ rest.length), ← Nat.mul_assoc]
    rw [hpow]

private theorem toDigitsCore_foldl (fuel m : Nat) (ds : List Char) (hf : m < fuel) :
    (Nat.toDigitsCore 10 fuel m ds).foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0 =
    m * 10 ^ ds.length + ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0 := by
  induction fuel generalizing m ds with
  | zero => omega
  | succ f ih =>
    unfold Nat.toDigitsCore
    dsimp only
    split
    · next hlt =>
      simp only [List.foldl_cons, Nat.zero_mul, Nat.zero_add]
      have hd : m < 10 := by omega
      rw [Nat.mod_eq_of_lt hd, digitChar_val m hd]
      simpa using foldl_digits_value ds m 0
    · next hge =>
      have hdiv : m / 10 < f := by omega
      have hm10 : m % 10 < 10 := Nat.mod_lt m (by decide)
      rw [ih (m / 10) (Nat.digitChar (m % 10) :: ds) hdiv]
      simp only [List.length_cons, List.foldl_cons, Nat.zero_mul, Nat.zero_add,
        digitChar_val (m % 10) hm10]
      have hfd := foldl_digits_value ds (m % 10) 0
      simp only [Nat.add_zero] at hfd
      rw [hfd, Nat.pow_succ]
      have hrecon : m / 10 * (10 ^ ds.length * 10) + m % 10 * 10 ^ ds.length =
          m * 10 ^ ds.length := by
        have hdm : 10 * (m / 10) + m % 10 = m := Nat.div_add_mod m 10
        calc m / 10 * (10 ^ ds.length * 10) + m % 10 * 10 ^ ds.length
            = (10 * (m / 10) + m % 10) * 10 ^ ds.length := by
                rw [Nat.add_mul, Nat.mul_comm (10 ^ ds.length) 10, ← Nat.mul_assoc,
                    Nat.mul_comm (m / 10) 10]
          _ = m * 10 ^ ds.length := by rw [hdm]
      omega

theorem parseNatDigits_toDigits (n : Nat) :
    parseNatDigits (Nat.toDigits 10 n) = some n := by
  have hne := nat_toDigits_nonempty n
  have hch := nat_toDigits_chars n
  cases h : Nat.toDigits 10 n with
  | nil => exact absurd h hne
  | cons c rest =>
    dsimp only [parseNatDigits]
    rw [← h, parseNatDigits_go _ 0 hch]
    have hv := toDigitsCore_foldl (n + 1) n [] (Nat.lt_succ_self n)
    simpa [Nat.toDigits] using congrArg some hv

theorem parseSignedInt_toString (i : Int) :
    parseSignedInt (toString i) = some i := by
  cases i with
  | ofNat n =>
    have hstr : (toString (Int.ofNat n)).toList = Nat.toDigits 10 n := by
      change (String.ofList (Nat.toDigits 10 n)).toList = Nat.toDigits 10 n
      simp
    unfold parseSignedInt
    rw [hstr]
    cases h : Nat.toDigits 10 n with
    | nil => exact absurd h (nat_toDigits_nonempty n)
    | cons c rest =>
      by_cases hm : c = '-'
      · subst hm
        exact absurd h (nat_toDigits_head_not_minus n rest)
      · have hne : (match c :: rest with
          | [] => none
          | '-' :: r => (parseNatDigits r).map (fun k => -(Int.ofNat k))
          | cs => (parseNatDigits cs).map Int.ofNat) =
          (parseNatDigits (c :: rest)).map Int.ofNat := by
          cases c with
          | mk val valid =>
            have hval : val ≠ '-'.val := fun eq => hm (by cases eq; rfl)
            simp [hm]
        rw [hne, ← h, parseNatDigits_toDigits]
        rfl
  | negSucc n =>
    have hstr : (toString (Int.negSucc n)).toList = '-' :: Nat.toDigits 10 (n + 1) := by
      change ("-" ++ String.ofList (Nat.toDigits 10 (n + 1))).toList = _
      simp
    simp only [parseSignedInt, hstr, parseNatDigits_toDigits, Option.map_some, Option.some.injEq]
    rfl

@[simp] theorem decodeIntDV_intDV (i : Int) :
    decodeIntDV (intDV i) = some i :=
  parseSignedInt_toString i

@[simp] theorem decodeBoolDV_valBool (b : Bool) :
    decodeValBool (valBool b) = some b := by
  cases b <;> rfl

@[simp] theorem decodeValInt_valInt (w : Nat) (i : Int) :
    decodeValInt (valInt w i) = some (w, i) := by
  simp [decodeValInt, valInt, ctor]

@[simp] theorem decodeValU256_valU256 (u : KayoU256) :
    decodeValU256 (valU256 u.val) = some u := by
  simp only [decodeValU256, valU256, ctor, decodeIntDV_intDV, u.val_lt, ↓reduceIte]
  congr 1
  apply KayoU256.eq_of_val_eq
  simp [KayoU256.ofNat, KayoU256.val]

-- ============================================================================
-- Deep Pure-Expression Language & KORE Equational Model
-- ============================================================================

inductive PureVal where
  | int (i : Int)
  | u256 (u : KayoU256)
  | bool (b : Bool)
  deriving Repr, DecidableEq

def encodePureVal : PureVal → Pat
  | .int i => valInt 6 i
  | .u256 u => valU256 u.val
  | .bool b => valBool b

def decodePureVal : Pat → Option PureVal
  | p =>
    match decodeValInt p with
    | some (6, i) => some (.int i)
    | _ =>
      match decodeValU256 p with
      | some u => some (.u256 u)
      | none => (decodeValBool p).map .bool

@[simp] theorem decodePureVal_encode (v : PureVal) :
    decodePureVal (encodePureVal v) = some v := by
  cases v with
  | int i => simp [decodePureVal, encodePureVal, decodeValInt_valInt]
  | u256 u =>
    have h1 : decodeValInt (valU256 u.val) = none := rfl
    simp [decodePureVal, encodePureVal, h1, decodeValU256_valU256]
  | bool b => cases b <;> rfl

theorem encodePureVal_inj : Function.Injective encodePureVal := by
  intro a b h
  have hd := congrArg decodePureVal h
  simp only [decodePureVal_encode, Option.some.injEq] at hd
  exact hd

inductive PureExpr where
  | intLit (i : Int)
  | u256Lit (u : KayoU256)
  | boolLit (b : Bool)
  | add (a b : PureExpr)
  | sub (a b : PureExpr)
  | mul (a b : PureExpr)
  | neg (a : PureExpr)
  | u256WrapAdd (a b : PureExpr)
  | u256WrapSub (a b : PureExpr)
  | eqInt (a b : PureExpr)
  | ltInt (a b : PureExpr)
  | ite (c t e : PureExpr)
  deriving Repr

/-- Reference CoreEval-style denotational evaluator for pure expressions. -/
def evalPure : PureExpr → Option PureVal
  | .intLit i => some (.int i)
  | .u256Lit u => some (.u256 u)
  | .boolLit b => some (.bool b)
  | .add a b => do
    match ← evalPure a, ← evalPure b with
    | .int x, .int y => some (.int (x + y))
    | _, _ => none
  | .sub a b => do
    match ← evalPure a, ← evalPure b with
    | .int x, .int y => some (.int (x - y))
    | _, _ => none
  | .mul a b => do
    match ← evalPure a, ← evalPure b with
    | .int x, .int y => some (.int (x * y))
    | _, _ => none
  | .neg a => do
    match ← evalPure a with
    | .int x => some (.int (-x))
    | _ => none
  | .u256WrapAdd a b => do
    match ← evalPure a, ← evalPure b with
    | .u256 x, .u256 y => some (.u256 (KayoU256.ofNat (x.val + y.val)))
    | _, _ => none
  | .u256WrapSub a b => do
    match ← evalPure a, ← evalPure b with
    | .u256 x, .u256 y =>
      some (.u256 (KayoU256.ofNat ((x.val + KAYO_U256_MOD) - y.val)))
    | _, _ => none
  | .eqInt a b => do
    match ← evalPure a, ← evalPure b with
    | .int x, .int y => some (.bool (decide (x = y)))
    | _, _ => none
  | .ltInt a b => do
    match ← evalPure a, ← evalPure b with
    | .int x, .int y => some (.bool (decide (x < y)))
    | _, _ => none
  | .ite c t e => do
    match ← evalPure c with
    | .bool true => evalPure t
    | .bool false => evalPure e
    | _ => none

/-- Compile a `PureExpr` into its symbolic KORE expression pattern. -/
def compilePureExpr : PureExpr → Pat
  | .intLit i => valInt 6 i
  | .u256Lit u => valU256 u.val
  | .boolLit b => valBool b
  | .add a b => ctor "LblEAdd" [compilePureExpr a, compilePureExpr b]
  | .sub a b => ctor "LblESub" [compilePureExpr a, compilePureExpr b]
  | .mul a b => ctor "LblEMul" [compilePureExpr a, compilePureExpr b]
  | .neg a => ctor "LblENeg" [compilePureExpr a]
  | .u256WrapAdd a b => ctor "LblEU256Add" [compilePureExpr a, compilePureExpr b]
  | .u256WrapSub a b => ctor "LblEU256Sub" [compilePureExpr a, compilePureExpr b]
  | .eqInt a b => ctor "LblEEqInt" [compilePureExpr a, compilePureExpr b]
  | .ltInt a b => ctor "LblELtInt" [compilePureExpr a, compilePureExpr b]
  | .ite c t e => ctor "LblEIte" [compilePureExpr c, compilePureExpr t, compilePureExpr e]

/-- Primitive KORE equational hook operators operating directly on encoded KORE `Pat`s. -/
def koreAdd (p q : Pat) : Option Pat :=
  match decodeValInt p, decodeValInt q with
  | some (6, x), some (6, y) => some (valInt 6 (x + y))
  | _, _ => none

def koreSub (p q : Pat) : Option Pat :=
  match decodeValInt p, decodeValInt q with
  | some (6, x), some (6, y) => some (valInt 6 (x - y))
  | _, _ => none

def koreMul (p q : Pat) : Option Pat :=
  match decodeValInt p, decodeValInt q with
  | some (6, x), some (6, y) => some (valInt 6 (x * y))
  | _, _ => none

def koreNeg (p : Pat) : Option Pat :=
  match decodeValInt p with
  | some (6, x) => some (valInt 6 (-x))
  | _ => none

def koreU256WrapAdd (p q : Pat) : Option Pat :=
  match decodeValU256 p, decodeValU256 q with
  | some x, some y => some (valU256 (KayoU256.ofNat (x.val + y.val)).val)
  | _, _ => none

def koreU256WrapSub (p q : Pat) : Option Pat :=
  match decodeValU256 p, decodeValU256 q with
  | some x, some y => some (valU256 (KayoU256.ofNat ((x.val + KAYO_U256_MOD) - y.val)).val)
  | _, _ => none

def koreEqInt (p q : Pat) : Option Pat :=
  match decodeValInt p, decodeValInt q with
  | some (6, x), some (6, y) => some (valBool (decide (x = y)))
  | _, _ => none

def koreLtInt (p q : Pat) : Option Pat :=
  match decodeValInt p, decodeValInt q with
  | some (6, x), some (6, y) => some (valBool (decide (x < y)))
  | _, _ => none

-- Operator commutation lemmas (signed & >64-bit)
@[simp] theorem koreAdd_commute (x y : Int) :
    koreAdd (valInt 6 x) (valInt 6 y) = some (valInt 6 (x + y)) := by
  simp [koreAdd, decodeValInt_valInt]

@[simp] theorem koreSub_commute (x y : Int) :
    koreSub (valInt 6 x) (valInt 6 y) = some (valInt 6 (x - y)) := by
  simp [koreSub, decodeValInt_valInt]

@[simp] theorem koreMul_commute (x y : Int) :
    koreMul (valInt 6 x) (valInt 6 y) = some (valInt 6 (x * y)) := by
  simp [koreMul, decodeValInt_valInt]

@[simp] theorem koreNeg_commute (x : Int) :
    koreNeg (valInt 6 x) = some (valInt 6 (-x)) := by
  simp [koreNeg, decodeValInt_valInt]

@[simp] theorem koreU256WrapAdd_commute (x y : KayoU256) :
    koreU256WrapAdd (valU256 x.val) (valU256 y.val) =
    some (valU256 (KayoU256.ofNat (x.val + y.val)).val) := by
  simp [koreU256WrapAdd, decodeValU256_valU256]

@[simp] theorem koreU256WrapSub_commute (x y : KayoU256) :
    koreU256WrapSub (valU256 x.val) (valU256 y.val) =
    some (valU256 (KayoU256.ofNat ((x.val + KAYO_U256_MOD) - y.val)).val) := by
  simp [koreU256WrapSub, decodeValU256_valU256]

@[simp] theorem koreEqInt_commute (x y : Int) :
    koreEqInt (valInt 6 x) (valInt 6 y) = some (valBool (decide (x = y))) := by
  simp [koreEqInt, decodeValInt_valInt]

@[simp] theorem koreLtInt_commute (x y : Int) :
    koreLtInt (valInt 6 x) (valInt 6 y) = some (valBool (decide (x < y))) := by
  simp [koreLtInt, decodeValInt_valInt]

/-- Concrete kernel-checked signed & >64-bit witnesses. -/
theorem neg_one_plus_one :
    koreAdd (valInt 6 (-1)) (valInt 6 1) = some (valInt 6 0) := by
  simp

theorem neg_wide_plus_wide :
    koreAdd (valInt 6 (-(2 ^ 100 : Int))) (valInt 6 (2 ^ 100 : Int)) = some (valInt 6 0) := by
  simp

theorem u256_max_wrap_add_one :
    koreU256WrapAdd (valU256 (KayoU256.ofNat (KAYO_U256_MOD - 1)).val)
                    (valU256 (KayoU256.ofNat 1).val) =
    some (valU256 (KayoU256.ofNat 0).val) := by
  rw [koreU256WrapAdd_commute]
  decide

/-- Recursive KORE equational evaluator matching `compilePureExpr`. -/
def koreEvalExpr : Pat → Option Pat
  | .app ⟨"LblEAdd", []⟩ [a, b] => do koreAdd (← koreEvalExpr a) (← koreEvalExpr b)
  | .app ⟨"LblESub", []⟩ [a, b] => do koreSub (← koreEvalExpr a) (← koreEvalExpr b)
  | .app ⟨"LblEMul", []⟩ [a, b] => do koreMul (← koreEvalExpr a) (← koreEvalExpr b)
  | .app ⟨"LblENeg", []⟩ [a] => do koreNeg (← koreEvalExpr a)
  | .app ⟨"LblEU256Add", []⟩ [a, b] => do koreU256WrapAdd (← koreEvalExpr a) (← koreEvalExpr b)
  | .app ⟨"LblEU256Sub", []⟩ [a, b] => do koreU256WrapSub (← koreEvalExpr a) (← koreEvalExpr b)
  | .app ⟨"LblEEqInt", []⟩ [a, b] => do koreEqInt (← koreEvalExpr a) (← koreEvalExpr b)
  | .app ⟨"LblELtInt", []⟩ [a, b] => do koreLtInt (← koreEvalExpr a) (← koreEvalExpr b)
  | .app ⟨"LblEIte", []⟩ [c, t, e] => do
    match decodeValBool (← koreEvalExpr c) with
    | some true => koreEvalExpr t
    | some false => koreEvalExpr e
    | none => none
  | p => if (decodePureVal p).isSome then some p else none

private theorem koreEvalExpr_encode (v : PureVal) :
    koreEvalExpr (encodePureVal v) = some (encodePureVal v) := by
  cases v with
  | int i =>
    have hd : decodePureVal (valInt 6 i) = some (.int i) := decodePureVal_encode (.int i)
    change (if (decodePureVal (valInt 6 i)).isSome then some (valInt 6 i) else none) = _
    simp [hd, encodePureVal]
  | u256 u =>
    have hd : decodePureVal (valU256 u.val) = some (.u256 u) := decodePureVal_encode (.u256 u)
    change (if (decodePureVal (valU256 u.val)).isSome then some (valU256 u.val) else none) = _
    simp [hd, encodePureVal]
  | bool b => cases b <;> rfl

/-- Exact equation: KORE equational evaluation commutes with `compilePureExpr` on every `PureExpr`. -/
theorem koreEvalExpr_compile (e : PureExpr) :
    koreEvalExpr (compilePureExpr e) = (evalPure e).map encodePureVal := by
  induction e with
  | intLit i => exact koreEvalExpr_encode (.int i)
  | u256Lit u => exact koreEvalExpr_encode (.u256 u)
  | boolLit b => exact koreEvalExpr_encode (.bool b)
  | add a b iha ihb =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha, ihb]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases evalPure b with
      | none => rfl
      | some vb =>
        cases va <;> cases vb <;> simp [encodePureVal, koreAdd, decodeValInt, valInt, valU256, valBool, ctor, decodeIntDV_intDV]
  | sub a b iha ihb =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha, ihb]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases evalPure b with
      | none => rfl
      | some vb =>
        cases va <;> cases vb <;> simp [encodePureVal, koreSub, decodeValInt, valInt, valU256, valBool, ctor, decodeIntDV_intDV]
  | mul a b iha ihb =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha, ihb]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases evalPure b with
      | none => rfl
      | some vb =>
        cases va <;> cases vb <;> simp [encodePureVal, koreMul, decodeValInt, valInt, valU256, valBool, ctor, decodeIntDV_intDV]
  | neg a iha =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases va <;> simp [encodePureVal, koreNeg, decodeValInt, valInt, valU256, valBool, ctor, decodeIntDV_intDV]
  | u256WrapAdd a b iha ihb =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha, ihb]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases evalPure b with
      | none => rfl
      | some vb =>
        cases va <;> cases vb
        all_goals first
          | exact koreU256WrapAdd_commute _ _
          | simp [encodePureVal, koreU256WrapAdd, decodeValU256, valInt, valU256, valBool, ctor]
  | u256WrapSub a b iha ihb =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha, ihb]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases evalPure b with
      | none => rfl
      | some vb =>
        cases va <;> cases vb
        all_goals first
          | exact koreU256WrapSub_commute _ _
          | simp [encodePureVal, koreU256WrapSub, decodeValU256, valInt, valU256, valBool, ctor]
  | eqInt a b iha ihb =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha, ihb]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases evalPure b with
      | none => rfl
      | some vb =>
        cases va <;> cases vb <;> simp [encodePureVal, koreEqInt, decodeValInt, valInt, valU256, valBool, ctor, decodeIntDV_intDV]
  | ltInt a b iha ihb =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, iha, ihb]
    cases evalPure a with
    | none => rfl
    | some va =>
      cases evalPure b with
      | none => rfl
      | some vb =>
        cases va <;> cases vb <;> simp [encodePureVal, koreLtInt, decodeValInt, valInt, valU256, valBool, ctor, decodeIntDV_intDV]
  | ite c t f ihc iht ihf =>
    simp only [compilePureExpr, evalPure, koreEvalExpr, ctor, bind, Option.bind, ihc, iht, ihf]
    cases evalPure c with
    | none => rfl
    | some vc =>
      cases vc with
      | bool b => cases b <;> rfl
      | int _ => simp [encodePureVal, decodeValBool, valInt, ctor]
      | u256 _ => simp [encodePureVal, decodeValBool, valU256, ctor]

/-- Bidirectional pure-expression adequacy: `evalPure` agrees with `koreEvalExpr` on all
    expressions, including negative integers and >64-bit `U256` arithmetic. -/
theorem pure_expr_adequacy (e : PureExpr) (v : PureVal) :
    evalPure e = some v ↔ koreEvalExpr (compilePureExpr e) = some (encodePureVal v) := by
  rw [koreEvalExpr_compile]
  constructor
  · intro h; simp [h]
  · intro h
    cases he : evalPure e with
    | none => simp [he] at h
    | some u =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      exact congrArg some (encodePureVal_inj h)

/-- Single-step relation on pure expressions (`e ↦ v`) and its KORE image (`p ↦ q`). -/
def PureEvalRel (e : PureExpr) (v : PureVal) : Prop := evalPure e = some v
def KoreEvalRel (p q : Pat) : Prop := koreEvalExpr p = some q

/-- Forward simulation: every pure evaluation maps to a KORE equational evaluation. -/
theorem pure_forward_sim {e : PureExpr} {v : PureVal} (h : PureEvalRel e v) :
    KoreEvalRel (compilePureExpr e) (encodePureVal v) :=
  (pure_expr_adequacy e v).mp h

/-- Reverse simulation: every KORE equational evaluation of a compiled pure expression
    corresponds to an exact source `PureVal` evaluation. -/
theorem pure_reverse_sim {e : PureExpr} {q : Pat} (h : KoreEvalRel (compilePureExpr e) q) :
    ∃ v : PureVal, q = encodePureVal v ∧ PureEvalRel e v := by
  unfold KoreEvalRel at h
  rw [koreEvalExpr_compile] at h
  cases he : evalPure e with
  | none => simp [he] at h
  | some v =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    exact ⟨v, h.symm, he⟩

/-- Frame-grounded adequacy: given an explicit realizing `Frame` (`w.Realizes std x`),
    an inhabited start state (`Inhabits (w.M.denotes ρ x.start)`), and equational soundness
    of `koreEvalExpr` in `w.M`, every source evaluation `evalPure e = some v` yields a
    non-empty denotation of `encodePureVal v` in `w.M`. -/
theorem pure_adequacy_in_frame {std : Standard} {x : Request}
    {w : Frame} {ρ : Valuation w.M} {e : PureExpr} {v : PureVal}
    (_hw : w.Realizes std x)
    (startEq : x.start = compilePureExpr e)
    (live : Inhabits (w.M.denotes ρ x.start))
    (eqSound : ∀ p q, KoreEvalRel p q →
      SameRegion (w.M.denotes ρ p) (w.M.denotes ρ q))
    (h : PureEvalRel e v) :
    Inhabits (w.M.denotes ρ (encodePureVal v)) := by
  obtain ⟨y, hy⟩ := live
  rw [startEq] at hy
  exact ⟨y, (eqSound _ _ (pure_forward_sim h) y).mp hy⟩

end KayoBridge.EqModel
