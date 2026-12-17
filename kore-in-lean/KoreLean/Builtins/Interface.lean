import KoreLean.Semantics.Domains
import KoreLean.Theory.Presentation
import Std.Data.String.ToInt
import Init.Data.Nat.ToString
import Init.Data.Int.ToString
import Init.Data.String.Lemmas.Pattern.Find.Char

namespace KoreLean.Builtin

/-- Typed graph for binary operations, independent of any executable codec. -/
structure BinarySpec (a b c : Domain) where
  key : String
  graph : a.Carrier → b.Carrier → c.Carrier → Prop

def BinarySpec.Realized {a b c : Domain} (spec : BinarySpec a b c)
    (M : Model) (h : Head) {s t u : KSort}
    (ra : Representation a M s) (rb : Representation b M t) (rc : Representation c M u) : Prop :=
  ∀ x y z, M.rel h [ra.encode x, rb.encode y] z ↔
    ∃ v, spec.graph x y v ∧ rc.encode v = z

structure Call where
  key : String
  op : Operation
  args : List Pat
  deriving Inhabited, Repr, BEq

/-- t405(2) also applies to an ordinary symbol. The signature index
    includes aliases. Only a hooked-symbol keyword licenses the fast
    path without a membership check on the source symbol declarations. -/
def hookSource (sig : Signature) (name : String) (d : SymbolDecl) : Bool :=
  d.hooked || (d.name == name && decide (d ∈ sig.declarations))

def call? (sig : Signature) (h : Head) (ps : List Pat) : Option Call := do
  let d ← sig.symbols[h.name]?
  let key ← hookName? d.attrs
  guard (hookSource sig h.name d)
  let (args, out) ← sig.profile? h
  guard (h.sorts.all (sig.sortOK []) && args.all (sig.sortOK []) && sig.sortOK [] out)
  guard (ps.map sig.result? == args.map some)
  return ⟨key, ⟨h, args, out⟩, ps⟩

inductive Result where
  | value (p : Pat)
  | singleton (p : Pat)
  | undefined
  | unknown
  deriving Inhabited, Repr, BEq

abbrev Host := Signature → Readings → Call → Result

def fallback (a b : Host) : Host := fun sig r c =>
  match a sig r c with
  | .unknown => b sig r c
  | result => result

/-- T6 is a contract on the plugin. An unsupported argument is never evidence
    of undefinedness. The spec also constrains silent inputs to total operations. -/
structure Plugin where
  spec : Signature → Choice → Theory
  host : Host

def CorrectResult (M : Model) (ρ : Valuation M) (c : Call) : Result → Prop
  | .value p => SameRegion (M.denotes ρ (.app c.op.head c.args)) (M.denotes ρ p)
  | .singleton p =>
    SameRegion (M.denotes ρ (.app c.op.head c.args)) (M.denotes ρ p) ∧
    ∃ z, ∀ y, M.denotes ρ (.app c.op.head c.args) y ↔ y = z
  | .undefined => ¬ Inhabits (M.denotes ρ (.app c.op.head c.args))
  | .unknown => True

def Plugin.Sound (p : Plugin) : Prop :=
  ∀ sig readings choice, ExtendsReadings choice readings →
  ∀ M, M.Sorted sig → p.spec sig choice M →
  ∀ h args c, call? sig h args = some c →
  ∀ ρ : Valuation M, ρ.Sorted sig KSort.var → CorrectResult M ρ c (p.host sig readings c)

def Plugin.combine (a b : Plugin) : Plugin :=
  ⟨fun sig choice M => a.spec sig choice M ∧ b.spec sig choice M, fallback a.host b.host⟩

theorem Plugin.combine_sound {a b : Plugin} (ha : a.Sound) (hb : b.Sound) :
    (a.combine b).Sound := by
  intro sig r choice hc M hm hs h args c hcall ρ hρ
  have h₁ := ha sig r choice hc M hm hs.1 h args c hcall ρ hρ
  have h₂ := hb sig r choice hc M hm hs.2 h args c hcall ρ hρ
  change CorrectResult M ρ c (fallback a.host b.host sig r c)
  unfold fallback
  cases he : a.host sig r c with
  | unknown => exact h₂
  | undefined => rw [he] at h₁; exact h₁
  | singleton _ | value _ => rw [he] at h₁; exact h₁

end KoreLean.Builtin

namespace KoreLean.Builtin

/-- t405(D) permits a single optional sign. Lean also accepts embedded
    underscores and lacks positive signs, so plain String.toInt? differs. -/
def intToken? (t : String) : Option Int :=
  if t.contains '_' then none
  else match t.toInt? with
    | some n => some n
    | none => do
      let digits ← t.dropPrefix? '+'
      return Int.ofNat (← digits.toNat?)

theorem intToken?_repr (n : Int) : intToken? (toString n) = some n := by
  have clean : ¬ n.repr.contains '_' = true := by
    rw [String.contains_char_eq, decide_eq_true_eq, Int.repr_eq_ite]
    split <;> simp [Nat.toList_repr]
  rw [Int.toString_eq_repr, intToken?, ite_eq_right clean, Int.toInt?_repr]

abbrev integers : Domain := ⟨"INT.Int", Int, fun t n => intToken? t = some n⟩
abbrev strings : Domain := ⟨"STRING.String", String, fun t v => t = v⟩

def bytes (decode : String → Option ByteArray) : Domain :=
  ⟨"BYTES.Bytes", ByteArray, fun t v => decode t = some v⟩

/-- Exact dyadic representation. Precision, exponent width and rounding are
    part of a Float plugin, so no assumption about the host FPU enters the core. -/
inductive FPValue where
  | finite (negative : Bool) (significand : Nat) (exponent : Int)
  | infinity (negative : Bool)
  | nan
  deriving Inhabited, Repr, DecidableEq

structure FPNumber where
  precision : Nat
  exponentBits : Nat
  value : FPValue
  deriving Inhabited, Repr, DecidableEq

def floats (valid : FPNumber → Prop) (token : String → FPNumber → Prop) : Domain :=
  ⟨"FLOAT.Float", {x : FPNumber // valid x}, fun t v => token t v.val⟩

abbrev collection (key : String) (α : Type) : Domain := ⟨key, α, fun _ _ => False⟩

abbrev lists (α : Type) : Domain := collection "LIST.List" (List α)

abbrev FiniteSet (α : Type) := {p : Region α // ∃ xs : List α, ∀ x, p x ↔ x ∈ xs}

abbrev sets (α : Type) : Domain := collection "SET.Set" (FiniteSet α)

abbrev FiniteMap (α β : Type) :=
  {f : α → Option β // ∃ keys : List α, ∀ k, f k ≠ none → k ∈ keys}

abbrev maps (α β : Type) : Domain := collection "MAP.Map" (FiniteMap α β)

structure Interval (α : Type) where
  lo : α
  hi : α

def Interval.contains {α : Type} (lt : α → α → Prop) (i : Interval α) (x : α) : Prop :=
  ¬ lt x i.lo ∧ lt x i.hi

/-- Distinct keys are disjoint, nonempty half-open intervals. -/
structure RangeMap (α β : Type) (lt : α → α → Prop) where
  data : FiniteMap (Interval α) β
  ordered : ∀ i, data.val i ≠ none → lt i.lo i.hi
  apart : ∀ i j, data.val i ≠ none → data.val j ≠ none →
    ∀ x, i.contains lt x → j.contains lt x → i = j

abbrev rangeMaps (α β : Type) (lt : α → α → Prop) : Domain :=
  collection "RANGEMAP.RangeMap" (RangeMap α β lt)

def addSpec : BinarySpec integers integers integers := ⟨"INT.add", fun x y z => z = x + y⟩
def andSpec : BinarySpec booleans booleans booleans := ⟨"BOOL.and", fun x y z => z = (x && y)⟩
def concatSpec : BinarySpec strings strings strings :=
  ⟨"STRING.concat", fun x y z => z = x ++ y⟩

def appendSpec (α : Type) : BinarySpec (lists α) (lists α) (lists α) :=
  ⟨"LIST.concat", fun xs ys zs => zs = xs ++ ys⟩

def unionSpec (α : Type) : BinarySpec (sets α) (sets α) (sets α) :=
  ⟨"SET.concat", fun a b c => ∀ x, c.val x ↔ a.val x ∨ b.val x⟩

def lookupSpec (α β : Domain) : BinarySpec (maps α.Carrier β.Carrier) α β :=
  ⟨"MAP.lookup", fun m k v => m.val k = some v⟩

def rangeLookupSpec (α β : Domain) (lt : α.Carrier → α.Carrier → Prop) :
    BinarySpec (rangeMaps α.Carrier β.Carrier lt) α β :=
  ⟨"RANGEMAP.lookup", fun m k v => ∃ i, i.contains lt k ∧ m.data.val i = some v⟩

end KoreLean.Builtin

namespace KoreLean.Builtin

inductive Division where
  | tdiv | tmod | ediv | emod
  deriving Repr, DecidableEq, Inhabited

namespace Division

def ofKey? : String → Option Division
  | "INT.tdiv" => some .tdiv
  | "INT.tmod" => some .tmod
  | "INT.ediv" => some .ediv
  | "INT.emod" => some .emod
  | _ => none

/-- A partial graph. Lean's totalization at zero is outside the graph. -/
def spec : Division → BinarySpec integers integers integers
  | .tdiv => ⟨"INT.tdiv", fun x y z => y ≠ 0 ∧ z = Int.tdiv x y⟩
  | .tmod => ⟨"INT.tmod", fun x y z => y ≠ 0 ∧ z = Int.tmod x y⟩
  | .ediv => ⟨"INT.ediv", fun x y z => y ≠ 0 ∧ z = Int.ediv x y⟩
  | .emod => ⟨"INT.emod", fun x y z => y ≠ 0 ∧ z = Int.emod x y⟩

def eval (op : Division) (x y : Int) : Option Int :=
  if y = 0 then none else
    some (match op with
      | .tdiv => x.tdiv y
      | .tmod => x.tmod y
      | .ediv => x.ediv y
      | .emod => x.emod y)

theorem eval_iff (op : Division) (x y v : Int) :
    op.eval x y = some v ↔ op.spec.graph x y v := by
  cases op <;> by_cases h : y = 0 <;> simp [eval, spec, h, eq_comm]

theorem graph_iff {M : Model} {h : Head} {s t u : KSort}
    {ra : Representation integers M s} {rb : Representation integers M t}
    {rc : Representation integers M u} (op : Division)
    (law : op.spec.Realized M h ra rb rc) (x y : Int) (z : M.Val) :
    M.rel h [ra.encode x, rb.encode y] z ↔
      ∃ v, op.eval x y = some v ∧ rc.encode v = z := by
  rw [law x y z]
  simp only [eval_iff]

theorem zero_undefined {M : Model} {h : Head} {s t u : KSort}
    {ra : Representation integers M s} {rb : Representation integers M t}
    {rc : Representation integers M u} (op : Division)
    (law : op.spec.Realized M h ra rb rc) (x : Int) :
    ¬ Inhabits (M.rel h [ra.encode x, rb.encode 0]) := by
  rintro ⟨z, hz⟩
  obtain ⟨v, hv, _⟩ := (graph_iff op law x 0 z).mp hz
  simp [eval] at hv

/-- Unknown input is recoverable by a different plugin. A recognized
    operation on two valid tokens with a zero divisor is genuinely empty. -/
def call? (sig : Signature) (c : Call) : Option Result := do
  let op ← ofKey? c.key
  let [.dv s a, .dv t b] := c.args | none
  guard (c.op.args == [s,t])
  guard (domainName? sig s == some "INT.Int" && domainName? sig t == some "INT.Int" &&
    domainName? sig c.op.result == some "INT.Int")
  let x ← intToken? a
  let y ← intToken? b
  match op.eval x y with
  | none => return .undefined
  | some z => return .value (.dv c.op.result (toString z))

end Division
end KoreLean.Builtin

namespace KoreLean.Builtin

/-- The specification follows the declared hook, never a symbol's spelling.
    Distinct object sorts can be representations of the same builtin domain. -/
def BinarySpec.Law {a b c : Domain} (spec : BinarySpec a b c)
    (sig : Signature) (M : Model) : Prop :=
  ∀ d f, Declared sig d f → hookName? d.attrs = some spec.key →
  ∀ s t, f.args = [s,t] →
    domainName? sig s = some a.hook → domainName? sig t = some b.hook →
    domainName? sig f.result = some c.hook →
    ∀ (ra : Representation a M s) (rb : Representation b M t)
      (rc : Representation c M f.result), spec.Realized M f.head ra rb rc

def intArithmetic : List (BinarySpec integers integers integers) :=
  [addSpec, ⟨"INT.sub", fun x y z => z = x - y⟩, ⟨"INT.mul", fun x y z => z = x * y⟩]

def intPredicates : List (BinarySpec integers integers booleans) :=
  [⟨"INT.eq", fun x y z => z = true ↔ x = y⟩,
   ⟨"INT.ne", fun x y z => z = true ↔ x ≠ y⟩,
   ⟨"INT.lt", fun x y z => z = true ↔ x < y⟩,
   ⟨"INT.le", fun x y z => z = true ↔ x ≤ y⟩,
   ⟨"INT.gt", fun x y z => z = true ↔ x > y⟩,
   ⟨"INT.ge", fun x y z => z = true ↔ x ≥ y⟩]

def boolOperations : List (BinarySpec booleans booleans booleans) :=
  [andSpec, ⟨"BOOL.or", fun x y z => z = true ↔ x = true ∨ y = true⟩,
   ⟨"BOOL.xor", fun x y z => z = true ↔ x ≠ y⟩,
   ⟨"BOOL.ne", fun x y z => z = true ↔ x ≠ y⟩,
   ⟨"BOOL.eq", fun x y z => z = true ↔ x = y⟩,
   ⟨"BOOL.implies", fun x y z => z = true ↔ (x = true → y = true)⟩]

def stringEq : BinarySpec strings strings booleans :=
  ⟨"STRING.eq", fun x y z => z = true ↔ x = y⟩

/-- The symbol table is an index into the source. Hand-written signatures
    must justify hooked entries just as signatures built from text do. -/
def HookIndex (sig : Signature) : Prop :=
  ∀ n d, sig.symbols[n]? = some d → d.hooked = true →
    d ∈ sig.declarations ∧ d.name = n

structure ScalarLaws (sig : Signature) (M : Model) : Prop where
  index : HookIndex sig
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  texts : Interprets strings sig M
  arithmetic : ∀ op ∈ intArithmetic, op.Law sig M
  division : ∀ op : Division, op.spec.Law sig M
  comparisons : ∀ op ∈ intPredicates, op.Law sig M
  logical : ∀ op ∈ boolOperations, op.Law sig M
  concat : concatSpec.Law sig M
  textEq : stringEq.Law sig M
  negate : ∀ d f, Declared sig d f → hookName? d.attrs = some "BOOL.not" →
    f.args = [f.result] → domainName? sig f.result = some booleans.hook →
    ∀ (r : Representation booleans M f.result) (b : Bool) z,
      M.rel f.head [r.encode b] z ↔ r.encode (!b) = z

theorem int_token_iff {M : Model} {s : KSort} (r : Representation integers M s)
    {t : String} {n : Int} (h : intToken? t = some n) (z : M.Val) :
    M.token s t z ↔ r.encode n = z :=
  r.literal_iff (t := t) (v := n) h (fun _ ha => Option.some.inj (Eq.trans (Eq.symm ha) h)) z

theorem int_spellings {M : Model} {s : KSort} (r : Representation integers M s)
    {t u : String} {n : Int} (ht : intToken? t = some n) (hu : intToken? u = some n) :
    SameRegion (M.token s t) (M.token s u) :=
  fun z => (int_token_iff r ht z).trans (int_token_iff r hu z).symm

/-- Eliminate the existential result in a realized graph for a total function. -/
theorem BinarySpec.value_iff {a b c : Domain} {spec : BinarySpec a b c}
    {M : Model} {h : Head} {s t u : KSort}
    {ra : Representation a M s} {rb : Representation b M t} {rc : Representation c M u}
    (law : spec.Realized M h ra rb rc) {x : a.Carrier} {y : b.Carrier} {v : c.Carrier}
    (unique : ∀ w, spec.graph x y w ↔ w = v) (z : M.Val) :
    M.rel h [ra.encode x, rb.encode y] z ↔ rc.encode v = z := by
  rw [law x y z]
  constructor
  · rintro ⟨w, hw, he⟩
    rw [(unique w).mp hw] at he
    exact he
  · exact fun he => ⟨v, (unique v).mpr rfl, he⟩

theorem add_value {M : Model} {h : Head} {s t u : KSort}
    {ra : Representation integers M s} {rb : Representation integers M t}
    {rc : Representation integers M u} (law : addSpec.Realized M h ra rb rc)
    (x y : Int) (z : M.Val) :
    M.rel h [ra.encode x, rb.encode y] z ↔ rc.encode (x + y) = z :=
  BinarySpec.value_iff (spec := addSpec) (x := x) (y := y) law (fun _ => Iff.rfl) z

end KoreLean.Builtin
