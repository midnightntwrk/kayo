import KoreLean.Builtins.Float.Dispatch
import KoreLean.Builtins.Collections.Operations
import KoreLean.Builtins.Float.Unnamed

namespace KoreLean.Builtin.BinaryFloat

open Collections (Named Value)

/-- Describe the data reached by literal patterns. The relation is
    intentionally partial. For instance NaN literals do not enumerate
    every possible NaN, and knowing a literal is a zero need not decide
    its sign. Operation laws quantify over all realizations. -/
structure Interpretation (sig : Signature) (choice : Choice) (M : Model) where
  describes : KSort → FPNumber → M.Val → Prop
  token : ∀ s, sig.sortOK [] s = true → domainName? sig s = some "FLOAT.Float" →
    ∀ t x, Reads choice t x →
    ∃ v, describes s x v ∧ ∀ z, M.token s t z ↔ v = z
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  texts : Interprets strings sig M
  /-- The NaN data of a format. A NaN literal's element need not be all of them. -/
  nans : KSort → Format → M.Val → Prop
  /-- t90, t141, t290. The identity of a literal datum includes its
      format. This law concerns only fixed literal readings, never the
      numerical comparison hook or unnamed NaN results. -/
  identity : observesLiterals sig = true → ∀ s, domainName? sig s = some "FLOAT.Float" →
    ∀ {t u x y}, Reads choice t x → Reads choice u y → Identified choice x → Identified choice y →
    ∀ v w, M.token s t v → M.token s u w → (v = w ↔ x = y)

  /-- t143 observations separate the class of an unnamed result from
      incompatible literals. Neither the sign of zero nor the particular
      NaN within a format is determined by this observation. -/
  classes : observesLiterals sig = true → ∀ s, domainName? sig s = some "FLOAT.Float" →
    (∀ f x v, nans s f v → describes s x v → x.value = .nan ∧ formatOf x = f) ∧
    (∀ f sign x v, describes s (zero f sign) v → describes s x v → zeroValue x.value = true)

variable {sig : Signature} {choice : Choice} {M : Model} {ρ : Valuation M}

/-- Only an operand standing for an unnamed NaN constrains its element. -/
def Spread.Admits (r : Interpretation sig choice M) (s : KSort) : Spread → M.Val → Prop
  | .anyNaN f, v => r.nans s f v
  | _, _ => True

def Interpretation.rep (r : Interpretation sig choice M) (s : KSort) : Data → M.Val → Prop
  | .fp x, v => domainName? sig s = some "FLOAT.Float" ∧ r.describes s x v
  | .int n, v => domainName? sig s = some integers.hook ∧
      ∃ ri : Representation integers M s, ri.encode n = v
  | .bool b, v => domainName? sig s = some booleans.hook ∧
      ∃ rb : Representation booleans M s, rb.encode b = v
  | .text t, v => domainName? sig s = some strings.hook ∧
      ∃ rt : Representation strings M s, rt.encode t = v
  | .spread k, v => domainName? sig s = some "FLOAT.Float" ∧ Spread.Admits r s k v

/-- A spread answer states one value of a class, or no value. -/
def Spread.Holds (r : Interpretation sig choice M) (s : KSort) (h : Head) (vs : List M.Val) :
    Spread → Prop
  | .none => ∀ z, ¬ M.rel h vs z
  | .some => ∃ z, ∀ y, M.rel h vs y ↔ y = z
  | .nan f | .anyNaN f => ∃ z, (∀ y, M.rel h vs y ↔ y = z) ∧ r.nans s f z
  | .zero f => ∃ z, (∀ y, M.rel h vs y ↔ y = z) ∧
      (r.describes s (BinaryFloat.zero f false) z ∨ r.describes s (BinaryFloat.zero f true) z)

/-- What an application states at represented operands. Except for a
    spread answer, the application denotes exactly the represented result. -/
def Settles (r : Interpretation sig choice M) (s : KSort) (h : Head) (vs : List M.Val)
    (v : M.Val) : Data → Prop
  | .spread k => k.Holds r s h vs
  | _ => ∀ z, M.rel h vs z ↔ v = z

inductive Arguments (r : Interpretation sig choice M) :
    List KSort → List Data → List M.Val → Prop where
  | nil : Arguments r [] [] []
  | cons {s x v ss xs vs} : r.rep s x v → Arguments r ss xs vs →
      Arguments r (s :: ss) (x :: xs) (v :: vs)

def Realizes (r : Interpretation sig choice M) : Prop :=
  ∀ h ts out key, Named sig h ts out key →
    ∀ args result, Graph choice key args result →
    ∀ vs, Arguments r ts args vs →
    ∀ v, r.rep out result v → Settles r out h vs v result

structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  index : HookIndex sig
  models : ∃ r : Interpretation sig choice M, Realizes r

def Data.writable (rs : Readings) : Data → Bool
  | .fp x => !zeroValue x.value || rs.contains (zeroSign.key,"written-sign")
  | _ => true

def read? (sig : Signature) (rs : Readings) (s : KSort) (t : String) : Option Data :=
  if domainName? sig s = some "FLOAT.Float" then (parse? rs t).map Data.fp
  else if domainName? sig s = some integers.hook then (intToken? t).map Data.int
  else if domainName? sig s = some booleans.hook then (Scalar.bool? t).map Data.bool
  else if domainName? sig s = some strings.hook then some (.text t)
  else none

def readArgs (sig : Signature) (rs : Readings) : List Pat → Option (List Data)
  | [] => some []
  | .dv s t :: ps => do
    let x ← read? sig rs s t
    let xs ← readArgs sig rs ps
    return x :: xs
  | _ => none

variable {rs : Readings}

theorem read_sound (r : Interpretation sig choice M) (ext : ExtendsReadings choice rs)
    {s : KSort} {t : String} {x : Data} (good : sig.sortOK [] s = true)
    (ok : read? sig rs s t = some x) :
    ∃ v, r.rep s x v ∧ Value M ρ (.dv s t) v := by
  unfold read? at ok
  split at ok
  next floatSort =>
    obtain ⟨a, token, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨v, hv, value⟩ := r.token s good floatSort t a (parse_sound ext token)
    refine ⟨v, ⟨floatSort,hv⟩, ?_⟩
    intro z
    rw [Model.denotes, Model.denote, KSort.subst_id]
    exact value z
  next =>
    split at ok
    next intSort =>
      obtain ⟨n, token, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨ri⟩ := r.ints s good intSort
      exact ⟨_, ⟨intSort,ri,rfl⟩, (Scalar.Spells.int token).denotes ri ρ⟩
    next =>
      split at ok
      next boolSort =>
        obtain ⟨b, token, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨rb⟩ := r.bools s good boolSort
        exact ⟨_, ⟨boolSort,rb,rfl⟩, (Scalar.Spells.bool token).denotes rb ρ⟩
      next =>
        split at ok
        next textSort =>
          cases ok
          obtain ⟨rt⟩ := r.texts s good textSort
          refine ⟨_, ⟨textSort,rt,rfl⟩, ?_⟩
          intro z
          rw [Model.denotes, Model.denote, KSort.subst_id]
          exact rt.tokens t ⟨t, rfl⟩ z |>.trans
            ⟨fun ⟨_, same, eq⟩ => same ▸ eq, fun eq => ⟨t, rfl, eq⟩⟩
        next => contradiction

theorem readArgs_sound (r : Interpretation sig choice M) (ext : ExtendsReadings choice rs)
    (ρ : Valuation M) {ps : List Pat} {ts : List KSort} {xs : List Data}
    (profile : ps.map sig.result? = ts.map some) (valid : ts.all (sig.sortOK []) = true)
    (ok : readArgs sig rs ps = some xs) :
    ∃ vs, Arguments r ts xs vs ∧ ∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ vs = ys := by
  induction ps generalizing ts xs with
  | nil =>
    cases ts with
    | nil =>
      rw [← Option.some.inj ok]
      exact ⟨[], .nil, fun _ => eq_comm⟩
    | cons => simp at profile
  | cons p ps ih =>
    cases p with
    | dv s t =>
      cases ts with
      | nil => simp at profile
      | cons u us =>
        change some s :: ps.map sig.result? = some u :: us.map some at profile
        obtain ⟨head, tail⟩ := List.cons.inj profile
        have same := Option.some.inj head
        subst u
        obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp valid
        rw [readArgs] at ok
        obtain ⟨x, hx, rest⟩ := CheckedCall.bind_some ok
        obtain ⟨ds, ha, result⟩ := CheckedCall.bind_some rest
        have eq : x :: ds = xs := Option.some.inj result
        subst xs
        obtain ⟨v, rep, value⟩ := read_sound (ρ := ρ) r ext hs hx
        obtain ⟨vs, reps, values⟩ := ih tail ht ha
        refine ⟨v :: vs, .cons rep reps, ?_⟩
        intro ys
        rw [Model.denoteArgs]
        constructor
        · rintro ⟨w, ws, rfl, hw, hws⟩
          rw [(value w).mp hw, (values ws).mp hws]
        · rintro rfl
          exact ⟨v, vs, rfl, (value _).mpr rfl, (values _).mpr rfl⟩
    | _ => contradiction

end KoreLean.Builtin.BinaryFloat

namespace KoreLean.Builtin.BinaryFloat

/-- Every graph with a text answer writes a float operand. -/
theorem Graph.textOperand {c : Choice} {key : String} {xs : List Data} {t : String}
    (g : Graph c key xs (.text t)) : ∃ x rest, xs = .fp x :: rest := by
  cases g with
  | special h => cases h
  | conversionOf h => cases h
  | observation h => cases h
  | floatFormat _ => exact ⟨_, _, rfl⟩

theorem Graph.textFloat {sig : Signature} {choice : Choice} {M : Model}
    {r : Interpretation sig choice M} {key : String} {ts : List KSort} {xs : List Data}
    {vs : List M.Val} {t : String} (g : Graph choice key xs (.text t))
    (a : Arguments r ts xs vs) : ∃ s, domainName? sig s = some "FLOAT.Float" := by
  obtain ⟨x, rest, rfl⟩ := g.textOperand
  cases a with
  | cons head _ => exact ⟨_, head.1⟩

end KoreLean.Builtin.BinaryFloat

/-! Positive Float answers, catalogue stage1-kore-in-k-freeze. Sources and results are
    actual KORE domain values. No conversion touches a host float. -/

namespace KoreLean.Builtin

namespace BinaryFloat

def oddPart (fuel m : Nat) (k : Int) : Nat × Int :=
  match fuel with
  | 0 => (m,k)
  | fuel + 1 => if m ≠ 0 ∧ m % 2 = 0 then oddPart fuel (m / 2) (k + 1) else (m,k)

def trimZeros (s : String) : String :=
  let kept := (s.toList.reverse.dropWhile (· = '0')).reverse
  if kept.isEmpty then "0" else String.ofList kept

def plainDecimal (m : Nat) (k : Int) : String :=
  if 0 ≤ k then toString (m * 2 ^ k.toNat) ++ ".0"
  else
    let n := (-k).toNat
    let digits := toString (m * 5 ^ n)
    if digits.length ≤ n then
      "0." ++ trimZeros (String.ofList (List.replicate (n - digits.length) '0') ++ digits)
    else
      let split := digits.length - n
      (digits.take split).toString ++ "." ++ trimZeros (digits.drop split).toString

def scientificDecimal (precision m : Nat) (k : Int) : String :=
  let digits : Int := Int.ofNat (precision * 30103 / 100000 + 6)
  let top := k + Int.ofNat m.log2
  let scale := digits - 1 - (top * 30103).fdiv 100000
  let num := if 0 ≤ k then m * 2 ^ k.toNat else m
  let den := if 0 ≤ k then 1 else 2 ^ (-k).toNat
  let num := if 0 ≤ scale then num * 10 ^ scale.toNat else num
  let den := if 0 ≤ scale then den else den * 10 ^ (-scale).toNat
  let q := num / den
  let twice := 2 * (num % den)
  let q := if den < twice ∨ (den = twice ∧ q % 2 = 1) then q + 1 else q
  let text := toString q
  let exponent := Int.ofNat text.length - 1 - scale
  (text.take 1).toString ++ "." ++ trimZeros (text.drop 1).toString ++ "e" ++ toString exponent

def printFloat (x : FPNumber) : String :=
  let suffix := "p" ++ toString x.precision ++ "x" ++ toString x.exponentBits
  match x.value with
  | .nan => "NaN" ++ suffix
  | .infinity neg => (if neg then "-" else "") ++ "Infinity" ++ suffix
  | .finite neg 0 _ => (if neg then "-" else "") ++ "0.0" ++ suffix
  | .finite neg m k =>
    let sign := if neg then "-" else ""
    let (odd,e) := oddPart m.log2 m k
    let body := if e.natAbs ≤ 24000 then plainDecimal odd e else scientificDecimal x.precision odd e
    sign ++ body ++ suffix

def print : Data → String
  | .fp x => printFloat x
  | .int i => toString i
  | .bool b => toString b
  | .text t => t
  | .spread _ => ""

/-- The writer's coverage can improve independently. Only a token
    checked at the result sort against the certified answer is returned. -/
def emit (sig : Signature) (rs : Readings) (s : KSort) (x : Data) : Result :=
  let t := print x
  if x.writable rs = true ∧ read? sig rs s t = some x then .value (.dv s t) else .unknown

/-- The data one element of a class can be. -/
def classOperand : Spread → Option (List Data)
  | .nan f => some [.spread (.anyNaN f)]
  | .zero f => some [.fp (zero f false),.fp (zero f true)]
  | _ => none

/-- A literal reads as its datum. An application of a FLOAT hook to
    literals whose answer is a NaN or a zero of unstated sign denotes
    one element, which is one of the class's data. -/
def operand (sig : Signature) (rs : Readings) : Pat → Option (List Data)
  | .dv s t => (read? sig rs s t).map fun x => [x]
  | .app h ps =>
    match call? sig h ps with
    | none => none
    | some c =>
      if c.key.startsWith "FLOAT." ∧ ps ≠ [] ∧
          domainName? sig c.op.result = some "FLOAT.Float" then
        match readArgs sig rs ps with
        | none => none
        | some xs =>
          match answer rs c.key xs with
          | some ⟨.spread k,_⟩ => classOperand k
          | _ => none
      else none
  | _ => none

def operands (sig : Signature) (rs : Readings) : List Pat → Option (List (List Data))
  | [] => some []
  | p :: ps => do
    let l ← operand sig rs p
    let ls ← operands sig rs ps
    return l :: ls

def combos : List (List Data) → List (List Data)
  | [] => [[]]
  | l :: ls => l.flatMap fun d => (combos ls).map (d :: ·)

def agrees (rs : Readings) (key : String) (d : Data) (xs : List Data) : Bool :=
  match answer rs key xs with
  | some a => a.val == d
  | none => false

def settle (sig : Signature) (rs : Readings) (c : Call) : Data → Result
  | .spread k =>
    if domainName? sig c.op.result = some "FLOAT.Float" ∧ c.args ≠ [] then
      match k with
      | .none => .undefined
      | .anyNaN _ => .unknown
      | _ => .singleton (.app c.op.head c.args)
    else .unknown
  | d => emit sig rs c.op.result d

/-- Every combination of operand data must give one answer. -/
def run (sig : Signature) (rs : Readings) (c : Call) : Result :=
  match operands sig rs c.args with
  | none => .unknown
  | some ls =>
    match combos ls with
    | [] => .unknown
    | xs :: _ =>
      match answer rs c.key xs with
      | none => .unknown
      | some a =>
        if (combos ls).all (agrees rs c.key a.val) then settle sig rs c a.val else .unknown

def runFast (sig : Signature) (rs : Readings) (c : Call) : Result :=
  match operands sig rs c.args with
  | none => .unknown
  | some ls =>
    match combos ls with
    | [] => .unknown
    | xs :: rest =>
      match answer rs c.key xs with
      | none => .unknown
      | some a =>
        if rest.all (agrees rs c.key a.val) then settle sig rs c a.val else .unknown

@[csimp] theorem run_eq_fast : run = runFast := by
  funext sig rs c
  unfold run runFast
  split
  · rfl
  next ls _ =>
    cases combos ls with
    | nil => rfl
    | cons xs rest =>
      cases h : answer rs c.key xs with
      | none => simp [h]
      | some a => simp [List.all_cons, agrees, h]

variable {sig : Signature} {choice : Choice} {rs : Readings} {M : Model}

theorem mem_combos {l : List Data} {ls : List (List Data)} {d : Data} {ds : List Data}
    (hd : d ∈ l) (hds : ds ∈ combos ls) : d :: ds ∈ combos (l :: ls) := by
  simp only [combos, List.mem_flatMap, List.mem_map]
  exact ⟨d, hd, ds, hds, rfl⟩

theorem Arguments.length {r : Interpretation sig choice M} {ts : List KSort} {xs : List Data}
    {vs : List M.Val} (a : Arguments r ts xs vs) : vs.length = ts.length := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem call_shape {h : Head} {ps : List Pat} {c : Call} (ok : call? sig h ps = some c) :
    c.op.head = h ∧ c.args = ps ∧ sig.result? (.app h ps) = some c.op.result := by
  unfold call? at ok
  obtain ⟨d, _, rest⟩ := CheckedCall.bind_some ok
  obtain ⟨key, _, rest⟩ := CheckedCall.bind_some rest
  obtain ⟨_, rest⟩ := CheckedCall.guard_some rest
  obtain ⟨⟨ts, out⟩, prof, rest⟩ := CheckedCall.bind_some rest
  obtain ⟨_, rest⟩ := CheckedCall.guard_some rest
  obtain ⟨_, result⟩ := CheckedCall.guard_some rest
  have eq : (⟨key, ⟨h, ts, out⟩, ps⟩ : Call) = c := Option.some.inj result
  subst c
  refine ⟨rfl, rfl, ?_⟩
  simp only [Signature.result?, prof, Option.map_some]

/-- The denotation of an application whose operands each denote one element. -/
theorem app_value {ρ : Valuation M} {h : Head} {ps : List Pat} {us : List M.Val}
    (args : ∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ ys = us) (z : M.Val) :
    M.denotes ρ (.app h ps) z ↔ M.rel h us z := by
  rw [Model.denotes, Model.denote, Head.subst_id]
  constructor
  · rintro ⟨ys, hy, hz⟩
    rw [(args ys).mp hy] at hz
    exact hz
  · exact fun hz => ⟨us, (args us).mpr rfl, hz⟩

theorem operand_sound (r : Interpretation sig choice M) (real : Realizes r)
    (index : HookIndex sig) (ext : ExtendsReadings choice rs) (ρ : Valuation M)
    {p : Pat} {t : KSort} {l : List Data} (sorted : sig.result? p = some t)
    (good : sig.sortOK [] t = true) (ok : operand sig rs p = some l) :
    ∃ u, (∀ z, M.denotes ρ p z ↔ z = u) ∧ ∃ d ∈ l, r.rep t d u := by
  cases p with
  | dv s tok =>
    have st : s = t := Option.some.inj sorted
    subst st
    simp only [operand, Option.map_eq_some_iff] at ok
    obtain ⟨x, hx, rfl⟩ := ok
    obtain ⟨v, rep, value⟩ := read_sound (ρ := ρ) r ext good hx
    exact ⟨v, fun z => (value z).trans eq_comm, x, List.mem_singleton_self x, rep⟩
  | app h ps =>
    simp only [operand] at ok
    split at ok
    · contradiction
    next c found =>
      split at ok
      next guard =>
        obtain ⟨_, nonempty, floatSort⟩ := guard
        split at ok
        · contradiction
        next xs read =>
          split at ok
          next k proof answer =>
              have shape := call_shape found
              obtain ⟨hh, hps, hres⟩ := shape
              have checked := CheckedCall.of_call index found
              have tc : c.op.result = t := Option.some.inj (hres.symm.trans sorted)
              rw [← hps] at read
              obtain ⟨vs, reps, values⟩ := readArgs_sound r ext ρ checked.profile
                checked.operands read
              have graph := proof choice ext
              obtain ⟨v, _⟩ : ∃ v, v ∈ vs := by
                rw [← hps] at nonempty
                obtain ⟨q, qs, eq⟩ := List.exists_cons_of_ne_nil nonempty
                obtain ⟨w, ws, rfl, _⟩ : ∃ w ws, vs = w :: ws ∧ True := by
                  have den := (values vs).mpr rfl
                  rw [eq] at den
                  obtain ⟨w, ws, hv, _, _⟩ := den
                  exact ⟨w, ws, hv, trivial⟩
                exact ⟨w, List.mem_cons_self⟩
              have named := Collections.named_for checked rfl rfl rfl
              have den : ∀ z, M.denotes ρ (.app h ps) z ↔ M.rel c.op.head vs z := by
                rw [← hh, ← hps]
                exact app_value (fun ys => (values ys).trans eq_comm)
              cases k with
              | nan f =>
                obtain ⟨z, one, nan⟩ := real _ _ _ _ named xs _ graph vs reps v
                  ⟨floatSort, trivial⟩
                cases ok
                refine ⟨z, fun y => (den y).trans (one y), _, List.mem_singleton_self _, ?_⟩
                rw [← tc]
                exact ⟨floatSort, nan⟩
              | zero f =>
                obtain ⟨z, one, zeros⟩ := real _ _ _ _ named xs _ graph vs reps v
                  ⟨floatSort, trivial⟩
                cases ok
                refine ⟨z, fun y => (den y).trans (one y), ?_⟩
                rw [← tc]
                rcases zeros with pos | neg
                · exact ⟨_, List.mem_cons_self, floatSort, pos⟩
                · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, floatSort, neg⟩
              | _ => contradiction
          · contradiction
      · contradiction
  | _ => contradiction

theorem operands_sound (r : Interpretation sig choice M) (real : Realizes r)
    (index : HookIndex sig) (ext : ExtendsReadings choice rs) (ρ : Valuation M)
    {ps : List Pat} {ts : List KSort} {ls : List (List Data)}
    (profile : ps.map sig.result? = ts.map some) (valid : ts.all (sig.sortOK []) = true)
    (ok : operands sig rs ps = some ls) :
    ∃ us, (∀ ys, M.denoteArgs KSort.var ρ ps ys ↔ ys = us) ∧
      ∃ xs ∈ combos ls, Arguments r ts xs us := by
  induction ps generalizing ts ls with
  | nil =>
    cases ts with
    | nil =>
      cases ok
      exact ⟨[], fun _ => Iff.rfl, [], List.mem_singleton_self _, .nil⟩
    | cons => simp at profile
  | cons p ps ih =>
    cases ts with
    | nil => simp at profile
    | cons t ts =>
      simp only [List.map_cons, List.cons.injEq] at profile
      obtain ⟨ht, hts⟩ := Bool.and_eq_true_iff.mp valid
      simp only [operands] at ok
      obtain ⟨l, hl, rest⟩ := CheckedCall.bind_some ok
      obtain ⟨ls', hls, eq⟩ := CheckedCall.bind_some rest
      cases eq
      obtain ⟨u, hu, d, hd, rep⟩ := operand_sound r real index ext ρ profile.1 ht hl
      obtain ⟨us, hus, ds, hds, reps⟩ := ih profile.2 hts hls
      refine ⟨u :: us, ?_, d :: ds, mem_combos hd hds, .cons rep reps⟩
      intro ys
      rw [Model.denoteArgs]
      constructor
      · rintro ⟨w, ws, rfl, hw, hws⟩
        rw [(hu w).mp hw, (hus ws).mp hws]
      · rintro rfl
        exact ⟨u, us, rfl, (hu u).mpr rfl, (hus us).mpr rfl⟩

theorem agrees_graph {key : String} {d : Data} {xs : List Data}
    (ok : agrees rs key d xs = true) (ext : ExtendsReadings choice rs) :
    Graph choice key xs d := by
  unfold agrees at ok
  split at ok
  next a _ =>
    have same : a.val = d := eq_of_beq ok
    rw [← same]
    exact a.property choice ext
  next => contradiction

theorem run_sound {choice : Choice} {M : Model} {c : Call} {ρ : Valuation M}
    (ext : ExtendsReadings choice rs) (laws : Laws sig choice M) (checked : CheckedCall sig c) :
    CorrectResult M ρ c (run sig rs c) := by
  obtain ⟨r, real⟩ := laws.models
  unfold run
  cases read : operands sig rs c.args with
  | none => exact True.intro
  | some ls =>
    obtain ⟨us, args, xs, mem, reps⟩ := operands_sound r real laws.index ext ρ checked.profile
      checked.operands read
    dsimp only
    split
    · exact True.intro
    next first rest _ =>
      split
      · exact True.intro
      next a _ =>
        split
        next all =>
          have graph := agrees_graph (List.all_eq_true.mp all xs mem) ext
          have named := Collections.named_for checked rfl rfl rfl
          have den := app_value (h := c.op.head) args
          cases d : a.val with
          | spread k =>
            rw [d] at graph
            simp only [settle]
            split
            next out =>
              obtain ⟨floatSort, nonempty⟩ := out
              obtain ⟨v, _⟩ : ∃ v, v ∈ us := by
                obtain ⟨q, qs, eq⟩ := List.exists_cons_of_ne_nil nonempty
                have dens := (args us).mpr rfl
                rw [eq] at dens
                obtain ⟨w, ws, hv, _, _⟩ := dens
                exact ⟨w, hv ▸ List.mem_cons_self⟩
              cases k with
              | none =>
                have settles := real _ _ _ _ named xs _ graph us reps v ⟨floatSort, trivial⟩
                rintro ⟨z, hz⟩
                exact settles z ((den z).mp hz)
              | anyNaN f => exact True.intro
              | some =>
                obtain ⟨z, one⟩ := real _ _ _ _ named xs _ graph us reps v ⟨floatSort, trivial⟩
                exact ⟨fun _ => Iff.rfl, z, fun y => (den y).trans (one y)⟩
              | nan f =>
                obtain ⟨z, one, _⟩ := real _ _ _ _ named xs _ graph us reps v ⟨floatSort, trivial⟩
                exact ⟨fun _ => Iff.rfl, z, fun y => (den y).trans (one y)⟩
              | zero f =>
                obtain ⟨z, one, _⟩ := real _ _ _ _ named xs _ graph us reps v ⟨floatSort, trivial⟩
                exact ⟨fun _ => Iff.rfl, z, fun y => (den y).trans (one y)⟩
            next => exact True.intro
          | _ =>
            rw [d] at graph
            all_goals
              simp only [settle, emit]
              split
              next valid =>
                obtain ⟨v, rep, value⟩ := read_sound (ρ := ρ) r ext checked.output valid.2
                have rel := real _ _ _ _ named xs _ graph us reps v rep
                intro z
                exact (den z).trans ((rel z).trans (value z).symm)
              next => exact True.intro
        · exact True.intro

end BinaryFloat

def floatHost : Host := fun sig rs c =>
  if c.key.startsWith "FLOAT." ∨ c.key = "STRING.string2float" ∨ c.key = "STRING.floatFormat" then
    BinaryFloat.run sig rs c
  else .unknown

def floatPlugin : Plugin := ⟨BinaryFloat.Laws, floatHost⟩

theorem floatPlugin_sound : floatPlugin.Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change BinaryFloat.Laws sig choice M at laws
  change CorrectResult M ρ c (floatHost sig rs c)
  unfold floatHost
  split
  · exact BinaryFloat.run_sound ext laws (CheckedCall.of_call laws.index ok)
  · exact True.intro

end KoreLean.Builtin
