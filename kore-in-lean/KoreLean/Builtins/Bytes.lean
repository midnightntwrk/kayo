import KoreLean.Builtins.ScalarProof.Tokens
import KoreLean.Builtins.BytesCodec
import Init.Data.Array.Lemmas

/-! Literal arguments of arbitrary arity. The mathematical profile specifies
    how a tuple of domain elements is represented by a list of model values.
    Decoders separately establish the denotation of a list of KORE patterns. -/

namespace KoreLean.Builtin.Literal

structure Codec (d : Domain) where
  read : String → Option d.Carrier
  write : d.Carrier → String
  parsed : ∀ t x, read t = some x → Scalar.Spells d t x
  written : ∀ x, Scalar.Spells d (write x) x

structure Profile where
  Args : Type
  supports : Signature → Model → Prop
  represents : Signature → (M : Model) → List KSort → Args → List M.Val → Prop

def Profile.nil : Profile where
  Args := Unit
  supports := fun _ _ => True
  represents := fun _ _ ts _ xs => ts = [] ∧ xs = []

def Profile.cons (d : Domain) (p : Profile) : Profile where
  Args := d.Carrier × p.Args
  supports := fun sig M => Interprets d sig M ∧ p.supports sig M
  represents := fun sig M ts a xs =>
    ∃ (s : KSort) (ss : List KSort) (r : Representation d M s) (ys : List M.Val),
      ts = s :: ss ∧ domainName? sig s = some d.hook ∧
      xs = r.encode a.1 :: ys ∧ p.represents sig M ss a.2 ys

/-- The profile refers to the operation's declared argument sorts. The
    check at call formation is what links them to the concrete operands. -/
structure Decoder (p : Profile) where
  read : Signature → List Pat → Option p.Args
  sound : ∀ (sig : Signature) (M : Model), p.supports sig M →
    ∀ (ps : List Pat) (ts : List KSort), ps.map sig.result? = ts.map some → ts.all (sig.sortOK []) = true →
    ∀ a, read sig ps = some a →
    ∃ xs, p.represents sig M ts a xs ∧
      ∀ (ρ : Valuation M) ys, M.denoteArgs KSort.var ρ ps ys ↔ xs = ys

namespace Decoder

open CheckedCall

def nil : Decoder .nil where
  read := fun _ ps => match ps with
    | [] => some ()
    | _ => none
  sound := by
    intro sig M _ ps ts eq _ a ok
    cases ps with
    | nil =>
      cases ts with
      | nil => exact ⟨[], ⟨rfl, rfl⟩, fun _ _ => eq_comm⟩
      | cons => simp at eq
    | cons => contradiction

variable {d : Domain} {p : Profile}

def readCons (codec : Codec d) (tail : Decoder p) (sig : Signature) :
    List Pat → Option (d.Carrier × p.Args)
  | .dv s t :: ps => do
    guard (domainName? sig s == some d.hook)
    let x ← codec.read t
    let xs ← tail.read sig ps
    return (x, xs)
  | _ => none

def cons (codec : Codec d) (tail : Decoder p) : Decoder (.cons d p) where
  read := readCons codec tail
  sound := by
    intro sig M support ps ts eq typed a ok
    change Interprets d sig M ∧ p.supports sig M at support
    change readCons codec tail sig ps = some a at ok
    cases ps with
    | nil => contradiction
    | cons pat ps =>
      cases pat with
      | dv s t =>
        cases ts with
        | nil => simp at eq
        | cons u us =>
          change some s :: ps.map sig.result? = some u :: us.map some at eq
          obtain ⟨same, rest⟩ := List.cons.inj eq
          have su := Option.some.inj same
          subst u
          obtain ⟨hs, hus⟩ := Bool.and_eq_true_iff.mp typed
          rw [readCons] at ok
          obtain ⟨name, ok⟩ := guard_some ok
          obtain ⟨x, hx, ok⟩ := bind_some ok
          obtain ⟨xs, hxs, result⟩ := bind_some ok
          have pair : (x, xs) = a := Option.some.inj result
          subst a
          obtain ⟨r⟩ := support.1 s hs (eq_of_beq name)
          obtain ⟨vs, rep, vals⟩ := tail.sound sig M support.2 ps us rest hus xs hxs
          refine ⟨r.encode x :: vs, ⟨s, us, r, vs, rfl, eq_of_beq name, rfl, rep⟩, ?_⟩
          intro ρ ys
          have head := (codec.parsed t x hx).denotes r ρ
          rw [Model.denoteArgs]
          constructor
          · rintro ⟨v, ws, rfl, hv, hw⟩
            rw [(head v).mp hv, (vals ρ ws).mp hw]
          · rintro rfl
            exact ⟨_, _, rfl, (head _).mpr rfl, (vals ρ _).mpr rfl⟩
      | _ => contradiction

end Decoder
end KoreLean.Builtin.Literal

namespace KoreLean.Builtin.Literal

/-- Operation graphs refer only to mathematical arguments and values.
    Graph emptiness is reserved for operations specified to be undefined. -/
structure Spec (p : Profile) (d : Domain) where
  key : String
  graph : p.Args → d.Carrier → Prop

variable {p : Profile} {d : Domain} {T : Signature → Theory}

def Spec.Law (spec : Spec p d) (sig : Signature) (M : Model) : Prop :=
  ∀ decl f, Declared sig decl f → hookName? decl.attrs = some spec.key →
    domainName? sig f.result = some d.hook →
    ∀ (r : Representation d M f.result) a xs, p.represents sig M f.args a xs →
    ∀ z, M.rel f.head xs z ↔ ∃ v, spec.graph a v ∧ r.encode v = z

structure Entry (T : Signature → Theory) where
  key : String
  run : Signature → Call → Result
  correct : ∀ sig M, T sig M → ∀ c, CheckedCall sig c → c.key = key →
    ∀ ρ, CorrectResult M ρ c (run sig c)

def evaluate (reader : Decoder p) (out : Codec d) (compute : p.Args → Option d.Carrier)
    (sig : Signature) (c : Call) : Result :=
  if domainName? sig c.op.result = some d.hook then
    match reader.read sig c.args with
    | none => .unknown
    | some a =>
      match compute a with
      | none => .undefined
      | some v => .value (.dv c.op.result (out.write v))
  else .unknown

/-- One soundness proof shared by total and partial graphs of all arities.
    Neither input rejection nor an output profile mismatch asserts emptiness. -/
def Spec.entry (spec : Spec p d) (reader : Decoder p) (out : Codec d)
    (compute : p.Args → Option d.Carrier)
    (correct : ∀ a v, compute a = some v ↔ spec.graph a v)
    (models : ∀ sig M, T sig M → spec.Law sig M ∧ p.supports sig M ∧ Interprets d sig M) :
    Entry T where
  key := spec.key
  run := evaluate reader out compute
  correct := by
    intro sig M laws c checked key ρ
    obtain ⟨law, support, output⟩ := models sig M laws
    unfold evaluate
    split
    next ho =>
      cases read : reader.read sig c.args with
      | none => exact True.intro
      | some a =>
        obtain ⟨xs, rep, vals⟩ := reader.sound sig M support c.args c.op.args
          checked.profile checked.operands a read
        obtain ⟨r⟩ := output _ checked.output ho
        obtain ⟨decl, present, attr⟩ := checked.symbol
        rw [key] at attr
        have rel := law decl _ present attr ho r a xs rep
        have graph : ∀ z, M.denotes ρ (.app c.op.head c.args) z ↔
            ∃ v, compute a = some v ∧ r.encode v = z := by
          intro z
          rw [Model.denotes, Model.denote, Head.subst_id]
          constructor
          · rintro ⟨ys, hy, hz⟩
            rw [← (vals ρ ys).mp hy] at hz
            obtain ⟨v, hv, enc⟩ := (rel z).mp hz
            exact ⟨v, (correct a v).mpr hv, enc⟩
          · rintro ⟨v, hv, enc⟩
            exact ⟨xs, (vals ρ xs).mpr rfl, (rel z).mpr ⟨v, (correct a v).mp hv, enc⟩⟩
        simp only
        cases result : compute a with
        | none =>
          rintro ⟨z, hz⟩
          obtain ⟨_, impossible, _⟩ := (graph z).mp hz
          rw [result] at impossible
          contradiction
        | some v =>
          intro z
          refine (graph z).trans (Iff.trans ?_ ((out.written v).denotes r ρ z).symm)
          constructor
          · rintro ⟨w, hw, enc⟩
            rw [Option.some.inj (hw.symm.trans result)] at enc
            exact enc
          · exact fun enc => ⟨v, result, enc⟩
    next => exact True.intro

def dispatch (entries : List (Entry T)) : Host := fun sig _ c =>
  match entries.find? (fun e => c.key == e.key) with
  | none => .unknown
  | some e => e.run sig c

theorem dispatch_sound (index : ∀ sig M, T sig M → HookIndex sig)
    (entries : List (Entry T)) :
    (Plugin.mk (fun sig _ => T sig) (dispatch entries)).Sound := by
  intro sig readings choice selected M sorted laws h ps c ok ρ typed
  have checked := CheckedCall.of_call (index sig M laws) ok
  change CorrectResult M ρ c (dispatch entries sig readings c)
  unfold dispatch
  cases found : entries.find? (fun e => c.key == e.key) with
  | none => exact True.intro
  | some e =>
    have key := List.find?_some found
    exact e.correct sig M laws c checked (eq_of_beq key) ρ

end KoreLean.Builtin.Literal

/-! Finite sequences at BYTES.Bytes. t720 gives the four total operations.
    t177 establishes the half-open valid index range and the #False
    cases for get and update. t520 permits a substring ending at size,
    including the empty span at size. Indices here are Int, never MInt. -/

namespace KoreLean.Builtin.Bytes

open Literal

def contents (bs : ByteArray) : List UInt8 := bs.data.toList

abbrev unary : Profile := .cons domain .nil
abbrev pair : Profile := .cons domain unary
abbrev indexed : Profile := .cons domain (.cons integers .nil)
abbrev ranged : Profile := .cons domain (.cons integers (.cons integers .nil))

def emptySpec : Spec .nil domain :=
  ⟨"BYTES.empty", fun _ v => contents v = []⟩

def lengthSpec : Spec unary integers :=
  ⟨"BYTES.length", fun a n => n = Int.ofNat (contents a.1).length⟩

def reverseSpec : Spec unary domain :=
  ⟨"BYTES.reverse", fun a v => contents v = (contents a.1).reverse⟩

def concatSpec : Spec pair domain :=
  ⟨"BYTES.concat", fun a v => contents v = contents a.1 ++ contents a.2.1⟩

def getGraph (x : ByteArray) (i v : Int) : Prop :=
  0 ≤ i ∧ ∃ b, (contents x)[i.toNat]? = some b ∧ v = Int.ofNat b.toNat

def getSpec : Spec indexed integers :=
  ⟨"BYTES.get", fun a => getGraph a.1 a.2.1⟩

def updateGraph (x : ByteArray) (i v : Int) (y : ByteArray) : Prop :=
  (0 ≤ i ∧ i < Int.ofNat (contents x).length ∧ 0 ≤ v ∧ v < 256) ∧
    contents y = (contents x).set i.toNat (UInt8.ofNat v.toNat)

def updateSpec : Spec ranged domain :=
  ⟨"BYTES.update", fun a => updateGraph a.1 a.2.1 a.2.2.1⟩

def substrGraph (x : ByteArray) (i j : Int) (y : ByteArray) : Prop :=
  (0 ≤ i ∧ i ≤ j ∧ j ≤ Int.ofNat (contents x).length) ∧
    contents y = (contents x).extract i.toNat j.toNat

def substrSpec : Spec ranged domain :=
  ⟨"BYTES.substr", fun a => substrGraph a.1 a.2.1 a.2.2.1⟩

/-- Specified in terms of sequences, independently of array algorithms. -/
structure Laws (sig : Signature) (M : Model) : Prop where
  index : HookIndex sig
  byteValues : Interprets domain sig M
  ints : Interprets integers sig M
  empty : emptySpec.Law sig M
  length : lengthSpec.Law sig M
  reverse : reverseSpec.Law sig M
  concat : concatSpec.Law sig M
  get : getSpec.Law sig M
  update : updateSpec.Law sig M
  substr : substrSpec.Law sig M

def reverse (x : ByteArray) : ByteArray := ⟨x.data.reverse⟩

def get (x : ByteArray) (i : Int) : Option Int :=
  if 0 ≤ i then x.data[i.toNat]?.map (fun b => Int.ofNat b.toNat) else none

def update (x : ByteArray) (i v : Int) : Option ByteArray :=
  if 0 ≤ i ∧ i < Int.ofNat x.size ∧ 0 ≤ v ∧ v < 256 then
    some (x.set! i.toNat (UInt8.ofNat v.toNat))
  else none

def substr (x : ByteArray) (i j : Int) : Option ByteArray :=
  if 0 ≤ i ∧ i ≤ j ∧ j ≤ Int.ofNat x.size then
    some (x.extract i.toNat j.toNat)
  else none

theorem some_iff (x y : ByteArray) : some x = some y ↔ contents y = contents x := by
  constructor
  · intro h
    exact congrArg contents (Option.some.inj h).symm
  · intro h
    exact congrArg some (ByteArray.ext (Array.toList_inj.mp h.symm))

theorem length_iff (x : ByteArray) (v : Int) :
    some (Int.ofNat x.size) = some v ↔ v = Int.ofNat (contents x).length := by
  rw [Option.some.injEq, contents, Array.length_toList, ByteArray.size_data]
  exact eq_comm

theorem reverse_iff (x y : ByteArray) :
    some (reverse x) = some y ↔ contents y = (contents x).reverse := by
  rw [some_iff]
  exact iff_of_eq (congrArg (fun l => contents y = l) (Array.toList_reverse (xs := x.data)))

theorem concat_iff (x y z : ByteArray) :
    some (x ++ y) = some z ↔ contents z = contents x ++ contents y := by
  rw [some_iff]
  simp only [contents, ByteArray.toList_data_append]

theorem get_iff (x : ByteArray) (i v : Int) : get x i = some v ↔ getGraph x i v := by
  unfold get getGraph
  by_cases ok : 0 ≤ i
  · rw [ite_eq_left ok, and_iff_right ok, Option.map_eq_some_iff, contents, Array.getElem?_toList]
    constructor
    · rintro ⟨b, hb, eq⟩
      exact ⟨b, hb, eq.symm⟩
    · rintro ⟨b, hb, eq⟩
      exact ⟨b, hb, eq.symm⟩
  · simp [ok]

theorem update_iff (x : ByteArray) (i v : Int) (y : ByteArray) :
    update x i v = some y ↔ updateGraph x i v y := by
  unfold update updateGraph
  have len : (contents x).length = x.size := rfl
  rw [len]
  split
  next ok =>
    rw [and_iff_right ok, some_iff]
    cases x
    simp only [contents, ByteArray.set!, Array.toList_set!]
  next invalid =>
    constructor
    · intro h
      contradiction
    · intro h
      exact False.elim (invalid h.1)

theorem substr_iff (x : ByteArray) (i j : Int) (y : ByteArray) :
    substr x i j = some y ↔ substrGraph x i j y := by
  unfold substr substrGraph
  have len : (contents x).length = x.size := rfl
  rw [len]
  split
  next ok =>
    rw [and_iff_right ok, some_iff]
    simp only [contents, ByteArray.data_extract, Array.toList_extract]
  next invalid =>
    constructor
    · intro h
      contradiction
    · intro h
      exact False.elim (invalid h.1)

end KoreLean.Builtin.Bytes

namespace KoreLean.Builtin

namespace Bytes

open Literal

def codec : Codec domain where
  read := decode
  write := encode
  parsed := fun _ _ ok => spells ok
  written := fun bs => spells (decode_encode bs)

def intCodec : Codec integers where
  read := intToken?
  write := fun n => toString (n : Int)
  parsed := fun _ _ ok => .int ok
  written := fun n => .printInt n

def one : Decoder unary := .cons codec .nil
def two : Decoder pair := .cons codec one
def atIndex : Decoder indexed := .cons codec (.cons intCodec .nil)
def range : Decoder ranged := .cons codec (.cons intCodec (.cons intCodec .nil))

/-- This table contains only settled graphs. In particular, unknown
    BYTES.padLeft and BYTES.padRight retain t181's open padding choice.
    MInt variants, encoding names and byte-order arguments require
    additional profiles. No active reading is inferred from backend behavior. -/
def entries : List (Entry Laws) :=
  [emptySpec.entry (T := Laws) .nil codec (fun _ => some ByteArray.empty)
     (fun _ v => some_iff ByteArray.empty v)
     (fun _ _ h => ⟨h.empty, trivial, h.byteValues⟩),
   lengthSpec.entry (T := Laws) one intCodec (fun a => some (Int.ofNat (ByteArray.size a.1)))
     (fun a v => length_iff a.1 v)
     (fun _ _ h => ⟨h.length, ⟨h.byteValues, trivial⟩, h.ints⟩),
   reverseSpec.entry (T := Laws) one codec (fun a => some (reverse a.1))
     (fun a v => reverse_iff a.1 v)
     (fun _ _ h => ⟨h.reverse, ⟨h.byteValues, trivial⟩, h.byteValues⟩),
   concatSpec.entry (T := Laws) two codec (fun a => some (ByteArray.append a.1 a.2.1))
     (fun a v => concat_iff a.1 a.2.1 v)
     (fun _ _ h => ⟨h.concat, ⟨h.byteValues, h.byteValues, trivial⟩, h.byteValues⟩),
   getSpec.entry (T := Laws) atIndex intCodec (fun a => get a.1 a.2.1)
     (fun a v => get_iff a.1 a.2.1 v)
     (fun _ _ h => ⟨h.get, ⟨h.byteValues, h.ints, trivial⟩, h.ints⟩),
   updateSpec.entry (T := Laws) range codec (fun a => update a.1 a.2.1 a.2.2.1)
     (fun a v => update_iff a.1 a.2.1 a.2.2.1 v)
     (fun _ _ h => ⟨h.update, ⟨h.byteValues, h.ints, h.ints, trivial⟩, h.byteValues⟩),
   substrSpec.entry (T := Laws) range codec (fun a => substr a.1 a.2.1 a.2.2.1)
     (fun a v => substr_iff a.1 a.2.1 a.2.2.1 v)
     (fun _ _ h => ⟨h.substr, ⟨h.byteValues, h.ints, h.ints, trivial⟩, h.byteValues⟩)]

end Bytes

def bytesHost : Host := Literal.dispatch Bytes.entries

def bytesPlugin : Plugin := ⟨fun sig _ => Bytes.Laws sig, bytesHost⟩

theorem bytesPlugin_sound : bytesPlugin.Sound :=
  Literal.dispatch_sound (T := Bytes.Laws) (fun _ _ h => h.index) Bytes.entries

end KoreLean.Builtin
