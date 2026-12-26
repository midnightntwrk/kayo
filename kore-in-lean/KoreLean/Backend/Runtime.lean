import KoreLean.Builtins.Equality.Nested
import KoreLean.Builtins.BoolCases
import KoreLean.Builtins.Collections.GuardedChoice
import KoreLean.Builtins.IntegerName
import KoreLean.Builtins.Collections.SingletonKeys
import KoreLean.Builtins.Collections.ListView
import KoreLean.Builtins.Guard
import KoreLean.Builtins.EmptyArgument
import KoreLean.Builtins.Equality.Observed
import KoreLean.Builtins.Equality.KeyAsk
import KoreLean.Builtins.World
import KoreLean.Backend.Collections
import KoreLean.Builtins.Octets
import KoreLean.Builtins.Radix
import KoreLean.Builtins.WordBytes
import KoreLean.Builtins.Buffer
import KoreLean.Builtins.Json
import KoreLean.Builtins.ListUnit
import KoreLean.Builtins.Float.ShiftRatio
import KoreLean.Builtins.Octets.Extent
import KoreLean.Builtins.Vacant
import KoreLean.Builtins.Reflexive
import KoreLean.Builtins.Commuted

namespace KoreLean.Backend

open Builtin

def baseLibrary : Backend :=
  (((collections.extend octetsPlugin).extend radixPlugin).extend wordBytesPlugin).extend
    bufferPlugin

/-- Hosts whose model laws the library hooks already state. -/
def derived : Plugin := Octets.extentPlugin.combine vacantPlugin

theorem derived_sound : derived.Sound :=
  Plugin.combine_sound Octets.extentPlugin_sound vacantPlugin_sound

theorem derived_laws {sig : Signature} {c : Choice} {M : Model}
    (h : baseLibrary.hooks sig c M) : derived.spec sig c M :=
  have bytes : Bytes.Laws sig M := h.1.1.1.1.1.1.1.2.1
  ⟨⟨bytes, h.1.1.1.2.1, h.1.1.1.2.2⟩, bytes, h.1.1.2⟩

def library : Backend where
  hooks := fun sig c M => baseLibrary.hooks sig c M ∧ Rulings.ListLaw sig M
  compile := fun x =>
    (((((baseLibrary.compile x).combine BinaryFloat.shiftPlugin).combine
      (ListUnit.plugin (Equality.prepare x.signature x.readings))).combine derived).combine
      (Reflexive.plugin (Equality.prepare x.signature x.readings))).combine commutedPlugin

/-- Check the written names and the one-key cover before the general
    collection normalizer can return the original call as its answer. -/
def views (cache : Equality.Cache) : Plugin :=
  (Collections.ListView.plugin cache).combine (Collections.SingletonKeys.plugin cache)

@[noinline, nospecialize] private def dispatch (lists sets : Plugin) : Plugin :=
  ⟨(lists.combine sets).spec, fun sig rs c =>
    if c.key = "SET.concat" then sets.host sig rs c else lists.host sig rs c⟩

private def dispatchViews (cache : Equality.Cache) : Plugin :=
  dispatch (Collections.ListView.plugin cache) (Collections.SingletonKeys.plugin cache)

@[csimp] private theorem views_eq_dispatch : views = dispatchViews := by
  funext cache
  unfold views dispatchViews dispatch Plugin.combine
  congr 1
  funext sig rs c
  by_cases set : c.key = "SET.concat"
  · simp [fallback,Collections.ListView.plugin,set]
  · simp only [fallback,Collections.SingletonKeys.plugin,beq_iff_eq,set,ite_false]
    cases (Collections.ListView.plugin cache).host sig rs c <;> rfl

theorem views_sound (cache : Equality.Cache) : (views cache).Sound :=
  Plugin.combine_sound (Collections.ListView.plugin_sound cache) (Collections.SingletonKeys.plugin_sound cache)

/-- A strict call may discard an operand only after carrying its
    existence condition into the rule image. -/
def strictCalls (cache : Equality.Cache) : Plugin :=
  (Guard.plugin cache).combine ((Collections.GuardedChoice.plugin cache).combine BoolCases.plugin)

theorem strictCalls_sound (cache : Equality.Cache) : (strictCalls cache).Sound :=
  Plugin.combine_sound (Guard.plugin_sound cache)
    (Plugin.combine_sound (Collections.GuardedChoice.plugin_sound cache) BoolCases.plugin_sound)

/-- Empty operands are recognized from retained assertions of the
    written theory. Identity tests share the Float and collection laws. -/
def consumers (cache : Equality.Cache) : Plugin :=
  IntegerName.plugin.combine ((World.plugin cache).combine (EmptyArgument.plugin.combine
    ((Equality.Observed.operations cache).combine
      ((Collections.plugin (Equality.Observed.reader cache)).combine
        ((strictCalls cache).combine
          ((Equality.Ask.plugin cache).combine (Equality.KeyAsk.plugin cache)))))))

theorem consumers_sound (cache : Equality.Cache) : (consumers cache).Sound :=
  Plugin.combine_sound IntegerName.plugin_sound
    (Plugin.combine_sound (World.plugin_sound cache)
      (Plugin.combine_sound EmptyArgument.plugin_sound
        (Plugin.combine_sound (Equality.Observed.operations_sound cache)
          (Plugin.combine_sound (Collections.plugin_sound (Equality.Observed.reader_sound cache))
            (Plugin.combine_sound (strictCalls_sound cache)
              (Plugin.combine_sound (Equality.Ask.plugin_sound cache)
                (Equality.KeyAsk.plugin_sound cache)))))))

/-- The JSON and world conversions share the head index of the collection readers. -/
def conversions : Backend where
  hooks := fun sig c M => library.hooks sig c M ∧ Json.Laws sig c M ∧ World.Laws sig c M ∧
    Collections.ListView.Cross sig M ∧ Equality.Observed.Classes sig c M
  compile := fun x =>
    let index := Equality.prepare x.signature x.readings
    (views index).combine <| (Equality.nestedPlugin index).combine
      (((library.compile x).combine (Json.plugin index)).combine (consumers index))

namespace ChoiceTerms

private def key : Nat → Pat → UInt64
  | 0, _ => 0
  | n + 1, .app h ps => (ps.take 3).foldl (fun acc p => mixHash acc (key n p)) (hash h)
  | _, .dv _ s | _, .lit s => hash s
  | _, .var x => hash x.name
  | _, _ => 0

local instance : Hashable Pat := ⟨key 3⟩

mutual
  private def collect (p : Pat) (seen : Std.HashSet Pat) : Std.HashSet Pat :=
    let acc := seen.insert p
    match p with
    | .app _ ps => collectArgs ps acc
    | .un _ _ a | .bind _ _ _ a | .test _ _ _ a => collect a acc
    | .bin _ _ a b | .cmp _ _ _ a b => collect b (collect a acc)
    | _ => acc

  private def collectArgs : List Pat → Std.HashSet Pat → Std.HashSet Pat
    | [], acc => acc
    | p :: ps, acc => collectArgs ps (collect p acc)
end

mutual
  private theorem absent (p q : Pat) (acc : Std.HashSet Pat) :
      (!(collect p acc).contains q) = (!acc.contains q && p.checkTree (· != q)) := by
    cases p with
    | app _ ps =>
      rw [collect, Pat.checkTree]
      simp [absentArgs ps, Std.HashSet.contains_insert, bne,
        Bool.and_assoc,Bool.and_left_comm]
    | un _ _ a | bind _ _ _ a | test _ _ _ a =>
      rw [collect, Pat.checkTree]
      simp [absent a, Std.HashSet.contains_insert, bne,
        Bool.and_assoc,Bool.and_left_comm]
    | bin _ _ a b | cmp _ _ _ a b =>
      rw [collect, Pat.checkTree]
      simp [absent b, absent a, Std.HashSet.contains_insert, bne,
        Bool.and_assoc,Bool.and_left_comm]
    | _ => simp [collect, Pat.checkTree, Std.HashSet.contains_insert,bne,Bool.and_comm]

  private theorem absentArgs (ps : List Pat) (q : Pat) (acc : Std.HashSet Pat) :
      (!(collectArgs ps acc).contains q) = (!acc.contains q && Pat.checkTrees (· != q) ps) := by
    cases ps with
    | nil => simp [collectArgs, Pat.checkTrees]
    | cons p ps =>
      rw [collectArgs, Pat.checkTrees, absentArgs ps, absent p, Bool.and_assoc]
end

@[noinline] def index (p : Pat) : {f : Pat → Bool // f = fun q => p.every (· != q)} :=
  let terms := Thunk.mk fun _ => collect p {}
  ⟨fun q => !terms.get.contains q, by
    funext q
    change (!(collect p {}).contains q) = _
    simp [absent, Pat.checkTree_eq]⟩

end ChoiceTerms

private def shareWith (absent : Pat → Bool) (p : Plugin) : Plugin :=
  ⟨p.spec, fun sig rs c =>
    let result := p.host sig rs c
    if c.key = "RANGEMAP.choice" then
      match result with
      | .singleton q =>
        if absent q then .singleton (.app c.op.head c.args) else result
      | _ => result
    else result⟩

/-- Retain a residual choice as written unless normalizing its permutation
    identifies another occurrence. Different maps may have equal domains
    while making independent choices. -/
def shareChoices (start : Pat) := shareWith (fun q => start.every (· != q))

private def shareIndexed (start : Pat) := shareWith (ChoiceTerms.index start).val

@[csimp] theorem shareChoices_eq_indexed : shareChoices = shareIndexed := by
  funext start
  rw [shareIndexed,(ChoiceTerms.index start).property]
  rfl

theorem shareChoices_sound {p : Plugin} (start : Pat) (ok : p.Sound) : (shareChoices start p).Sound := by
  intro sig rs choice ext M sorted spec h args c call ρ typed
  have good := ok sig rs choice ext M sorted spec h args c call ρ typed
  simp only [shareChoices,shareWith]
  split
  · split
    next q eq =>
      rw [eq] at good
      split
      · exact ⟨fun _ => Iff.rfl,good.2⟩
      · rw [eq]; exact good
    next => exact good
  · exact good

/-- The shipped entry points, comparison runner and client examples
    share this backend, including its hook theory and replay semantics. -/
def runtime : Backend where
  hooks := conversions.hooks
  compile := fun x => shareChoices x.start ((conversions.scope MInt.unsettled MInt.mentions).compile x)

/-- Pass the computed cache as data. A partially applied `Backend.host`
    can otherwise recompute it on every call after compiler eta expansion.
    The sorts the written start leaves unsettled are read once here. -/
def runtimePlugin (x : Request) (cache : Equality.Cache) : Plugin :=
  let sorts := MInt.unsettled x
  shareChoices x.start <| ((views cache).combine ((Equality.nestedPlugin cache).combine
    ((((((((((((collectionPlugin cache).combine octetsPlugin).combine radixPlugin).combine
    wordBytesPlugin).combine bufferPlugin).combine BinaryFloat.shiftPlugin).combine
      (ListUnit.plugin cache)).combine derived).combine (Reflexive.plugin cache)).combine
      commutedPlugin).combine (Json.plugin cache)).combine (consumers cache)))).withhold
    (MInt.mentions sorts)

theorem runtimePlugin_eq (x : Request) :
    runtimePlugin x (Equality.prepare x.signature x.readings) = runtime.compile x := rfl

@[noinline, nospecialize] private def compileAs {α : Type} (project : Plugin → α) (x : Request) : α :=
  project (runtimePlugin x (cache x))

@[macro_inline] def runtimeCompiler : Exec.HostCompiler :=
  compileAs Plugin.host

theorem runtimeCompiler_eq : runtimeCompiler = runtime.host := rfl

theorem baseLibrary_sound : baseLibrary.Sound :=
  (((collections_sound.extend octetsPlugin_sound).extend radixPlugin_sound).extend
    wordBytesPlugin_sound).extend bufferPlugin_sound

theorem library_sound : library.Sound where
  plugin := fun x => Plugin.combine_sound (Plugin.combine_sound (Plugin.combine_sound
    (Plugin.combine_sound (Plugin.combine_sound (baseLibrary_sound.plugin x)
      BinaryFloat.shiftPlugin_sound) (ListUnit.plugin_sound _)) derived_sound)
    (Reflexive.plugin_sound _)) commutedPlugin_sound
  spec := fun valid hw h =>
    have reader := reader_laws valid hw h.1.1.1.1.1.1
    ⟨⟨⟨⟨⟨baseLibrary_sound.spec valid hw h.1, baseLibrary_sound.floats h.1, h.1.1.1.1.1.1.2⟩,
      h.2, reader⟩, derived_laws h.1⟩, reader⟩, reader.scalar⟩
  vars := fun h => baseLibrary_sound.vars h.1
  hookless := fun h => baseLibrary_sound.hookless h.1
  words := fun h => baseLibrary_sound.words h.1
  floats := fun h => baseLibrary_sound.floats h.1
  tokens := fun h => baseLibrary_sound.tokens h.1

theorem conversions_sound : conversions.Sound where
  plugin := fun x => Plugin.combine_sound (views_sound _) <|
    Plugin.combine_sound (Equality.nestedPlugin_sound _)
    (Plugin.combine_sound (Plugin.combine_sound (library_sound.plugin x) (Json.plugin_sound _))
      (consumers_sound _))
  spec := fun valid hw h =>
    have reader := reader_laws valid hw h.1.1.1.1.1.1.1
    have observed : Equality.Observed.Laws _ _ _ _ :=
      ⟨reader,library_sound.floats h.1,h.1.2,h.2.2.2.2,h.1.1.1.1.1.1.1.1.1.2.2.2.1⟩
    have coll := h.1.1.1.1.1.1
    have facts := (Written.Indexed.of_frame valid hw).axioms
    have units := hw.2.2.2.text.units
    have writtenUnits : Units.Holds _ _ := by
      rw [hw.2.1] at units
      exact units
    have nested := Equality.nestedSpec (cache _) 4 ⟨reader,coll.2.1.basic,casts hw⟩
    ⟨⟨⟨reader,h.2.2.2.1,coll.2.2.1.observers,facts⟩, reader,facts,coll.2.1.basic⟩,
      ⟨⟨⟨reader,coll.1.1.2⟩,coll.2.1.basic,casts hw⟩,⟨coll.2.1.basic,nested⟩,⟨coll.2.1,nested⟩,
        ⟨coll.2.2.1,nested⟩,coll.2.1.basic,nested⟩,
      ⟨⟨library_sound.spec valid hw h.1, h.2.1, reader⟩,
      ⟨reader.scalar,facts,writtenUnits⟩, ⟨h.2.2.1,reader⟩,
      facts, ⟨observed,coll.1.1.2⟩,
      ⟨coll.2.1.basic,observed⟩,⟨⟨reader,coll.1.1.2⟩,⟨reader,coll.2.2.2⟩,
      reader.scalar,coll.1.1.1.2.2.2.1⟩,⟨observed,coll.1.1.2⟩,coll.2.1.basic,observed⟩⟩
  vars := fun h => library_sound.vars h.1
  hookless := fun h => library_sound.hookless h.1
  words := fun h => library_sound.words h.1
  floats := fun h => library_sound.floats h.1
  tokens := fun h => library_sound.tokens h.1

theorem runtime_sound : runtime.Sound where
  plugin := fun x => shareChoices_sound x.start
    ((conversions_sound.scope MInt.unsettled MInt.mentions).plugin x)
  spec := fun valid hw laws => conversions_sound.spec valid hw laws
  vars := conversions_sound.vars
  hookless := conversions_sound.hookless
  words := conversions_sound.words
  floats := conversions_sound.floats
  tokens := conversions_sound.tokens

/-- The ends this backend reads from exact finals, at the items its
    collection reader accepts. -/
def detectWith (cache : Equality.Cache) (host : Host) : Exec.Detector := fun x fs =>
  let ctx := Exec.Context.make x host
  Rulings.Unwritten.detect x ((Equality.reader cache).accept x.signature x.readings)
    ctx.inhabited fs

def detect : Exec.Detector := fun x => detectWith (cache x) (runtime.host x) x

theorem detectWith_eq (x : Request) :
    detectWith (Equality.prepare x.signature x.readings)
      (runtimePlugin x (Equality.prepare x.signature x.readings)).host x = detect x := rfl

end KoreLean.Backend
