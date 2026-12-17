import KoreLean.Backend.Runtime
import KoreLean.Proofs.Primitive.Domains

/-! Reduce the runtime theory for the library witnesses. The
    profile rules out unrelated hooks. The individual models supply the active graphs. -/

namespace KoreLean.Builtin

structure SetOnly (sig : Signature) : Prop where
  domain : ∀ {s k}, domainName? sig s = some k → k = "SET.Set"
  keys : ∀ {h ts s k}, Collections.Named sig h ts s k →
    k ∈ ["SET.unit", "SET.element", "SET.concat"]
  noToken : ∀ s, Text.hookless sig s = false
  noFamily : ∀ (m : String) (d : SortDecl), sig.sorts[m]? = some d → hookName? d.attrs ≠ some "MINT.MInt"
  noWidth : ∀ {s c w}, ¬ MInt.Width sig c s w
  index : HookIndex sig

def libraryDomains := ["SET.Set","INT.Int","STRING.String","BUFFER.StringBuffer","RANGEMAP.RangeMap",
  "LIST.List","FLOAT.Float","BYTES.Bytes","KVAR.KVar","MAP.Map"]
def libraryKeys := ["SET.unit","SET.element","SET.concat","SET.list2set","BUFFER.empty","BUFFER.concat",
  "BUFFER.toString","RANGEMAP.unit","RANGEMAP.elementRng","RANGEMAP.element",
  "RANGEMAP.concat","RANGEMAP.keys","RANGEMAP.choice","RANGEMAP.size","SET.size",
  "LIST.element","LIST.size","LIST.get","FLOAT.rat2float","FLOAT.int2float",
  "BYTES.int2bytes","BYTES.concat","BYTES.length","BYTES.padLeft","BYTES.padRight",
  "LIST.concat","IO.time","FFI.free","SUBSTITUTION.substOne","MAP.lookup","MAP.element","KREFLECTION.printKORE"]

structure LibraryProfile (sig : Signature) (M : Model) : Prop where
  domain : ∀ {s k}, domainName? sig s = some k → k ∈ libraryDomains
  bound : MInt.LiteralBound sig M
  keys : ∀ {h ts s k}, Collections.Named sig h ts s k → k ∈ libraryKeys
  noToken : ∀ s, Text.hookless sig s = false
  noWidth : ∀ {s c w}, ¬ MInt.Width sig c s w
  index : HookIndex sig
  ints : Interprets integers sig M
  texts : Interprets strings sig M

namespace LibraryProfile

variable {sig : Signature} {M : Model} {c : Choice}

theorem absent (h : LibraryProfile sig M) {s k} (found : domainName? sig s = some k)
    (ne : k ∉ libraryDomains) : False := ne (h.domain found)

theorem unnamed (h : LibraryProfile sig M) {f ts s k} (found : Collections.Named sig f ts s k)
    (ne : k ∉ libraryKeys) : False := ne (h.keys found)

theorem interprets (h : LibraryProfile sig M) (d : Domain)
    (ne : d.hook ∉ libraryDomains) : Interprets d sig M :=
  fun _ _ found => False.elim (h.absent found ne)

theorem binary (h : LibraryProfile sig M) {a b d : Domain} (spec : BinarySpec a b d)
    (ne : spec.key ∉ libraryKeys) : spec.Law sig M :=
  fun decl _ hd key => False.elim (h.unnamed ⟨decl,hd,key⟩ ne)

theorem scalar (h : LibraryProfile sig M) (index : HookIndex sig) : ScalarLaws sig M where
  index := index
  ints := h.ints
  bools := h.interprets _ (by decide)
  texts := h.texts
  arithmetic := fun op mem => h.binary op (by
    simp only [intArithmetic,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> decide)
  division := fun op => h.binary op.spec (by cases op <;> decide)
  comparisons := fun _ _ _ _ _ _ _ _ _ _ _ out => False.elim (h.absent out (by decide))
  logical := fun _ _ _ _ _ _ _ _ _ _ _ out => False.elim (h.absent out (by decide))
  concat := h.binary _ (by decide)
  textEq := h.binary _ (by decide)
  negate := fun _ _ _ _ _ out => False.elim (h.absent out (by decide))

theorem literal (h : LibraryProfile sig M) {p : Literal.Profile} {d : Domain}
    (spec : Literal.Spec p d) (ne : spec.key ∉ libraryKeys) : spec.Law sig M :=
  fun decl _ hd key => False.elim (h.unnamed ⟨decl,hd,key⟩ ne)

theorem bytes (h : LibraryProfile sig M) (values : Interprets Bytes.domain sig M)
    (length : Bytes.lengthSpec.Law sig M) (concat : Bytes.concatSpec.Law sig M) :
    Bytes.Laws sig M where
  index := h.index
  byteValues := values
  ints := h.ints
  empty := h.literal _ (by decide)
  length := length
  reverse := h.literal _ (by decide)
  concat := concat
  get := h.literal _ (by decide)
  update := h.literal _ (by decide)
  substr := h.literal _ (by decide)

theorem reader (h : LibraryProfile sig M) (inj : M.InjectionLaws sig) :
    Collections.Reader.standard.spec sig c M :=
  ⟨trivial, ⟨h.ints, inj⟩, ⟨h.interprets booleans (by decide), inj⟩,
    h.texts, inj⟩

theorem mint (h : LibraryProfile sig M) (index : HookIndex sig) : MInt.Laws sig c M where
  index := index
  ints := h.ints
  bools := h.interprets _ (by decide)
  bound := h.bound
  instances := fun _ _ width => False.elim (h.noWidth width)

theorem float (h : LibraryProfile sig M) (absent : ∀ s, domainName? sig s ≠ some "FLOAT.Float") :
    BinaryFloat.Laws sig c M := by
  let r : BinaryFloat.Interpretation sig c M :=
    ⟨fun _ _ _ => False, fun s _ hook => False.elim (absent s hook),
      h.ints, h.interprets booleans (by decide), h.texts, fun _ _ _ => False,
      fun _ _ hook => False.elim (absent _ hook),
      fun _ _ hook => False.elim (absent _ hook)⟩
  refine ⟨h.index, r, ?_⟩
  intro _ _ _ _ _ _ result graph _ args _ value
  have need := graph.needsFloat
  cases result with
  | fp | spread =>
    rw [BinaryFloat.Interpretation.rep] at value
    exact False.elim (absent _ value.1)
  | int | bool | text =>
    cases args with
    | nil => exact False.elim need
    | @cons _ x _ _ _ _ head _ =>
      cases x with
      | bool | int | text => exact False.elim need
      | fp | spread =>
        rw [BinaryFloat.Interpretation.rep] at head
        exact False.elim (absent _ head.1)

theorem rule (h : LibraryProfile sig M) {p : Literal.Profile} {d : Domain} (spec : Text.Rule p d) (ne : spec.key ∉ libraryKeys) :
    spec.Law sig c M :=
  fun _ _ _ named => False.elim (h.unnamed named ne)

theorem text (h : LibraryProfile sig M) (index : HookIndex sig) : Text.Laws sig c M where
  index := index
  texts := h.texts
  ints := h.ints
  bools := h.interprets _ (by decide)
  length := h.rule _ (by decide)
  find := h.rule _ (by decide)
  ord := h.rule _ (by decide)
  chr := h.rule _ (by decide)
  slice := h.rule _ (by decide)
  compare := fun op => h.rule (Text.compareRule op) (by cases op <;> decide)
  toInt := h.rule _ (by decide)
  ofInt := h.rule _ (by decide)
  extensions := fun op => h.rule _ (by cases op <;> decide)

theorem equality (h : LibraryProfile sig M) : Equality.Operations sig M where
  equality := fun _ _ _ _ out => False.elim (h.absent out (by decide))
  branch := fun _ _ _ _ src => False.elim (h.absent src (by decide))

theorem byteOperations (h : LibraryProfile sig M) (values : Interprets Bytes.domain sig M)
    (padding : ∀ side, (Octets.pad side).Law sig c M) : Octets.Laws sig c M where
  index := h.index
  bytes := values
  ints := h.ints
  texts := h.texts
  stringOfBytes := h.rule _ (by decide)
  bytesOfString := h.rule _ (by decide)
  hexadecimal := h.rule _ (by decide)
  padding := padding
  replaceAt := h.rule _ (by decide)
  extensions := fun op => h.rule _ (by cases op <;> decide)

theorem withoutBytes (h : LibraryProfile sig M)
    (absent : ∀ s, domainName? sig s ≠ some Bytes.domain.hook) : Octets.Extent.Laws sig c M := by
  have values : Interprets Bytes.domain sig M := fun s _ hit => False.elim (absent s hit)
  refine ⟨h.bytes values ?_ (fun _ _ _ _ out => False.elim (absent _ out)),
    ⟨h.index,values,h.ints,fun _ _ _ _ _ _ out => False.elim (absent _ out),
      fun _ _ _ _ _ named => False.elim (h.unnamed named (by decide))⟩,
    h.byteOperations values (fun _ _ _ _ _ out => False.elim (absent _ out))⟩
  rintro _ _ _ _ _ _ _ _ ⟨s,_,_,_,_,dom,_⟩
  exact False.elim (absent s dom)

theorem radix
    (h : LibraryProfile sig M) (index : HookIndex sig) : Radix.Laws sig c M where
  index := index
  ints := h.ints
  texts := h.texts
  stringBase := h.rule _ (by decide)
  baseString := h.rule _ (by decide)

theorem wordBytes
    (h : LibraryProfile sig M) (values : Interprets Bytes.domain sig M) : WordBytes.Laws sig c M where
  basic := h.mint h.index
  bytes := values
  convert := fun _ _ width => False.elim (h.noWidth width)
  length := fun _ _ width => False.elim (h.noWidth width)
  get := fun _ _ width => False.elim (h.noWidth width)
  missing := fun _ _ width => False.elim (h.noWidth width)
  edit := fun _ _ _ width => False.elim (h.noWidth width)
  replace := fun _ _ width => False.elim (h.noWidth width)

theorem json (h : LibraryProfile sig M) (index : HookIndex sig) : Json.Laws sig c M where
  index := index
  texts := h.texts
  parse := fun _ _ named => False.elim (h.unnamed named (by decide))
  print := fun _ _ named => False.elim (h.unnamed named (by decide))

theorem arithmetic
    (h : LibraryProfile sig M) (index : HookIndex sig) : Arithmetic.Laws sig c M where
  index := index
  ints := h.ints
  bools := h.interprets booleans (by decide)
  andThen := h.rule _ (by decide)
  orElse := h.rule _ (by decide)
  minimum := h.rule _ (by decide)
  maximum := h.rule _ (by decide)
  absolute := h.rule _ (by decide)
  complement := h.rule _ (by decide)
  bits := fun op => h.rule op.rule (by cases op <;> decide)
  shifts := fun op => h.rule op.rule (by cases op <;> decide)
  slices := fun op => h.rule op.rule (by cases op <;> decide)
  logarithm := h.rule _ (by decide)
  pow := h.rule _ (by decide)
  powMod := h.rule _ (by decide)


theorem noLibrary (h : LibraryProfile sig M) {k : Collections.Kind} {r : Collections.Roles}
    (g : Collections.More.Library sig M k r) (ne : k ≠ .set) : False :=
  h.unnamed g.known.empty (by cases k <;> first | decide | contradiction)

theorem more (h : LibraryProfile sig M) (basic : Collections.Laws sig c M)
    (card : Collections.More.Cardinality.Laws sig M) : Collections.More.Laws sig c M where
  cardinality := card
  basic := basic
  map :=
    { found := fun _ g => False.elim (h.noLibrary g (by decide))
      fallback := fun _ g => False.elim (h.noLibrary g (by decide))
      remove := fun _ g => False.elim (h.noLibrary g (by decide))
      update := fun _ g => False.elim (h.noLibrary g (by decide))
      keys := fun _ g => False.elim (h.noLibrary g (by decide)) }
  merge := fun op _ _ _ _ _ named => False.elim
    ((show op.hook ∉ libraryKeys by cases op <;> decide) (h.keys named))
  inclusion := fun _ _ _ _ _ _ out => False.elim (h.absent out (by decide))

theorem order (h : LibraryProfile sig M) (basic : Collections.Laws sig c M) :
    Collections.Order.Laws sig c M where
  basic := basic
  listing := fun _ _ _ _ g => False.elim (h.noLibrary g (by decide))
  selection := fun op =>
    have absent : op.key ∉ libraryKeys := by cases op <;> decide
    { present := fun _ _ _ named => False.elim (absent (h.keys named))
      empty := fun _ _ _ named => False.elim (absent (h.keys named)) }
theorem sequence (h : LibraryProfile sig M) (basic : Collections.Laws sig c M)
    (obs : Collections.Sequence.Observers.Laws sig M) : Collections.Sequence.Laws sig c M where
  observers := obs
  basic := basic
  transforms :=
    { dedup := fun _ g => False.elim (h.noLibrary g (by decide))
      push := fun _ g => False.elim (h.noLibrary g (by decide)) }
  ranges :=
    { make := fun _ g => False.elim (h.noLibrary g (by decide))
      range := fun _ g => False.elim (h.noLibrary g (by decide)) }
  writes :=
    { getWord := fun _ g => False.elim (h.noLibrary g (by decide))
      updateWord := fun _ g => False.elim (h.noLibrary g (by decide))
      update := fun _ g => False.elim (h.noLibrary g (by decide))
      updateAll := fun _ g => False.elim (h.noLibrary g (by decide))
      fill := fun _ g => False.elim (h.noLibrary g (by decide)) }

structure Graphs (sig : Signature) (c : Choice) (M : Model) : Prop where
  subst : Substitution.Laws sig c M
  world : World.Laws sig c M
  cross : Collections.ListView.Cross sig M

theorem runtime (h : LibraryProfile sig M) (active : Graphs sig c M) (octets : Octets.Extent.Laws sig c M)
    (inj : M.InjectionLaws sig) (basic : Collections.Laws sig c M)
    (floats : BinaryFloat.Laws sig c M) (card : Collections.More.Cardinality.Laws sig M)
    (obs : Collections.Sequence.Observers.Laws sig M) (lists : Rulings.ListLaw sig M)
    (ranges : RangeMap.Laws sig (RangeMap.keySort sig) c M) (buffer : Buffer.Laws sig M) :
    Backend.runtime.hooks sig c M := by
  have tokens : Text.TokenLaws sig c M :=
    Text.TokenLaws.of_absent h.index h.texts
      octets.bytes.byteValues h.noToken
  have base : defaultPlugin.spec sig c M :=
    ⟨h.scalar h.index, octets.bytes, ⟨basic, h.reader (c := c) inj⟩,
      ⟨ranges, h.reader (c := c) inj⟩, h.mint h.index, floats,
      tokens, h.text h.index,
      ⟨h.index, active.subst⟩,
      floats, TokenConversions.Laws.absent (fun d _ key =>
        (by decide : ∀ k ∈ libraryKeys, k ∉ ["STRING.string2token","STRING.string2float"])
          _ (h.keys d) key)⟩
  have cli : Backend.cli.hooks sig c M := ⟨⟨base,h.equality⟩,h.arithmetic h.index⟩
  have all : Backend.collections.hooks sig c M :=
    ⟨cli,h.more basic card,h.sequence basic obs,h.order basic⟩
  exact ⟨⟨⟨⟨⟨⟨all,⟨octets.words,octets.edits⟩⟩,h.radix h.index⟩,
    h.wordBytes octets.bytes.byteValues⟩,buffer⟩,lists⟩,h.json h.index,
    active.world, active.cross,
    fun _ _ _ dom => False.elim (h.absent dom (by decide))⟩

end LibraryProfile

namespace SetOnly

variable {sig : Signature} {M : Model} {c : Choice}

theorem absent (h : SetOnly sig) {s k} (found : domainName? sig s = some k)
    (ne : k ≠ "SET.Set") : False := ne (h.domain found)

theorem interprets (h : SetOnly sig) (d : Domain) (M : Model)
    (ne : d.hook ≠ "SET.Set") : Interprets d sig M :=
  fun _ _ found => False.elim (h.absent found ne)

theorem runtime (h : SetOnly sig) (inj : M.InjectionLaws sig) (basic : Collections.Laws sig c M) :
    Backend.runtime.hooks sig c M := by
  have profile : LibraryProfile sig M := {
    domain := fun found => h.domain found ▸ List.Mem.head _
    keys := by
      intro _ _ _ k named
      have mem := h.keys named
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl <;> decide
    noToken := h.noToken
    bound := MInt.LiteralBound.absent h.noFamily
    noWidth := h.noWidth
    index := h.index
    ints := basic.ints
    texts := h.interprets _ M (by decide) }
  have inactive : LibraryProfile.Graphs sig c M :=
    ⟨Substitution.Laws.absent (fun _ dom => h.absent dom (by decide)),
      World.Laws.absent (fun d key => (by decide : ∀ k ∈ ["SET.unit","SET.element","SET.concat"],
        k ∉ World.keys) _ (h.keys d) key),
      fun _ _ _ d => False.elim ((by decide : "LIST.concat" ∉ ["SET.unit","SET.element","SET.concat"]) (h.keys d))⟩
  refine profile.runtime inactive (profile.withoutBytes (fun _ out => h.absent out (by decide)))
    inj basic (profile.float (fun _ out => h.absent out (by decide))) ?_
    (fun _ out => False.elim (h.absent out (by decide)))
    (fun _ out => False.elim (h.absent out (by decide)))
    ⟨h.index,basic.ints,basic.bools,inj,fun _ g => False.elim (h.absent g.domain (by decide)),
      fun _ dom => False.elim (h.absent dom (by decide))⟩
    ⟨h.index,profile.texts,fun _ _ dom => False.elim (h.absent dom (by decide))⟩

  intro _ _ _ _ named
  exact False.elim ((by decide : "SET.size" ∉ ["SET.unit","SET.element","SET.concat"]) (h.keys named))

end SetOnly
end KoreLean.Builtin
