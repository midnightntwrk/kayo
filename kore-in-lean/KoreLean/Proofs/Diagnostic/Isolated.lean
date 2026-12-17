import KoreLean.Proofs.Generated.PlainRuntime

namespace KoreLean.Builtin

/-- A small common hook profile for the independence constructions.
    Word and float graphs are supplied separately for each model. -/
def scalarKeys := ["INT.Int","FLOAT.Float","BOOL.Bool","LIST.List"]
def isolatedKeys := ["MINT.integer","FLOAT.abs","INT.add","MINT.uvalue","MINT.and","INT.tdiv","INT.mul","INT.bitRange","LIST.element","LIST.make","LIST.size"]

structure Isolated (sig : Signature) (M : Model) : Prop where
  only : ∀ s k, domainName? sig s = some k → k ∈ scalarKeys
  bools : Interprets booleans sig M
  noToken : ∀ s, Text.hookless sig s = false
  allowed : ∀ d ∈ sig.declarations, ∀ k, hookName? d.attrs = some k → k ∈ isolatedKeys
  ints : Interprets integers sig M
  add : addSpec.Law sig M
  mul : (BinarySpec.mk (a := integers) (b := integers) (c := integers)
    "INT.mul" (fun x y z => z = x * y)).Law sig M
  div : (Division.spec .tdiv).Law sig M
  slice : ∀ c, (Arithmetic.Slice.rule .unsigned).Law sig c M
  observers : Collections.Sequence.Observers.Laws sig M
  lists : Rulings.ListLaw sig M
  partialMake : ∀ c, Rulings.PartialMake sig c M

namespace Isolated

variable {sig : Signature} {M : Model} {c : Choice}

theorem impossible (h : Isolated sig M) {s : KSort} {k : String}
    (found : domainName? sig s = some k) (ne : k ∉ scalarKeys) : False :=
  ne (h.only _ _ found)

theorem interprets (h : Isolated sig M) (d : Domain) (ne : d.hook ∉ scalarKeys) :
    Interprets d sig M := fun _ _ dom => False.elim (h.impossible dom ne)

theorem binary (h : Isolated sig M) {a b d : Domain} (spec : BinarySpec a b d)
    (ne : spec.key ∉ isolatedKeys) : spec.Law sig M :=
  fun _ _ decl key => False.elim (ne (h.allowed _ decl.1 _ key))

theorem scalar (h : Isolated sig M) (index : HookIndex sig) : ScalarLaws sig M where
  index := index
  ints := h.ints
  bools := h.bools
  texts := h.interprets _ (by decide)
  arithmetic := by
    intro op mem
    simp only [intArithmetic,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact h.add
    · exact h.binary _ (by decide)
    · exact h.mul
  division := by
    intro op
    cases op
    · exact h.div
    all_goals exact h.binary _ (by decide)
  comparisons := by
    intro op mem
    simp only [intPredicates,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.binary _ (by decide)
  logical := by
    intro op mem
    simp only [boolOperations,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.binary _ (by decide)
  concat := h.binary _ (by decide)
  textEq := h.binary _ (by decide)
  negate := fun _ _ d k => False.elim ((by decide : "BOOL.not" ∉ isolatedKeys) (h.allowed _ d.1 _ k))

theorem literal (h : Isolated sig M) {p : Literal.Profile} {d : Domain}
    (spec : Literal.Spec p d) (ne : spec.key ∉ isolatedKeys) : spec.Law sig M :=
  fun _ _ decl key => False.elim (ne (h.allowed _ decl.1 _ key))

theorem bytes (h : Isolated sig M) (index : HookIndex sig) : Bytes.Laws sig M where
  index := index
  byteValues := h.interprets _ (by decide)
  ints := h.ints
  empty := h.literal _ (by decide)
  length := h.literal _ (by decide)
  reverse := h.literal _ (by decide)
  concat := h.literal _ (by decide)
  get := h.literal _ (by decide)
  update := h.literal _ (by decide)
  substr := h.literal _ (by decide)

theorem reader (h : Isolated sig M) (inj : M.InjectionLaws sig) :
    Collections.Reader.standard.spec sig c M :=
  ⟨trivial, ⟨h.ints, inj⟩, ⟨h.bools, inj⟩,
    h.interprets strings (by decide), inj⟩

theorem incomplete (h : Isolated sig M) {k : Collections.Kind} {r : Collections.Roles}
    (known : Collections.Known sig k r) : False := by
  obtain ⟨d,decl,key⟩ := known.empty
  exact (show k.tag ++ ".unit" ∉ isolatedKeys by cases k <;> decide) (h.allowed _ decl.1 _ key)

theorem collections (h : Isolated sig M) (index : HookIndex sig) :
    Collections.Laws sig c M where
  index := index
  ints := h.ints
  bools := h.bools
  singletonImage := fun _ known => False.elim (h.impossible known (by decide))
  library := fun _ _ known => False.elim (h.incomplete known)

theorem ranges (h : Isolated sig M) (index : HookIndex sig) (inj : M.InjectionLaws sig)
    (s : KSort) : RangeMap.Laws sig s c M where
  index := index
  ints := h.ints
  bools := h.bools
  injections := inj
  library := fun _ known => False.elim (h.impossible known.domain (by decide))
  declaredBinding := fun _ known => False.elim (h.impossible known (by decide))

theorem rule (h : Isolated sig M) {p : Literal.Profile} {d : Domain} (spec : Text.Rule p d) (ne : spec.key ∉ isolatedKeys) :
    spec.Law sig c M :=
  fun _ _ _ ⟨_,decl,key⟩ => False.elim (ne (h.allowed _ decl.1 _ key))

theorem text (h : Isolated sig M) (index : HookIndex sig) : Text.Laws sig c M where
  index := index
  texts := h.interprets _ (by decide)
  ints := h.ints
  bools := h.bools
  length := h.rule _ (by decide)
  find := h.rule _ (by decide)
  ord := h.rule _ (by decide)
  chr := h.rule _ (by decide)
  slice := h.rule _ (by decide)
  compare := fun op => h.rule (Text.compareRule op) (by cases op <;> decide)
  toInt := h.rule _ (by decide)
  ofInt := h.rule _ (by decide)
  extensions := fun op => h.rule _ (by cases op <;> decide)

theorem equality (h : Isolated sig M) : Equality.Operations sig M where
  equality := fun neg _ _ ⟨_,d,k⟩ => False.elim
    ((show Equality.name neg ∉ isolatedKeys by cases neg <;> decide) (h.allowed _ d.1 _ k))
  branch := fun _ _ _ ⟨_,d,k⟩ => False.elim
    ((by decide : "KEQUAL.ite" ∉ isolatedKeys) (h.allowed _ d.1 _ k))

theorem noLibrary (h : Isolated sig M) {k : Collections.Kind} {r : Collections.Roles}
    (g : Collections.More.Library sig M k r) : False :=
  h.incomplete g.known

theorem more (h : Isolated sig M) (index : HookIndex sig) :
    Collections.More.Laws sig c M where
  basic := h.collections index
  map :=
    { found := fun _ g => False.elim (h.noLibrary g)
      fallback := fun _ g => False.elim (h.noLibrary g)
      remove := fun _ g => False.elim (h.noLibrary g)
      update := fun _ g => False.elim (h.noLibrary g)
      keys := fun _ g => False.elim (h.noLibrary g) }
  merge := fun _ _ g => False.elim (h.noLibrary g)
  inclusion := fun _ _ g => False.elim (h.noLibrary g)
  cardinality := fun _ dom _ _ _ => False.elim (h.impossible dom (by decide))

theorem sequence (h : Isolated sig M) (index : HookIndex sig) :
    Collections.Sequence.Laws sig c M where
  basic := h.collections index
  transforms :=
    { dedup := fun _ g => False.elim (h.noLibrary g)
      push := fun _ g => False.elim (h.noLibrary g) }
  ranges :=
    { make := fun _ g => False.elim (h.noLibrary g)
      range := fun _ g => False.elim (h.noLibrary g) }
  writes :=
    { getWord := fun _ g => False.elim (h.noLibrary g)
      updateWord := fun _ g => False.elim (h.noLibrary g)
      update := fun _ g => False.elim (h.noLibrary g)
      updateAll := fun _ g => False.elim (h.noLibrary g)
      fill := fun _ g => False.elim (h.noLibrary g) }
  observers := h.observers

theorem order {sig : Signature} {M : Model} {c : Choice}
    (h : Isolated sig M) (index : HookIndex sig) : Collections.Order.Laws sig c M where
  basic := h.collections index
  listing := fun _ _ g => False.elim (h.noLibrary g)
  selection := fun _ =>
    { present := fun _ g => False.elim (h.noLibrary g)
      empty := fun _ g => False.elim (h.noLibrary g) }

theorem words (h : Isolated sig M) (index : HookIndex sig) : Octets.WordLaws sig c M where
  index := index
  bytes := h.interprets _ (by decide)
  ints := h.ints
  put := fun _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))
  read := fun _ _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))

theorem byteOperations (h : Isolated sig M) (index : HookIndex sig) : Octets.Laws sig c M where
  index := index
  bytes := h.interprets _ (by decide)
  ints := h.ints
  texts := h.interprets _ (by decide)
  stringOfBytes := h.rule _ (by decide)
  bytesOfString := h.rule _ (by decide)
  hexadecimal := h.rule _ (by decide)
  padding := fun side => h.rule (Octets.pad side) (by cases side <;> decide)
  replaceAt := h.rule _ (by decide)
  extensions := fun op => h.rule _ (by cases op <;> decide)

theorem octets (h : Isolated sig M) (index : HookIndex sig) : octetsPlugin.spec sig c M :=
  ⟨h.words index,h.byteOperations index⟩

theorem radix {sig : Signature} {M : Model} {c : Choice}
    (h : Isolated sig M) (index : HookIndex sig) : Radix.Laws sig c M where
  index := index
  ints := h.ints
  texts := h.interprets _ (by decide)
  stringBase := h.rule _ (by decide)
  baseString := h.rule _ (by decide)

theorem wordBytes {sig : Signature} {M : Model} {c : Choice}
    (h : Isolated sig M) (mint : MInt.Laws sig c M) : WordBytes.Laws sig c M where
  basic := mint
  bytes := h.interprets _ (by decide)
  convert := fun _ _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))
  length := fun _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))
  get := fun _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))
  missing := fun _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))
  edit := fun _ _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))
  replace := fun _ _ _ _ _ _ out => False.elim (h.impossible out (by decide))

theorem buffer {sig : Signature} {M : Model}
    (h : Isolated sig M) (index : HookIndex sig) : Buffer.Laws sig M where
  index := index
  texts := h.interprets _ (by decide)
  values := fun _ _ src => False.elim (h.impossible src (by decide))

theorem json {sig : Signature} {c : Choice} {M : Model}
    (h : Isolated sig M) (index : HookIndex sig) : Json.Laws sig c M where
  index := index
  texts := h.interprets _ (by decide)
  parse := fun _ _ _ src => False.elim (h.impossible src (by decide))
  print := fun _ _ _ out => False.elim (h.impossible out (by decide))

theorem arithmetic {sig : Signature} {c : Choice} {M : Model}
    (h : Isolated sig M) (index : HookIndex sig) : Arithmetic.Laws sig c M where
  index := index
  ints := h.ints
  bools := h.bools
  andThen := h.rule _ (by decide)
  orElse := h.rule _ (by decide)
  minimum := h.rule _ (by decide)
  maximum := h.rule _ (by decide)
  absolute := h.rule _ (by decide)
  complement := h.rule _ (by decide)
  bits := fun op => h.rule op.rule (by cases op <;> decide)
  shifts := fun op => h.rule op.rule (by cases op <;> decide)
  slices := by
    intro op
    cases op
    · exact h.rule _ (by decide)
    · exact h.slice c
  logarithm := h.rule _ (by decide)
  pow := h.rule _ (by decide)
  powMod := h.rule _ (by decide)


theorem runtime (h : Isolated sig M) (index : HookIndex sig) (inj : M.InjectionLaws sig)
    (mint : MInt.Laws sig c M) (floats : BinaryFloat.Laws sig c M) : Backend.runtime.hooks sig c M := by
  have tokens : Text.TokenLaws sig c M := Text.TokenLaws.of_absent index
    (h.interprets _ (by decide)) (h.interprets _ (by decide)) h.noToken
  have plugin : defaultPlugin.spec sig c M :=
    ⟨h.scalar index, h.bytes index, ⟨h.collections index, h.reader (c := c) inj⟩,
      ⟨h.ranges index inj _, h.reader (c := c) inj⟩, mint, floats, tokens, h.text index,
      ⟨index, Substitution.Laws.absent (fun _ dom => h.impossible dom (by decide))⟩,
      floats, TokenConversions.Laws.absent (fun _ dom _ => h.impossible dom (by decide))⟩
  have cli : Backend.cli.hooks sig c M := ⟨⟨plugin,h.equality⟩,h.arithmetic index⟩
  have main : Backend.collections.hooks sig c M :=
    ⟨cli, h.more index, h.sequence index, h.order index⟩
  exact ⟨⟨⟨⟨⟨⟨main,h.octets index⟩,h.radix index⟩,h.wordBytes mint⟩,h.buffer index⟩,
    h.lists⟩,h.json index,
    World.Laws.absent (by
      rintro _ _ _ k ⟨_,d,mark⟩ key
      exact (by decide : ∀ k ∈ isolatedKeys, k ∉ World.keys) _ (h.allowed _ d.1 _ mark) key),
    fun _ _ _ ⟨_,decl,hk⟩ _ _ =>
      False.elim ((by decide : "LIST.concat" ∉ isolatedKeys) (h.allowed _ decl.1 _ hk)),
    fun _ _ ⟨_,decl,hk⟩ => False.elim ((by decide : "KEQUAL.eq" ∉ isolatedKeys) (h.allowed _ decl.1 _ hk))⟩

end Isolated
end KoreLean.Builtin
