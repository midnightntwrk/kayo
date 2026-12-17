import KoreLean.Proofs.Generated.NoDomains

namespace KoreLean.Builtin.NoSortHooks

variable {sig : Signature} {M : Model} {c : Choice}

theorem binary (h : NoSortHooks sig) {a b d : Domain} (spec : BinarySpec a b d) :
    spec.Law sig M :=
  fun _ _ _ _ _ _ _ src => False.elim (h.impossible src)

theorem scalar (h : NoSortHooks sig) (index : HookIndex sig) : ScalarLaws sig M where
  index := index
  ints := h.interprets _ M
  bools := h.interprets _ M
  texts := h.interprets _ M
  arithmetic := fun op _ => h.binary op
  division := fun op => h.binary op.spec
  comparisons := fun op _ => h.binary op
  logical := fun op _ => h.binary op
  concat := h.binary _
  textEq := h.binary _
  negate := fun _ _ _ _ _ out => False.elim (h.impossible out)

theorem literal (h : NoSortHooks sig) {p : Literal.Profile} {d : Domain}
    (spec : Literal.Spec p d) : spec.Law sig M :=
  fun _ _ _ _ out => False.elim (h.impossible out)

theorem bytes (h : NoSortHooks sig) (index : HookIndex sig) : Bytes.Laws sig M where
  index := index
  byteValues := h.interprets _ M
  ints := h.interprets _ M
  empty := h.literal _
  length := h.literal _
  reverse := h.literal _
  concat := h.literal _
  get := h.literal _
  update := h.literal _
  substr := h.literal _

theorem reader (h : NoSortHooks sig) (inj : M.InjectionLaws sig) :
    Collections.Reader.standard.spec sig c M :=
  ⟨trivial, ⟨h.interprets integers M, inj⟩, ⟨h.interprets booleans M, inj⟩,
    h.interprets strings M, inj⟩

theorem collections (h : NoSortHooks sig) (index : HookIndex sig) :
    Collections.Laws sig c M where
  index := index
  ints := h.interprets _ M
  bools := h.interprets _ M
  singletonImage := fun _ known => False.elim (h.impossible known)
  library := fun _ _ known => False.elim (h.impossible known.domain)

theorem ranges (h : NoSortHooks sig) (index : HookIndex sig) (inj : M.InjectionLaws sig)
    (s : KSort) : RangeMap.Laws sig s c M where
  index := index
  ints := h.interprets _ M
  bools := h.interprets _ M
  injections := inj
  library := fun _ known => False.elim (h.impossible known.domain)
  declaredBinding := fun _ known => False.elim (h.impossible known)

theorem mint (h : NoSortHooks sig) (index : HookIndex sig) : MInt.Laws sig c M where
  index := index
  ints := h.interprets _ M
  bools := h.interprets _ M
  bound := MInt.LiteralBound.absent (fun m d hd => by rw [h.lookupHook m d hd]; decide)
  instances := fun _ _ width => False.elim (h.noWidth width)

theorem float (h : NoSortHooks sig) (index : HookIndex sig) : BinaryFloat.Laws sig c M := by
  let r : BinaryFloat.Interpretation sig c M :=
    ⟨fun _ _ _ => False, fun _ _ hook => False.elim (h.impossible hook),
      h.interprets integers M, h.interprets booleans M, h.interprets strings M, fun _ _ _ => False,
      fun _ _ hook => False.elim (h.impossible hook),
      fun _ _ hook => False.elim (h.impossible hook)⟩
  refine ⟨index, r, ?_⟩
  intro _ _ out _ _ _ result _ _ _ _ value
  cases result with
  | fp _ | int _ | bool _ | text _ | spread _ =>
    rw [BinaryFloat.Interpretation.rep] at value
    exact False.elim (h.impossible value.1)

theorem rule (h : NoSortHooks sig) {p : Literal.Profile} {d : Domain} (spec : Text.Rule p d) :
    spec.Law sig c M :=
  fun _ _ _ _ out => False.elim (h.impossible out)

theorem text (h : NoSortHooks sig) (index : HookIndex sig) : Text.Laws sig c M where
  index := index
  texts := h.interprets _ M
  ints := h.interprets _ M
  bools := h.interprets _ M
  length := h.rule _
  find := h.rule _
  ord := h.rule _
  chr := h.rule _
  slice := h.rule _
  compare := fun op => h.rule (Text.compareRule op)
  toInt := h.rule _
  ofInt := h.rule _
  extensions := fun _ => h.rule _

theorem equality (h : NoSortHooks sig) : Equality.Operations sig M where
  equality := fun _ _ _ _ out => False.elim (h.impossible out)
  branch := fun _ _ _ _ src => False.elim (h.impossible src)

/-- The graph obligations above impose no new model restrictions on
    this fragment. The index and injection premises are independent. -/
theorem pluginWithTokens (h : NoSortHooks sig) (index : HookIndex sig) (inj : M.InjectionLaws sig)
    (tokens : Text.TokenLaws sig c M) :
    defaultPlugin.spec sig c M :=
  ⟨h.scalar index, h.bytes index, ⟨h.collections index, h.reader (c := c) inj⟩,
    ⟨h.ranges index inj _, h.reader (c := c) inj⟩, h.mint index, h.float index, tokens, h.text index,
      ⟨index, Substitution.Laws.absent (fun _ dom => h.impossible dom)⟩,
      h.float index, TokenConversions.Laws.absent (fun _ dom _ => h.impossible dom)⟩

end KoreLean.Builtin.NoSortHooks

namespace KoreLean.Builtin.NoDomains

variable {sig : Signature} {M : Model} {c : Choice}

theorem tokens (h : NoDomains sig) (index : HookIndex sig) : Text.TokenLaws sig c M :=
  Text.TokenLaws.of_absent index (h.interprets _ M) (h.interprets _ M) h.noToken

theorem plugin (h : NoDomains sig) (index : HookIndex sig) (inj : M.InjectionLaws sig) :
    defaultPlugin.spec sig c M :=
  h.pluginWithTokens index inj (h.tokens index)

end KoreLean.Builtin.NoDomains
