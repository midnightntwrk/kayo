import KoreLean.Builtins.Text.TokenSort
import KoreLean.Builtins.BytesCodec
import KoreLean.Builtins.Collections.Operations

/-! Pinned native evaluator 1d0c55af. The KORE grammar uses four
    hookless token sorts. t440 supplies the link from a decoded KORE
    literal to a token. t527 and t528 govern the two conversions. -/

namespace KoreLean.Builtin.Text

open Collections (Value Named named_for)

def oneToken (choice : Choice) : Prop :=
  choice tokenPoint.key = "distinct-elements" ∨
  choice tokenPoint.key = "every-string-one-element"

def tokensEnabled (rs : Readings) : Bool :=
  rs.contains (tokenPoint.key,"distinct-elements") ||
    rs.contains (tokenPoint.key,"every-string-one-element")

theorem enabled_sound {rs : Readings} {choice : Choice}
    (ext : ExtendsReadings choice rs) (yes : tokensEnabled rs = true) : oneToken choice := by
  simp only [tokensEnabled, Bool.or_eq_true, List.contains_iff_mem] at yes
  exact yes.imp (fun h => ext _ _ h) (fun h => ext _ _ h)

structure Tokens (M : Model) (s : KSort) where
  encode : String → M.Val
  carrier : ∀ t, M.carrier s (encode t)
  literal : ∀ t z, M.token s t z ↔ encode t = z

structure TokenOperations (sig : Signature) (choice : Choice) (M : Model) (s : KSort)
    extends Tokens M s where
  distinct : choice tokenPoint.key = "distinct-elements" →
    ∀ t u, encode t = encode u → t = u
  toText : ∀ h out, Named sig h [s] out "STRING.token2string" →
    domainName? sig out = some strings.hook → ∀ r : Representation strings M out,
    ∀ t z, M.rel h [encode t] z ↔ r.encode t = z
  ofText : ∀ h src, Named sig h [src] s "STRING.string2token" →
    domainName? sig src = some strings.hook → ∀ r : Representation strings M src,
    ∀ t z, M.rel h [r.encode t] z ↔ encode t = z

structure TokenLaws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  index : HookIndex sig
  texts : Interprets strings sig M
  /-- A byte token is read as one value wherever a string token is. -/
  bytes : Interprets Bytes.domain sig M
  token : oneToken choice → ∀ s, hookless sig s = true →
    Nonempty (TokenOperations sig choice M s)
  /-- t440(a) also has a reading without (b). In this case there need
      be no element at all for a spelling, and it could have several. -/
  separate : choice tokenPoint.key = "distinct-texts" → ∀ s, hookless sig s = true →
    ∀ t u z, M.token s t z → M.token s u z → t = u

theorem TokenLaws.of_absent {sig : Signature} {c : Choice} {M : Model}
    (index : HookIndex sig) (texts : Interprets strings sig M)
    (bytes : Interprets Bytes.domain sig M)
    (absent : ∀ s, hookless sig s = false) : TokenLaws sig c M :=
  ⟨index, texts, bytes,
    fun _ s yes => False.elim (Bool.false_ne_true ((absent s).symm.trans yes)),
    fun _ s yes => False.elim (Bool.false_ne_true ((absent s).symm.trans yes))⟩

/-- Reflect overlap to equality of the decoded strings. Only the
    distinct-elements choice provides a witness for each text as well. -/
theorem TokenLaws.apart {sig : Signature} {c : Choice} {M : Model}
    (laws : TokenLaws sig c M)
    (choice : c tokenPoint.key = "distinct-texts" ∨ c tokenPoint.key = "distinct-elements")
    (s : KSort) (marked : hookless sig s = true) (t u : String) (z : M.Val)
    (left : M.token s t z) (right : M.token s u z) : t = u := by
  rcases choice with sep | full
  · exact laws.separate sep s marked t u z left right
  obtain ⟨ops⟩ := laws.token (.inl full) s marked
  exact ops.distinct full t u (((ops.literal t z).mp left).trans ((ops.literal u z).mp right).symm)

theorem Tokens.denotes {M : Model} {s : KSort} (r : Tokens M s)
    (ρ : Valuation M) (t : String) : Value M ρ (.dv s t) (r.encode t) := by
  intro z
  rw [Model.denotes, Model.denote, KSort.subst_id]
  exact r.literal t z

def tokenHost : Host := fun sig rs c =>
  if tokensEnabled rs then
    match c.args with
    | [.dv s t] =>
      if c.key = "STRING.token2string" ∧ hookless sig s = true ∧
          domainName? sig c.op.result = some strings.hook then .value (.dv c.op.result t)
      else if c.key = "STRING.string2token" ∧ hookless sig c.op.result = true ∧
          domainName? sig s = some strings.hook then .value (.dv c.op.result t)
      else .unknown
    | _ => .unknown
  else .unknown

def tokenPlugin : Plugin := ⟨TokenLaws,tokenHost⟩

theorem tokenPlugin_sound : tokenPlugin.Sound := by
  intro sig rs choice ext M sorted laws h ps c ok ρ typed
  change TokenLaws sig choice M at laws
  have checked := CheckedCall.of_call laws.index ok
  change CorrectResult M ρ c (tokenHost sig rs c)
  unfold tokenHost
  split
  next active =>
    have one := enabled_sound ext active
    split
    next s t args =>
      have ts := checked.unary args
      split
      next yes =>
        obtain ⟨key,domain,out⟩ := yes
        obtain ⟨g⟩ := laws.token one s domain
        obtain ⟨r⟩ := laws.texts _ checked.output out
        have law := g.toText _ _ (named_for checked ts rfl key) out r t
        intro z
        rw [args]
        exact ((g.toTokens.denotes ρ t).unary _ z).trans ((law z).trans
          ((Scalar.Spells.text t).denotes r ρ z).symm)
      next =>
        split
        next yes =>
          obtain ⟨key,domain,src⟩ := yes
          obtain ⟨g⟩ := laws.token one _ domain
          have valid : sig.sortOK [] s = true :=
            List.all_eq_true.mp checked.operands s (by rw [ts]; simp)
          obtain ⟨r⟩ := laws.texts _ valid src
          have value : Value M ρ (.dv s t) (r.encode t) := (Scalar.Spells.text t).denotes r ρ
          have law := g.ofText _ _ (named_for checked ts rfl key) src r t
          intro z
          rw [args]
          exact (value.unary _ z).trans ((law z).trans (g.toTokens.denotes ρ t z).symm)
        next => exact True.intro
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Text
