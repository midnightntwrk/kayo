import KoreLean.Builtins.Collections.Lookup

/-! Three library collection families. The item reader is replaceable by
    a semantics-specific one, with its proof supplied once via Reader.Sound. -/

namespace KoreLean.Builtin

namespace Collections

namespace Runtime

def one (c : Call) (f : KSort → Pat → Result) : Result :=
  match c.op.args, c.args with
  | [s], [p] => f s p
  | _, _ => .unknown

def two (c : Call) (f : KSort → KSort → Pat → Pat → Result) : Result :=
  match c.op.args, c.args with
  | [s,t], [p,q] => f s t p q
  | _, _ => .unknown

def run (u : Runtime) (k : Kind) (c : Call) : Result :=
  if c.key = "LIST.sizeMInt" then one c (u.sizeWord c)
  else if c.key = k.sizeKey then one c (u.size k c)
  else if c.key = k.memberKey then
    two c fun t s q p => if t = item then u.member k c s q p else .unknown
  else if c.key = "LIST.get" then two c (u.get c)
  else if c.key = "MAP.lookup" then two c (u.lookup c)
  else u.normalize k c

variable {M : Model} {ρ : Valuation M} {c : Call}

private theorem one_correct {f : KSort → Pat → Result}
    (ok : ∀ s p, c.op.args = [s] → c.args = [p] → CorrectResult M ρ c (f s p)) :
    CorrectResult M ρ c (one c f) := by
  unfold one
  split
  · apply ok <;> assumption
  · exact True.intro

private theorem two_correct {f : KSort → KSort → Pat → Pat → Result}
    (ok : ∀ s t p q, c.op.args = [s,t] → c.args = [p,q] → CorrectResult M ρ c (f s t p q)) :
    CorrectResult M ρ c (two c f) := by
  unfold two
  split
  · apply ok <;> assumption
  · exact True.intro

theorem run_correct {u : Runtime} {choice : Choice} (b : Basis u choice M ρ c) (k : Kind) :
    CorrectResult M ρ c (u.run k c) := by
  unfold run
  split
  · exact one_correct fun _ _ ts ps => sizeWord_correct b (by assumption) ts ps
  split
  next sizeKey => exact one_correct fun _ _ ts ps => size_correct b sizeKey ts ps
  next =>
    split
    next memberKey =>
      apply two_correct
      intro t s q p ts ps
      change CorrectResult M ρ c (if t = item then u.member k c s q p else .unknown)
      split
      next eq => exact member_correct b memberKey ts eq ps
      next => exact True.intro
    next =>
      split
      next getKey => exact two_correct fun _ _ _ _ ts ps => get_correct b getKey ts ps
      next =>
        split
        next lookupKey => exact two_correct fun _ _ _ _ ts ps => lookup_correct b lookupKey ts ps
        next => exact normalize_correct b k

end Runtime

def host (reader : Reader) : Host := fun sig rs c =>
  let u : Runtime := ⟨sig, rs, reader.accept sig rs, reader.compare sig rs, reader.index sig rs⟩
  if c.key.startsWith "LIST." then u.run .list c
  else if c.key.startsWith "SET." then u.run .set c
  else if c.key.startsWith "MAP." then u.run .map c
  else .unknown

def plugin (reader : Reader) : Plugin :=
  ⟨fun sig choice M => Laws sig choice M ∧ reader.spec sig choice M, host reader⟩

theorem plugin_sound {reader : Reader} (sound : reader.Sound) : (plugin reader).Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig choice M ∧ reader.spec sig choice M at spec
  obtain ⟨atoms⟩ := sound sig rs choice ext M sorted spec.2 ρ typed
  let u : Runtime := ⟨sig, rs, reader.accept sig rs, reader.compare sig rs, reader.index sig rs⟩
  have b : Basis u choice M ρ c :=
    ⟨spec.1, ext, atoms, CheckedCall.of_call spec.1.index ok⟩
  change CorrectResult M ρ c (host reader sig rs c)
  unfold host
  split
  · exact Runtime.run_correct b .list
  · split
    · exact Runtime.run_correct b .set
    · split
      · exact Runtime.run_correct b .map
      · exact True.intro

end Collections

def collectionsHost : Host := Collections.host Collections.Reader.standard

def collectionsPlugin : Plugin := Collections.plugin Collections.Reader.standard

theorem collectionsPlugin_sound : collectionsPlugin.Sound :=
  Collections.plugin_sound Collections.Reader.standard_sound

end KoreLean.Builtin
