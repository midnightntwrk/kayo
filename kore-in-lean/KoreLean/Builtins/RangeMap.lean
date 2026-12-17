import KoreLean.Builtins.RangeMap.Measures
import KoreLean.Builtins.RangeMap.Listing

/-! RANGEMAP profiles at catalogue stage1-kore-in-k-freeze. This host handles unit,
    elementRng, concat, updateRng, removeRng, difference, updateAll,
    inclusion, size, in_keys, lookup,
    lookupOrDefault, find_range, removeAll at a Set of one range, keys,
    keys_list and values where the text states one answer, choice at the
    empty map, at a map of one key and across permutations of a pair,
    and the matcher's meet of two map
    terms. A map that has a value keeps the writing of its
    text. find_range answers under the merged reading of
    t469 alone. A bound or key that is a Bool or String literal is t806's;
    foreign ranges (t850) and every other key are left to another host. -/

namespace KoreLean.Builtin

namespace RangeMap

/-- The hooks whose result is a Set, a List or a map cut by a Set. -/
def Runtime.listing (u : Runtime) (c : Call) : Result :=
  if c.key = "RANGEMAP.size" then u.size c
  else if c.key = "RANGEMAP.inclusion" then u.inclusion c
  else if c.key = "RANGEMAP.keys" then
    match c.op.args, c.args with
    | [s], [p] => u.keys c s p
    | _, _ => .unknown
  else if c.key = "RANGEMAP.keys_list" then
    match c.op.args, c.args with
    | [s], [p] => u.keysList c s p
    | _, _ => .unknown
  else if c.key = "RANGEMAP.values" then
    match c.op.args, c.args with
    | [s], [p] => u.values c s p
    | _, _ => .unknown
  else if c.key = "RANGEMAP.removeAll" then
    match c.op.args, c.args with
    | [s,_], [p,q] => u.clearing c s p q
    | _, _ => .unknown
  else if c.key.startsWith "RANGEMAP." then u.normalize c
  else .unknown

theorem Runtime.listing_correct {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
    {c : Call} (b : Basis u choice M ρ) (checked : CheckedCall u.sig c) :
    CorrectResult M ρ c (u.listing c) := by
  unfold listing
  split
  · exact size_correct b checked (by assumption)
  split
  · exact inclusion_correct b checked (by assumption)
  split
  next keysKey =>
    split
    · apply keys_correct b checked keysKey <;> assumption
    · exact True.intro
  next =>
    split
    next listKey =>
      split
      · apply keysList_correct b checked listKey <;> assumption
      · exact True.intro
    next =>
      split
      next valuesKey =>
        split
        · apply values_correct b checked valuesKey <;> assumption
        · exact True.intro
      next =>
        split
        next =>
          split
          · apply clearing_correct b
            assumption
          · exact True.intro
        next =>
          split
          · exact normalize_correct b
          · exact True.intro

/-- The hooks whose result is a key, a value, a Bool or a Range. -/
def Runtime.point (u : Runtime) (c : Call) : Result :=
  if c.key = "RANGEMAP.in_keys" then
    match c.op.args, c.args with
    | [t,s], [q,p] => u.member c t s q p
    | _, _ => .unknown
  else if c.key = "RANGEMAP.lookup" then
    match c.op.args, c.args with
    | [s,t], [p,q] => u.lookup c s t p q
    | _, _ => .unknown
  else if c.key = "RANGEMAP.lookupOrDefault" then
    match c.op.args, c.args with
    | [s,t,out], [p,q,d] => u.orDefault c s t out p q d
    | _, _ => .unknown
  else if c.key = "RANGEMAP.find_range" then
    match c.op.args, c.args with
    | [s,t], [p,q] => u.findRange c s t p q
    | _, _ => .unknown
  else
    match c.op.args, c.args with
    | [s], [p] => u.pick c s p
    | _, _ => .unknown

theorem Runtime.point_correct {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M}
    {c : Call} (b : Basis u choice M ρ) (checked : CheckedCall u.sig c)
    (keyed : c.key = "RANGEMAP.in_keys" ∨ c.key = "RANGEMAP.lookup" ∨
      c.key = "RANGEMAP.lookupOrDefault" ∨ c.key = "RANGEMAP.find_range" ∨
      c.key = "RANGEMAP.choice") :
    CorrectResult M ρ c (u.point c) := by
  unfold point
  split
  next memberKey =>
    split
    · apply member_correct b checked memberKey <;> assumption
    · exact True.intro
  next notMember =>
    split
    next lookupKey =>
      split
      · apply lookup_correct b checked lookupKey <;> assumption
      · exact True.intro
    next notLookup =>
      split
      next defaultKey =>
        split
        · apply orDefault_correct b checked defaultKey <;> assumption
        · exact True.intro
      next notDefault =>
        split
        next rangeKey =>
          split
          · apply findRange_correct b checked rangeKey <;> assumption
          · exact True.intro
        next notRange =>
          have choiceKey : c.key = "RANGEMAP.choice" := by
            rcases keyed with h | h | h | h | h
            · exact absurd h notMember
            · exact absurd h notLookup
            · exact absurd h notDefault
            · exact absurd h notRange
            · exact h
          split
          · apply pick_correct b checked choiceKey <;> assumption
          · exact True.intro

def Runtime.run (u : Runtime) (c : Call) : Result :=
  if c.key = "RANGEMAP.in_keys" ∨ c.key = "RANGEMAP.lookup" ∨
      c.key = "RANGEMAP.lookupOrDefault" ∨ c.key = "RANGEMAP.find_range" ∨
      c.key = "RANGEMAP.choice" then u.point c
  else if c.key = "RANGEMAP.removeRng" then
    match c.op.args, c.args with
    | [s,t], [p,q] => u.removal c s t p q
    | _, _ => .unknown
  else if c.key = "RANGEMAP.concat" then u.concat c
  else u.listing c

theorem Runtime.run_correct {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}
    (b : Basis u choice M ρ) (checked : CheckedCall u.sig c) :
    CorrectResult M ρ c (u.run c) := by
  unfold run
  split
  next keyed => exact point_correct b checked keyed
  next =>
    split
    next removeKey =>
      split
      · apply removal_correct b checked removeKey <;> assumption
      · exact True.intro
    next =>
      split
      · exact concat_correct b
      · exact listing_correct b checked

/-- The first nullary sort the text hooks to INT.Int supplies the keys.
    A text that declares none falls back to K's own name for the sort. -/
def keySort (sig : Signature) : KSort :=
  (sig.sentences.findSome? fun
    | .sortDecl d =>
      if d.params.isEmpty && hookName? d.attrs == some integers.hook then
        some (KSort.app d.name [])
      else none
    | _ => none).getD (.app "SortInt" [])

def host : Host := fun sig rs c =>
  let u : Runtime := ⟨sig, rs, keySort sig, reader.accept sig rs, reader.compare sig rs⟩
  if c.key.startsWith "RANGEMAP." && oneInjection sig then u.run c else .unknown

def plugin : Plugin :=
  ⟨fun sig choice M => Laws sig (keySort sig) choice M ∧ reader.spec sig choice M, host⟩

theorem plugin_sound : plugin.Sound := by
  intro sig rs choice ext M sorted spec h ps c ok ρ typed
  change Laws sig (keySort sig) choice M ∧ reader.spec sig choice M at spec
  obtain ⟨atoms⟩ := reader_sound sig rs choice ext M sorted spec.2 ρ typed
  let u : Runtime := ⟨sig, rs, keySort sig, reader.accept sig rs, reader.compare sig rs⟩
  have b : Basis u choice M ρ := ⟨spec.1, spec.2.2.2.2.1, ext, sorted, atoms⟩
  change CorrectResult M ρ c (if c.key.startsWith "RANGEMAP." && oneInjection sig then u.run c else .unknown)
  split
  · exact Runtime.run_correct b (CheckedCall.of_call spec.1.index ok)
  · exact True.intro

end RangeMap

def rangeMapHost : Host := RangeMap.host

def rangeMapPlugin : Plugin := RangeMap.plugin

theorem rangeMapPlugin_sound : rangeMapPlugin.Sound := RangeMap.plugin_sound

end KoreLean.Builtin
