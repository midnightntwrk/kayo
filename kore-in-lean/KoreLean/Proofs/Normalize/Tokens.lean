import KoreLean.Builtins.Text.Tokens
import KoreLean.Builtins.MInt
import KoreLean.Proofs.WrittenFacts
import KoreLean.Builtins.ScalarProof.Tokens
import KoreLean.Proofs.Uniqueness
import KoreLean.Proofs.Sorting

namespace KoreLean.Exec

/-- A successful scalar read provides both existence and reflection of
    equality. These facts are local to a single sort. No condition is
    imposed on spellings that the recognizer cannot decode. -/
def KeyFacts (sig : Signature) (key : KSort → String → Option String) (M : Model) : Prop :=
  ∀ s, sig.sortOK [] s = true →
  ∀ t u a b, key s t = some a → key s u = some b →
    ∃ x y, (∀ z, M.token s t z ↔ x = z) ∧ (∀ z, M.token s u z ↔ y = z) ∧ (x = y ↔ a = b)

abbrev TokenFacts (ctx : Context) (M : Model) : Prop := KeyFacts ctx.sig ctx.scalar? M

/-- The same facts at every literal the normalizer reads, a word at the
    agreed width of its sort included. -/
abbrev LiteralFacts (ctx : Context) (M : Model) : Prop := KeyFacts ctx.sig ctx.literal? M

namespace TokenFacts

open Builtin

variable {ctx : Context} {M : Model} {s : KSort} {t u a b : String}

private theorem bool_token {t a : String}
    (ok : (if t == "true" || t == "false" then some t else none) = some a) :
    ∃ x : Bool, t = toString x ∧ a = toString x := by
  split at ok
  next spell =>
    have eq := Option.some.inj ok
    subst a
    simp only [Bool.or_eq_true, beq_iff_eq] at spell
    rcases spell with rfl | rfl
    · exact ⟨true, rfl, rfl⟩
    · exact ⟨false, rfl, rfl⟩
  · contradiction

private theorem same {d : Builtin.Domain} (r : Representation d M s)
    (x y : d.Carrier) : r.encode x = r.encode y ↔ x = y :=
  ⟨r.injective x y, congrArg r.encode⟩

theorem of_scalars {choice : Choice} (laws : ScalarLaws ctx.sig M)
    (tokens : Text.TokenLaws ctx.sig choice M) (vars : Interprets Substitution.domain ctx.sig M)
    (ext : ExtendsReadings choice ctx.readings) :
    TokenFacts ctx M := by
  intro s ty t u a b left right
  unfold Context.scalar? at left right
  cases hook : domainName? ctx.sig s with
  | none =>
    cases mode : Text.distinctTokens ctx.sig ctx.readings s with
    | false => simp [hook, mode] at left
    | true =>
      simp only [hook, mode, ite_true, Option.some.injEq] at left right
      subst a
      subst b
      obtain ⟨kind,reading⟩ := Bool.and_eq_true_iff.mp mode
      have fixed : choice Text.tokenPoint.key = "distinct-elements" :=
        ext.of_selected (p := Text.tokenPoint) (eq_of_beq reading)
      obtain ⟨ops⟩ := tokens.token (.inl fixed) s kind
      exact ⟨ops.encode t, ops.encode u, ops.literal t, ops.literal u,
        ops.distinct fixed t u, congrArg ops.encode⟩
  | some name =>
    rw [hook] at left right
    by_cases int : name = "INT.Int"
    · subst name
      obtain ⟨r⟩ := laws.ints s ty hook
      change (intToken? t).bind (fun i => some (toString i)) = some a at left
      change (intToken? u).bind (fun i => some (toString i)) = some b at right
      obtain ⟨x, hx, px⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨y, hy, py⟩ := Option.bind_eq_some_iff.mp right
      have ax := Option.some.inj px
      have by' := Option.some.inj py
      subst a
      subst b
      refine ⟨r.encode x, r.encode y, int_token_iff r hx, int_token_iff r hy, (same r x y).trans ?_⟩
      refine ⟨congrArg toString, ?_⟩
      intro eq
      have h := intToken?_repr x
      rw [eq, intToken?_repr] at h
      exact (Option.some.inj h).symm
    by_cases bool : name = "BOOL.Bool"
    · subst name
      obtain ⟨r⟩ := laws.bools s ty hook
      obtain ⟨x, rfl, rfl⟩ := bool_token (t := t) left
      obtain ⟨y, rfl, rfl⟩ := bool_token (t := u) right
      have lx := Scalar.Spells.printBool x
      have ly := Scalar.Spells.printBool y
      refine ⟨r.encode x, r.encode y, r.literal_iff lx.valid lx.unique,
        r.literal_iff ly.valid ly.unique, (same r x y).trans ?_⟩
      exact ⟨congrArg toString, fun eq => ly.unique x eq.symm⟩
    by_cases kv : name = "KVAR.KVar"
    · subst name
      obtain ⟨r⟩ := vars s ty hook
      have read {t a : String} (hit : Context.scalarAt? "KVAR.KVar" t = some a) :
          Substitution.valid t = true ∧ t = a := by
        change (if Substitution.valid t then some t else none) = some a at hit
        split at hit
        · exact ⟨by assumption, Option.some.inj hit⟩
        · contradiction
      obtain ⟨vt,rfl⟩ := read left
      obtain ⟨vu,rfl⟩ := read right
      have l := Substitution.spells vt
      have m := Substitution.spells vu
      exact ⟨_,_,r.literal_iff l.valid l.unique,r.literal_iff m.valid m.unique,
        (same r _ _).trans ⟨congrArg Subtype.val,fun eq => Subtype.ext eq⟩⟩
    by_cases str : name = "STRING.String"
    · subst name
      obtain ⟨r⟩ := laws.texts s ty hook
      have ax : t = a := Option.some.inj left
      have by' : u = b := Option.some.inj right
      subst a
      subst b
      have l := Scalar.Spells.text t
      have m := Scalar.Spells.text u
      exact ⟨r.encode t, r.encode u, r.literal_iff l.valid l.unique,
        r.literal_iff m.valid m.unique, same r t u⟩
    by_cases octets : name = "BYTES.Bytes"
    · subst name
      obtain ⟨r⟩ := tokens.bytes s ty hook
      change (Bytes.decode t).map Bytes.encode = some a at left
      change (Bytes.decode u).map Bytes.encode = some b at right
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp left
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp right
      have l := Bytes.spells hx
      have m := Bytes.spells hy
      refine ⟨r.encode x, r.encode y, r.literal_iff l.valid l.unique,
        r.literal_iff m.valid m.unique, (same r x y).trans ⟨congrArg Bytes.encode, ?_⟩⟩
      intro eq
      have back := Bytes.decode_encode x
      rw [eq, Bytes.decode_encode] at back
      exact (Option.some.inj back).symm
    change Context.scalarAt? name t = some a at left
    simp [Context.scalarAt?, int, bool, kv, str, octets] at left

end TokenFacts

namespace KeyFacts

variable {sig : Signature} {key : KSort → String → Option String} {M : Model} {s : KSort}
  {t u a b : String}

theorem typed (h : KeyFacts sig key M) (σ : SortEnv) (s : KSort) (t : String)
    (nodes : (Pat.dv s t).every (P1.nodeOK sig []) = true)
    (read : (key s t).isSome = true) :
    ∃ x, ∀ z, M.token (s.subst σ) t z ↔ z = x := by
  obtain ⟨a, code⟩ := Option.isSome_iff_exists.mp read
  have ty := P1.checked_local (s := s) nodes (.head _)
  obtain ⟨x, _, spell, _, _⟩ := h s ty t t a a code code
  rw [P1.checked_subst σ nodes (s := s) (.head _)]
  exact ⟨x, fun z => (spell z).trans eq_comm⟩

theorem value (h : KeyFacts sig key M) (ty : sig.sortOK [] s = true)
    (ok : (key s t).isSome = true) :
    Inhabits (M.token s t) ∧ AtMostOne (M.token s t) := by
  obtain ⟨a, code⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨x, _, spell, _, _⟩ := h s ty t t a a code code
  exact ⟨⟨x, (spell x).mpr rfl⟩,
    fun y z hy hz => ((spell y).mp hy).symm.trans ((spell z).mp hz)⟩

theorem agree (h : KeyFacts sig key M) (ty : sig.sortOK [] s = true)
    (left : key s t = some a) (right : key s u = some b) :
    SameRegion (M.token s t) (M.token s u) ↔ a = b := by
  obtain ⟨x, y, hx, hy, same⟩ := h s ty t u a b left right
  constructor
  · intro eq
    exact same.mp ((hx y).mp ((eq y).mpr ((hy y).mpr rfl)))
  · intro eq z
    rw [hx, hy, same.mpr eq]

theorem apart (h : KeyFacts sig key M) (ty : sig.sortOK [] s = true)
    (left : key s t = some a) (right : key s u = some b)
    (ne : a ≠ b) (z : M.Val) (l : M.token s t z) (r : M.token s u z) : False := by
  obtain ⟨_, _, hx, hy, same⟩ := h s ty t u a b left right
  exact ne (same.mp (((hx z).mp l).trans ((hy z).mp r).symm))

end KeyFacts

namespace LiteralFacts

open Builtin

private theorem word_key {rs : Readings} {w : Nat} {t a : String}
    (ok : Context.wordKey? rs w t = some a) :
    ∃ x : BitVec w, MInt.parse? rs w t = some x ∧ MInt.parse? rs w a = some x ∧
      a = MInt.printWord x := by
  unfold Context.wordKey? at ok
  obtain ⟨x, read, rest⟩ := Option.bind_eq_some_iff.mp ok
  split at rest
  next back =>
    cases rest
    exact ⟨x, read, back, rfl⟩
  · contradiction

open BinaryFloat in
private theorem float_key {rs : Readings} {c : Choice} {t a : String}
    (ext : ExtendsReadings c rs) (ok : Context.floatKey? rs t = some a) :
    ∃ x, Reads c t x ∧ Identified c x ∧ parse? rs a = some x ∧ a = printFloat x := by
  unfold Context.floatKey? at ok
  obtain ⟨x, read, rest⟩ := CheckedCall.bind_some ok
  obtain ⟨fixed, rest⟩ := CheckedCall.guard_some rest
  obtain ⟨back, result⟩ := CheckedCall.guard_some rest
  cases result
  exact ⟨x, parse_sound ext read, identified_sound ext fixed, back, rfl⟩

/-- Extend the scalar keys with words at an agreed width and Float
    literals whose identity and round-trip spelling are established. -/
theorem of_domains {ctx : Context} {choice : Choice} {M : Model}
    (ext : ExtendsReadings choice ctx.readings) (words : MInt.Laws ctx.sig choice M)
    (floats : BinaryFloat.Laws ctx.sig choice M)
    (tokens : TokenFacts ctx M) : LiteralFacts ctx M := by
  intro s ty t u a b left right
  unfold Context.literal? at left right
  cases width : ctx.wordWidth? s with
  | none =>
    simp only [width] at left right
    split at left
    next active =>
      simp only [active, ↓reduceIte] at right
      obtain ⟨hook, seen⟩ := Bool.and_eq_true_iff.mp active
      obtain ⟨r, _⟩ := floats.models
      obtain ⟨x, tx, ix, backX, rfl⟩ := float_key ext left
      obtain ⟨y, uy, iy, backY, rfl⟩ := float_key ext right
      obtain ⟨v, _, valX⟩ := r.token s ty (eq_of_beq hook) t x tx
      obtain ⟨w, _, valY⟩ := r.token s ty (eq_of_beq hook) u y uy
      have same := r.identity seen s (eq_of_beq hook) tx uy ix iy v w
        ((valX v).mpr rfl) ((valY w).mpr rfl)
      refine ⟨v, w, valX, valY, same.trans ?_⟩
      refine ⟨congrArg BinaryFloat.printFloat, fun eq => ?_⟩
      rw [eq] at backX
      exact Option.some.inj (backX.symm.trans backY)
    next off =>
      simp only [off] at right
      exact tokens s ty t u a b left right
  | some w =>
    rw [width] at left right
    obtain ⟨g⟩ := words.instances s w (MInt.agreedWidth_sound ext width)
    obtain ⟨x, readX, backX, rfl⟩ := word_key left
    obtain ⟨y, readY, backY, rfl⟩ := word_key right
    have spellX := MInt.spells ext readX
    have spellY := MInt.spells ext readY
    refine ⟨g.rep.encode x, g.rep.encode y, g.rep.literal_iff spellX.valid spellX.unique,
      g.rep.literal_iff spellY.valid spellY.unique, ?_⟩
    constructor
    · intro same
      rw [g.rep.injective x y same]
    · intro same
      rw [same] at backX
      rw [Option.some.inj (backX.symm.trans backY)]

end LiteralFacts
end KoreLean.Exec
