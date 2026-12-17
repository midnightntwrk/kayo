import KoreLean.Builtins.Collections.Operations
import KoreLean.Interpreter.Rounds

/-! String buffers, kk:t474. A buffer is determined by its content and
    no token names one, so a buffer value is written as the text's own
    term over the empty buffer. -/

namespace KoreLean.Builtin

abbrev buffers : Domain := collection "BUFFER.StringBuffer" String

namespace Buffer

open Collections (Named named Value)

/-- Graphs at the declared library profiles only. Each production is
    total, and the impure mark on the empty buffer states nothing. -/
structure Operations (sig : Signature) (M : Model) (s : KSort)
    extends Representation buffers M s where
  empty : ∀ h, Named sig h [] s "BUFFER.empty" →
    ∀ z, M.rel h [] z ↔ encode "" = z
  concat : ∀ h t, Named sig h [s,t] s "BUFFER.concat" →
    domainName? sig t = some strings.hook →
    ∀ (w : Representation strings M t) b x z,
      M.rel h [encode b, w.encode x] z ↔ encode (b ++ x) = z
  content : ∀ h t, Named sig h [s] t "BUFFER.toString" →
    domainName? sig t = some strings.hook →
    ∀ (w : Representation strings M t) b z,
      M.rel h [encode b] z ↔ w.encode b = z

/-- A tokenless carrier admits many encodings. Select one encoding together
    with all its graphs for each declared buffer sort. -/
structure Laws (sig : Signature) (M : Model) : Prop where
  index : HookIndex sig
  texts : Interprets strings sig M
  values : ∀ s, sig.sortOK [] s = true → domainName? sig s = some buffers.hook →
    Nonempty (Operations sig M s)

/-- The empty buffer's head and the content appended to it. The budget
    only bounds descent, and an exhausted traversal declines to answer. -/
def read (sig : Signature) (s : KSort) : Nat → Pat → Option (Head × String)
  | 0, _ => none
  | _ + 1, .app e [] => if named sig e [] s "BUFFER.empty" then some (e, "") else none
  | fuel + 1, .app g [q, .dv t x] =>
    if named sig g [s,t] s "BUFFER.concat" ∧ domainName? sig t = some strings.hook ∧
        sig.sortOK [] t = true then
      (read sig s fuel q).map fun found => (found.1, found.2 ++ x)
    else none
  | _, _ => none

def write (concat unit : Head) (t : KSort) (b : String) : Pat :=
  if b = "" then .app unit [] else .app concat [.app unit [], .dv t b]

def run (sig : Signature) (c : Call) : Result :=
  match c.op.args, c.args with
  | [], [] =>
    if c.key = "BUFFER.empty" ∧ domainName? sig c.op.result = some buffers.hook then
      .singleton (.app c.op.head [])
    else .unknown
  | [s], [p] =>
    if c.key = "BUFFER.toString" ∧ domainName? sig s = some buffers.hook ∧
        domainName? sig c.op.result = some strings.hook then
      match read sig s p.nodeCount p with
      | some found => .singleton (.dv c.op.result found.2)
      | none => .unknown
    else .unknown
  | [s,t], [p, .dv u x] =>
    if c.key = "BUFFER.concat" ∧ c.op.result = s ∧ u = t ∧
        domainName? sig s = some buffers.hook ∧ domainName? sig t = some strings.hook then
      match read sig s p.nodeCount p with
      | some found => .singleton (write c.op.head found.1 t (found.2 ++ x))
      | none => .unknown
    else .unknown
  | _, _ => .unknown

variable {sig : Signature} {M : Model} {ρ : Valuation M} {s : KSort}

theorem unit_value (r : Operations sig M s) {e : Head} (unit : Named sig e [] s "BUFFER.empty") :
    Value M ρ (.app e []) (r.encode "") := by
  intro z
  rw [Model.denotes, Model.app_nullary, Head.subst_id]
  exact r.empty e unit z

theorem token_value {t : KSort} (w : Representation strings M t) (x : String) :
    Value M ρ (.dv t x) (w.encode x) :=
  fun z => (Scalar.Spells.text x).denotes w ρ z

theorem append_value (r : Operations sig M s) {g : Head} {t : KSort} {q : Pat} {b x : String}
    (concat : Named sig g [s,t] s "BUFFER.concat")
    (text : domainName? sig t = some strings.hook) (w : Representation strings M t)
    (left : Value M ρ q (r.encode b)) :
    Value M ρ (.app g [q, .dv t x]) (r.encode (b ++ x)) := by
  intro z
  rw [Model.denotes, Model.app_binary, Head.subst_id]
  have law := r.concat g t concat text w b x z
  constructor
  · rintro ⟨u, v, hu, hv, rel⟩
    rw [← (left u).mp hu, ← (token_value w x v).mp hv] at rel
    exact law.mp rel
  · exact fun eq => ⟨_, _, (left _).mpr rfl, (token_value w x _).mpr rfl, law.mpr eq⟩

theorem read_sound (laws : Laws sig M) (r : Operations sig M s) {n : Nat} {p : Pat} {found : Head × String}
    (ok : read sig s n p = some found) :
    Named sig found.1 [] s "BUFFER.empty" ∧ Value M ρ p (r.encode found.2) := by
  induction n generalizing p found with
  | zero => contradiction
  | succ n ih =>
    cases p with
    | app g args =>
      cases args with
      | nil =>
        rw [read] at ok
        split at ok
        next unit =>
          rw [← Option.some.inj ok]
          exact ⟨Collections.named_sound unit, unit_value r (Collections.named_sound unit)⟩
        next => contradiction
      | cons q rest =>
        cases rest with
        | nil => simp [read] at ok
        | cons d rest =>
          cases rest with
          | cons => simp [read] at ok
          | nil =>
            cases d with
            | dv t x =>
              rw [read] at ok
              split at ok
              next shape =>
                obtain ⟨inner, hit, eq⟩ := Option.map_eq_some_iff.mp ok
                obtain ⟨unit, value⟩ := ih hit
                obtain ⟨w⟩ := laws.texts t shape.2.2 shape.2.1
                rw [← eq]
                exact ⟨unit, append_value r (Collections.named_sound shape.1)
                  shape.2.1 w value⟩
              next => contradiction
            | _ => simp [read] at ok
    | _ => simp [read] at ok

theorem write_value (r : Operations sig M s) {g e : Head} {t : KSort} (b : String)
    (concat : Named sig g [s,t] s "BUFFER.concat") (unit : Named sig e [] s "BUFFER.empty")
    (text : domainName? sig t = some strings.hook) (w : Representation strings M t) :
    Value M ρ (write g e t b) (r.encode b) := by
  unfold write
  split
  next none =>
    rw [none]
    exact unit_value r unit
  next =>
    have value := append_value (ρ := ρ) (x := b) r concat text w
      (unit_value r unit)
    rw [String.empty_append] at value
    exact value

private theorem one {c : Call} {p : Pat} {v : M.Val}
    (call : Value M ρ (.app c.op.head c.args) v) (value : Value M ρ p v) :
    CorrectResult M ρ c (.singleton p) :=
  ⟨fun z => (call z).trans (value z).symm, v, fun y => (call y).trans eq_comm⟩

theorem run_correct (laws : Laws sig M) {c : Call} (checked : CheckedCall sig c) :
    CorrectResult M ρ c (run sig c) := by
  unfold run
  split
  next ts ps =>
    split
    next ok =>
      obtain ⟨r⟩ := laws.values _ checked.output ok.2
      have unit := Collections.named_for checked ts rfl ok.1
      have value : Value M ρ (.app c.op.head c.args) (r.encode "") := by
        rw [ps]
        exact unit_value r unit
      rw [ps] at value
      exact one (by rw [ps]; exact value) value
    next => exact True.intro
  next s p ts ps =>
    split
    next ok =>
      cases hit : read sig s p.nodeCount p with
      | none => exact True.intro
      | some found =>
        have sorts := checked.operands
        rw [ts] at sorts
        obtain ⟨r⟩ := laws.values s (by simpa using sorts) ok.2.1
        obtain ⟨w⟩ := laws.texts _ checked.output ok.2.2
        obtain ⟨_, value⟩ := read_sound (ρ := ρ) laws r hit
        have named := Collections.named_for checked ts rfl ok.1
        have call : Value M ρ (.app c.op.head c.args) (w.encode found.2) := by
          rw [ps]
          intro z
          exact (value.unary c.op.head z).trans (r.content _ _ named ok.2.2 w _ z)
        exact one call (token_value w found.2)
    next => exact True.intro
  next s t p u x ts ps =>
    split
    next ok =>
      obtain ⟨key, out, same, domain, text⟩ := ok
      subst u
      cases hit : read sig s p.nodeCount p with
      | none => exact True.intro
      | some found =>
        have sorts := checked.operands
        rw [ts] at sorts
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at sorts
        obtain ⟨r⟩ := laws.values s sorts.1 domain
        obtain ⟨w⟩ := laws.texts t sorts.2 text
        obtain ⟨unit, value⟩ := read_sound (ρ := ρ) laws r hit
        have named : Named sig c.op.head [s,t] s "BUFFER.concat" :=
          Collections.named_for checked ts out key
        have call : Value M ρ (.app c.op.head c.args) (r.encode (found.2 ++ x)) := by
          rw [ps]
          exact append_value r named text w value
        exact one call (write_value r _ named unit text w)
    next => exact True.intro
  next => exact True.intro

end Buffer

def bufferPlugin : Plugin := ⟨fun sig _ M => Buffer.Laws sig M, fun sig _ c => Buffer.run sig c⟩

theorem bufferPlugin_sound : bufferPlugin.Sound := by
  intro sig rs c ext M sorted laws h ps call ok ρ typed
  change Buffer.Laws sig M at laws
  exact Buffer.run_correct laws (CheckedCall.of_call laws.index ok)

end KoreLean.Builtin
