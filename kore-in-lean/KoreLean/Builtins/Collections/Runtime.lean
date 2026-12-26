import KoreLean.Builtins.Collections.Order.Pattern
import KoreLean.Builtins.Collections.Operations

namespace KoreLean.Builtin.Collections

structure Runtime where
  sig : Signature
  rs : Readings
  accept : Pat → Bool
  cmp : Pat → Pat → Option Bool
  index : Indexer cmp

structure Basis (u : Runtime) (choice : Choice) (M : Model) (ρ : Valuation M) (c : Call) where
  laws : Laws u.sig choice M
  selected : ExtendsReadings choice u.rs
  atoms : Items M ρ u.accept u.cmp
  checked : CheckedCall u.sig c

theorem liftRows_length {α β : Type} (f : α → β) (xs : Rows α) :
    (liftRows f xs).length = xs.length := by
  simp only [liftRows, List.length_map]

private def spineHeight (concat : Head) : Pat → Nat
  | .app h [p,q] =>
    if h = concat then max (spineHeight concat p) (spineHeight concat q) + 1 else 1
  | _ => 1

private theorem unpack_height (k : Kind) (r : Roles) (accept : Pat → Bool)
    (n m : Nat) (p : Pat) (enough : spineHeight r.concat p ≤ n) (extra : spineHeight r.concat p ≤ m) :
    unpack k r accept n p = unpack k r accept m p := by
  induction n generalizing p m with
  | zero =>
    unfold spineHeight at enough
    split at enough
    · split at enough <;> omega
    · contradiction
  | succ n ih =>
    rcases m with _ | m
    · unfold spineHeight at extra
      split at extra
      · split at extra <;> omega
      · contradiction
    cases p with
    | app h ps =>
      rcases ps with _ | ⟨p, _ | ⟨q, _ | ⟨v,ps⟩⟩⟩
      · rfl
      · rfl
      · by_cases eq : h = r.concat
        · simp only [spineHeight,eq,ite_true,Nat.add_le_add_iff_right,Nat.max_le] at enough extra
          simp only [eq,ite_true,unpack]
          rw [ih m p enough.1 extra.1, ih m q enough.2 extra.2]
        · simp [eq,unpack]
      · rfl
    | _ => rfl

private theorem height_le (concat : Head) (p : Pat) :
    spineHeight concat p ≤ p.fold (fun _ ns => ns.foldl max 0 + 1) := by
  cases p with
  | app h ps =>
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨v,ps⟩⟩⟩
    · exact Nat.le_refl _
    · simp [spineHeight,Pat.fold]
    · simp only [spineHeight, Pat.fold, Pat.foldList, List.foldl_cons, List.foldl_nil, Nat.zero_max]
      have ha := height_le concat a
      have hb := height_le concat b
      split <;> omega
    · simp [spineHeight,Pat.fold]
  | _ => simp [spineHeight,Pat.fold]

def readSpine (k : Kind) (r : Roles) (accept : Pat → Bool) (p : Pat) :=
  unpack k r accept (spineHeight r.concat p) p

@[csimp] theorem read_eq_spine : read = readSpine := by
  funext k r accept p
  exact unpack_height k r accept _ _ p (height_le _ _) (Nat.le_refl _)

namespace Runtime

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def checkKeys (u : Runtime) (k : Kind) (xs : Rows Pat) := status k u.cmp xs

def indexedKeys (u : Runtime) (k : Kind) (xs : Rows Pat) : Option Bool :=
  if k = .list then some true else
    KeyBuckets.uniqueIndexed u.index xs

@[csimp] theorem checkKeys_eq_indexed : @checkKeys = @indexedKeys := by
  funext u k xs
  simp only [checkKeys, status, indexedKeys, KeyBuckets.uniqueIndexed_eq]

private def inOrder (a b : Pat × Pat) : Bool :=
  !PatternOrder.before (PatternOrder.key b.1) (PatternOrder.key a.1)

def ordered (k : Kind) (xs : Rows Pat) : Rows Pat :=
  if k = .list then xs else xs.mergeSort inOrder

private def decorate (x : Pat × Pat) := (PatternOrder.key x.1, x)

def orderedFast (k : Kind) (xs : Rows Pat) : Rows Pat :=
  if k = .list then xs else
    ((xs.map decorate).mergeSort (fun a b => !PatternOrder.before b.1 a.1)).map Prod.snd

@[csimp] theorem ordered_eq_fast : @ordered = @orderedFast := by
  funext k xs
  unfold ordered orderedFast
  split
  · rfl
  · rw [List.map_mergeSort (s := inOrder)]
    · simp [List.map_map, Function.comp_def, decorate]
    · intro a ha b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      rfl

theorem ordered_perm (k : Kind) (xs : Rows Pat) : (ordered k xs).Perm xs := by
  unfold ordered
  split
  · exact .refl _
  · exact List.mergeSort_perm _ _

theorem ordered_sound {k : Kind} {r : Roles} {accept : Pat → Bool} {compare : Pat → Pat → Option Bool}
    (g : Algebra M k r) (a : Items M ρ accept compare)
    {p : Pat} {xs : Rows Pat} (rows : read k r accept p = some xs)
    (ok : status k compare xs = some true) :
    SameRegion (M.denotes ρ p) (M.denotes ρ (write k r (ordered k xs))) ∧
    ∃ z, ∀ y, M.denotes ρ p y ↔ y = z := by
  obtain ⟨ready, value⟩ := read_sound g a rows
  have valid := (status_sound a ready ok).mp rfl
  refine ⟨?_, g.pack _, fun y => (value y).trans ((and_iff_right valid).trans eq_comm)⟩
  unfold ordered
  split
  · exact normalize_sound g a rows
  next ne =>
    let le := inOrder
    have perm := (List.mergeSort_perm xs le).symm
    have ready' : Ready k (fun q => accept q = true) (xs.mergeSort le) :=
      fun e h => ready e (perm.mem_iff.mpr h)
    have lift : (liftRows a.value xs).Perm (liftRows a.value (xs.mergeSort le)) :=
      perm.map _
    have same := g.permute ne _ _ (a.ready ready) valid lift
    have valid' : Valid k (liftRows a.value (xs.mergeSort le)) :=
      .inr ((lift.map Prod.fst).nodup_iff.mp (valid.resolve_left ne))
    intro z
    exact (value z).trans ((and_iff_right valid).trans
      ((congrArg (· = z) same).to_iff.trans
        ((and_iff_right valid').symm.trans (write_sound g a ready' z).symm)))

def normalizeUsing (resolve : Signature → Kind → KSort → Option Roles)
    (u : Runtime) (k : Kind) (c : Call) : Result :=
  match resolve u.sig k c.op.result with
  | none => .unknown
  | some r =>
    match read k r u.accept (.app c.op.head c.args) with
    | none => .unknown
    | some xs =>
      match u.checkKeys k xs with
      | some false => .undefined
      | some true => .singleton (write k r (ordered k xs))
      | none => .value (write k r xs)

def normalize := normalizeUsing roles?

theorem normalize_correct (b : Basis u choice M ρ c) (k : Kind) :
    CorrectResult M ρ c (u.normalize k c) := by
  unfold normalize normalizeUsing checkKeys
  cases role : roles? u.sig k c.op.result with
  | none => exact True.intro
  | some r =>
    obtain ⟨g⟩ := b.laws.ops role
    simp only
    cases rows : read k r u.accept (.app c.op.head c.args) with
    | none => exact True.intro
    | some xs =>
      simp only
      cases invalid : status k u.cmp xs with
      | none => exact normalize_sound g.toAlgebra b.atoms rows
      | some flag =>
        cases flag with
        | true => exact ordered_sound g.toAlgebra b.atoms rows invalid
        | false =>
          obtain ⟨good, value⟩ := read_sound g.toAlgebra b.atoms rows
          rintro ⟨z,hz⟩
          exact Bool.false_ne_true ((status_sound b.atoms good invalid).mpr ((value z).mp hz).1)

/-- Reduce a query on a single collection only after proving the key
    presentations admissible. Unknown equality can block this reduction. -/
def withRows (u : Runtime) (k : Kind) (s : KSort) (p : Pat) (use : Rows Pat → Result) : Result :=
  match roles? u.sig k s with
  | none => .unknown
  | some r =>
    match read k r u.accept p with
    | none => .unknown
    | some xs => if u.checkKeys k xs = some true then use xs else .unknown

theorem withRows_correct (b : Basis u choice M ρ c) {k : Kind} {s : KSort} {p : Pat}
    {use : Rows Pat → Result}
    (step : ∀ (r : Roles), r.sort = s → ∀ g : Operations u.sig choice M k r,
      ∀ xs, Ready k (fun q => u.accept q = true) xs →
        Usable M k (liftRows b.atoms.value xs) →
        Value M ρ p (g.pack (liftRows b.atoms.value xs)) →
        CorrectResult M ρ c (use xs)) :
    CorrectResult M ρ c (u.withRows k s p use) := by
  unfold withRows
  cases role : roles? u.sig k s with
  | none => exact True.intro
  | some r =>
    obtain ⟨known, sort⟩ := roles_sound role
    obtain ⟨g⟩ := b.laws.ops role
    simp only
    cases rows : read k r u.accept p with
    | none => exact True.intro
    | some xs =>
      simp only
      split
      next ok =>
        obtain ⟨good, value⟩ := read_sound g.toAlgebra b.atoms rows
        have valid := (status_sound b.atoms good ok).mp rfl
        exact step r sort g xs good ⟨b.atoms.ready good, valid⟩
          (fun z => (value z).trans (and_iff_right valid))
      next => exact True.intro

def sizeWord (u : Runtime) (c : Call) (s : KSort) (p : Pat) : Result :=
  match MInt.semanticWidth? u.sig u.rs c.op.result with
  | none => .unknown
  | some w =>
    u.withRows .list s p fun xs =>
      if MInt.smallUnsignedFits xs.length w then MInt.emitSmallUnsigned c.op.result w xs.length
      else if absentWord u.rs then .undefined else .unknown

theorem sizeWord_correct (b : Basis u choice M ρ c) {s : KSort} {p : Pat}
    (hk : c.key = "LIST.sizeMInt") (types : c.op.args = [s]) (args : c.args = [p]) :
    CorrectResult M ρ c (u.sizeWord c s p) := by
  unfold sizeWord
  split
  · exact True.intro
  next w resolved =>
    apply withRows_correct b
    intro r sort g xs _ usable value
    subst s
    have width := MInt.semanticWidth_sound b.selected resolved
    obtain ⟨rep, law⟩ := g.sizeWord rfl _ _ (named_for b.checked types rfl hk)
      w width
    split
    next =>
      apply MInt.emitSmallUnsigned_sound b.selected rep
      intro x fits z
      rw [args]
      apply (value.unary _ z).trans
      exact law _ usable _ (by rw [liftRows_length]; exact fits) z
    next large =>
      have overflow := Nat.not_lt.mp (mt (MInt.smallUnsignedFits_iff width.1).mpr large)
      split
      next off =>
        have empty := g.sizeOverflow rfl _ _ (named_for b.checked types rfl hk)
          w width (absentWord_sound b.selected off)
          _ usable (by rw [liftRows_length]; exact overflow)
        rintro ⟨z,hz⟩
        rw [args] at hz
        exact empty z ((value.unary _ z).mp hz)
      · exact True.intro

def size (u : Runtime) (k : Kind) (c : Call) (s : KSort) (p : Pat) : Result :=
  if domainName? u.sig c.op.result = some integers.hook then
    u.withRows k s p fun xs => .value (.dv c.op.result (toString (Int.ofNat xs.length)))
  else .unknown

theorem size_correct (b : Basis u choice M ρ c) {k : Kind} {s : KSort} {p : Pat}
    (hk : c.key = k.sizeKey) (types : c.op.args = [s]) (args : c.args = [p]) :
    CorrectResult M ρ c (u.size k c s p) := by
  unfold size
  split
  next out =>
    obtain ⟨ri⟩ := b.laws.ints _ b.checked.output out
    apply withRows_correct b
    intro r sort g xs _ usable val
    subst s
    have law := g.size _ _ (named_for b.checked types rfl hk) out ri _ usable
    intro z
    rw [args]
    rw [liftRows_length] at law
    exact (val.unary _ z).trans ((law z).trans
      ((Scalar.Spells.printInt (Int.ofNat xs.length)).denotes ri ρ z).symm)
  next => exact True.intro

def member (u : Runtime) (k : Kind) (c : Call) (s : KSort) (q p : Pat) : Result :=
  if domainName? u.sig c.op.result = some booleans.hook ∧ u.accept q = true then
    u.withRows k s p fun xs =>
      match KeyBuckets.findOne u.index q xs with
      | none => .unknown
      | some hit => .value (.dv c.op.result (toString hit.isSome))
  else .unknown

theorem member_correct (b : Basis u choice M ρ c) {k : Kind} {s t : KSort} {q p : Pat}
    (hk : c.key = k.memberKey) (types : c.op.args = [t,s]) (itemSort : t = item)
    (args : c.args = [q,p]) : CorrectResult M ρ c (u.member k c s q p) := by
  unfold member
  split
  next ok =>
    obtain ⟨out, accepted⟩ := ok
    obtain ⟨rb⟩ := b.laws.bools _ b.checked.output out
    apply withRows_correct b
    intro r sort g xs good usable val
    subst s
    subst t
    rw [KeyBuckets.findOne_eq]
    cases test : find u.cmp q xs with
    | none => exact True.intro
    | some hit =>
      have search := find_sound b.atoms accepted good test
      have mem : hit.isSome = true ↔
          b.atoms.value q ∈ (liftRows b.atoms.value xs).map Prod.fst := by
        cases hit with
        | none => exact ⟨fun h => by contradiction, fun h => False.elim (search h)⟩
        | some v =>
          exact ⟨fun _ => List.mem_map.mpr ⟨_, search.2, rfl⟩, fun _ => rfl⟩
      have law := g.member _ _ (named_for b.checked types rfl hk) out rb _ usable _
        (b.atoms.typed q accepted) hit.isSome mem
      have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue q accepted
      intro z
      rw [args]
      exact (key.binary val _ z).trans ((law z).trans
        ((Scalar.Spells.printBool hit.isSome).denotes rb ρ z).symm)
  next => exact True.intro

end Runtime
end KoreLean.Builtin.Collections
