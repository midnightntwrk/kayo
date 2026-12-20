import KoreLean.Syntax.Order
import KoreLean.Theory
import KoreLean.End
import KoreLean.Priority

namespace KoreLean

structure Rule where
  params : List String
  ty : KSort
  writtenLeft : Pat
  rhs : Pat
  attrs : Attrs
  post : Option Bool
  requiresLeft : Option Pat
  deriving Inhabited, Repr, BEq, DecidableEq

def Rule.existentialTest (r : Rule) := r.requiresLeft.isSome

def Rule.formula (r : Rule) : Formula :=
  ⟨r.params, .bin .rewrites r.ty r.writtenLeft r.rhs, r.attrs⟩

def predicateCondition : Pat → Bool
  | .top _ | .bot _ | .test .. | .cmp .. => true
  | .un .neg _ p | .bind .ex _ _ p | .bind .all _ _ p => predicateCondition p
  | .bin .rewrites .. => false
  | .bin _ _ p q => predicateCondition p && predicateCondition q
  | _ => false

/-- The form kompile writes for a requires that is a predicate:
    equality with the literal true, in either operand order. -/
def truthForm : Pat → Bool
  | .cmp .eq b _ p q =>
    (predicateCondition p && q == .dv b "true") || (predicateCondition q && p == .dv b "true")
  | _ => false

def atBoolWith (isBool : KSort → Bool) : Pat → Bool
  | .cmp .eq b t p q => isBool b && truthForm (.cmp .eq b t p q)
  | _ => false

def Signature.atBool (sig : Signature) : Pat → Bool := atBoolWith sig.boolSort

namespace Plain

def parts (op : Binary) (s : KSort) : Pat → List Pat
  | p@(.bin b t a c) =>
    if b == op && t == s then parts op s a ++ parts op s c else [p]
  | p => [p]

def nest (op : Binary) (s : KSort) : List Pat → Pat
  | [] => .bot s
  | [a] => a
  | a :: b :: rest => .bin op s a (nest op s (b :: rest))

/-- Each binder shadows earlier matches on both sides. -/
def extend (same : Var → Var → Bool) (x y u v : Var) : Bool :=
  if u == x then v == y else v != y && same u v

mutual
  /-- Syntactic equivalence compares binder kinds. Typing checks each kind against its operator. -/
  def alpha (same : Var → Var → Bool) : Pat → Pat → Bool
    | .var x, .var y => same x y
    | .lit x, .lit y => x == y
    | .app f xs, .app g ys => f == g && alphaArgs same xs ys
    | .top s, .top t | .bot s, .bot t => s == t
    | .un o s p, .un i t q => o == i && s == t && alpha same p q
    | .bin o s p q, .bin i t x y => o == i && s == t && alpha same p x && alpha same q y
    | .bind b s x p, .bind c t y q =>
      b == c && s == t && x.ty == y.ty && x.isSet == y.isSet &&
        alpha (extend same x y) p q
    | .test o a s p, .test i b t q => o == i && a == b && s == t && alpha same p q
    | .cmp o a s p q, .cmp i b t x y =>
      o == i && a == b && s == t && alpha same p x && alpha same q y
    | .dv s v, .dv t w => s == t && v == w
    | _, _ => false

  def alphaArgs (same : Var → Var → Bool) : List Pat → List Pat → Bool
    | [], [] => true
    | x :: xs, y :: ys => alpha same x y && alphaArgs same xs ys
    | _, _ => false
end

/-- Retain the first (least exact key) of each sorted alpha class. -/
def uniqueFrom : Pat → List Pat → List Pat
  | a, [] => [a]
  | a, b :: bs =>
    if alpha (· == ·) a b then uniqueFrom a bs else a :: uniqueFrom b bs

def unique : List Pat → List Pat
  | [] => []
  | a :: as => uniqueFrom a as

/-- Structural inclusion at sort `s`, with contravariant negation. -/
def subsumesBy (same : Pat → Pat → Bool) (s : KSort) : Nat → Pat → Pat → Bool
  | 0, _, _ => false
  | n + 1, p, q =>
    if same p q then true else
    match p, q with
    | .bot _, _ => true
    | _, .top u => u == s
    | .bin .disj u a b, _ =>
      u == s && subsumesBy same s n a q && subsumesBy same s n b q
    | _, .bin .conj u a b =>
      u == s && subsumesBy same s n p a && subsumesBy same s n p b
    | .bin .conj u _ _, .bin .disj v _ _ =>
      (u == s && (parts .conj s p).any (fun a => subsumesBy same s n a q)) ||
      (v == s && (parts .disj s q).any (fun b => subsumesBy same s n p b))
    | .bin .conj u _ _, _ =>
      u == s && (parts .conj s p).any (fun a => subsumesBy same s n a q)
    | _, .bin .disj v _ _ =>
      v == s && (parts .disj s q).any (fun b => subsumesBy same s n p b)
    | .un .neg u a, .un .neg v b =>
      u == s && v == s && subsumesBy same s n b a
    | _, _ => false

abbrev subsumes := subsumesBy (alpha (· == ·))

def redundant (op : Binary) (s : KSort) (y : Pat) : List Pat → Bool
  | [] => false
  | o :: os =>
    let ctx := os.foldl (.bin op s) o
    match op with
    | .conj => subsumes s 256 ctx y
    | .disj => subsumes s 256 y ctx
    | _ => false

/-- Test each part against the retained prefix and unprocessed suffix only. -/
def prune (op : Binary) (s : KSort) : List Pat → List Pat → List Pat
  | acc, [] => acc.reverse
  | acc, y :: rest =>
    if redundant op s y (acc.reverse ++ rest) then prune op s acc rest
    else prune op s (y :: acc) rest

def joinParts (scope : List Var) (absorb : Bool) (op : Binary) (s : KSort) (a b : Pat) : List Pat :=
  let xs := unique ((parts op s a ++ parts op s b).mergeSort (PatternOrder.leIn scope))
  if absorb then prune op s [] xs else xs

def join (scope : List Var) (absorb : Bool) (op : Binary) (s : KSort) (a b : Pat) : Pat :=
  nest op s (joinParts scope absorb op s a b)

def boolFlip? (isBool : KSort → Bool) (s : KSort) (a : Pat) : Option String :=
  if isBool s && a == .dv s "true" then some "false"
  else if isBool s && a == .dv s "false" then some "true"
  else none

def neg (isBool : KSort → Bool) (s : KSort) (a : Pat) : Pat :=
  if let some t := boolFlip? isBool s a then .dv s t else
  if a == .top s then .bot s else
  if a == .bot s then .top s else
  match a with
  | .un .neg _ p => p
  | _ => .un .neg s a

def fnApp (fn : String → Bool) : Pat → Bool
  | .app h _ => fn h.name
  | _ => false

/-- Removing this implication would expose a key used by t12 or t02. -/
def impKeyed (fn : String → Bool) : Pat → Bool
  | .cmp .eq _ _ a b => fnApp fn a || fnApp fn b
  | .bin .rewrites .. | .bin .imp .. => true
  | _ => false

def absorbs (op : Binary) (p : Pat) : Pat → Bool
  | .bin other _ a b => other == op && (p == a || p == b)
  | _ => false

/-- A unit at the root still has to finish the deferred chain. -/
def finishChain (scope : List Var) (absorb : Bool) (op : Binary) (s : KSort) (a : Pat) : Pat :=
  if absorb then join scope true op s a a else a

def binary (scope : List Var) (isBool : KSort → Bool) (fn : String → Bool) (absorb : Bool)
    (op : Binary) (s : KSort) (a b : Pat) : Pat :=
  match op with
  | .conj =>
    if a == .bot s || b == .bot s then .bot s else
    if a == .top s then finishChain scope absorb op s b else
    if b == .top s then finishChain scope absorb op s a else
    join scope absorb op s a b
  | .disj =>
    if a == .top s || b == .top s then .top s else
    if a == .bot s then finishChain scope absorb op s b else
    if b == .bot s then finishChain scope absorb op s a else
    join scope absorb op s a b
  | .imp =>
    if alpha (· == ·) a b then .top s else
    if impKeyed fn b then .bin op s a b else
    if a == .bot s || b == .top s then .top s else
    if a == .top s then b else if b == .bot s then neg isBool s a else .bin op s a b
  | .iff =>
    if alpha (· == ·) a b then .top s else
    if a == .top s then b else if b == .top s then a else
    if a == .bot s then neg isBool s b else if b == .bot s then neg isBool s a else .bin op s a b
  | .rewrites => .bin op s a b

/-- Only equality operands have a uniform interpretation of repeated subterms.
    Defer absorption to the root of each same-sort associative chain. -/
inductive Mode where
  | condition
  | operand (parent : Option (Binary × KSort) := none)

def Mode.child : Mode → Option (Binary × KSort) → Mode
  | .condition, _ => .condition
  | .operand _, parent => .operand parent

def Mode.absorb (mode : Mode) (op : Binary) (s : KSort) : Bool :=
  match mode with
  | .condition => false
  | .operand parent => parent != some (op,s)

def Mode.compare (mode : Mode) (op : CompareOp) : Mode :=
  if op == .eq then .operand else mode.child none

mutual
  def normalizeIn (scope : List Var) (isBool : KSort → Bool) (fn : String → Bool) (mode : Mode) : Pat → Pat
    | .app h ps => .app h (normalizeArgs scope isBool fn (mode.child none) ps)
    | .un .neg s a => neg isBool s (normalizeIn scope isBool fn (mode.child none) a)
    | .un .next s a => .un .next s (normalizeIn scope isBool fn (mode.child none) a)
    | .bin op s a b =>
      let sub := mode.child (some (op,s))
      binary scope isBool fn (mode.absorb op s) op s
        (normalizeIn scope isBool fn sub a) (normalizeIn scope isBool fn sub b)
    | .bind op s x a => .bind op s x (normalizeIn (x :: scope) isBool fn (mode.child none) a)
    | .test op u s a => .test op u s (normalizeIn scope isBool fn (mode.child none) a)
    | .cmp op u s a b =>
      let sub := mode.compare op
      .cmp op u s (normalizeIn scope isBool fn sub a) (normalizeIn scope isBool fn sub b)
    | p => p

  def normalizeArgs (scope : List Var) (isBool : KSort → Bool) (fn : String → Bool) (mode : Mode) : List Pat → List Pat
    | [] => []
    | p :: ps => normalizeIn scope isBool fn mode p :: normalizeArgs scope isBool fn mode ps
end

abbrev normalize := normalizeIn []

/-- Read the entire conjunction before choosing representatives for t307. -/
def conjunction (s : KSort) (ps : List Pat) : Pat :=
  if ps.contains (.bot s) then .bot s else
  let sorted := ((ps.filter (· != .top s)).flatMap (parts .conj s)).mergeSort PatternOrder.le
  match unique sorted with
  | [] => .top s
  | q :: qs => nest .conj s (q :: qs)

end Plain

/-- Normalize condition operands. Sentence heads stay written for rule and equation selection. -/
def plainWith (isBool : KSort → Bool) (fn : String → Bool) : Pat → Pat
  | p@(.bin .conj s _ _) =>
    Plain.conjunction s ((Plain.parts .conj s p).map (Plain.normalize isBool fn .condition))
  | p => Plain.normalize isBool fn .condition p

/-- Standalone operands use ordinary matching logic, without signature-specific reductions. -/
def plain : Pat → Pat := Plain.normalize (fun _ => false) (fun _ => false) .operand

def Signature.condition (sig : Signature) : Pat → Pat :=
  plainWith sig.boolSort fun name => sig.symbols[name]?.any fun d => hasAttr d.attrs "function"

def truthTest (p : Pat) : Bool := truthForm (plainWith (fun _ => false) (fun _ => false) p)

/-- Conjunction is commutative, associative and has unit top. -/
def conjuncts : Pat → List Pat
  | .bin .conj _ p q => conjuncts p ++ conjuncts q
  | .top _ => []
  | p => [p]

def Signature.truthTests (sig : Signature) : Pat → Nat :=
  Pat.fold fun p xs => xs.sum + if sig.atBool p then 1 else 0

/-- t307 rules a requires only. A truth test that is no conjunct of
    the left side beside a matched term has no reading here. -/
inductive Guard where
  | absent | conjunct | elsewhere
  deriving DecidableEq, Repr

def Signature.guardOfCondition (sig : Signature) (left : Pat) : Guard :=
  if sig.truthTests left == 0 then .absent
  else
    let cs := conjuncts left
    if cs.any (fun c => !predicateCondition c) && cs.any sig.atBool then .conjunct
    else .elsewhere

/-- Preserve a written requirement even if simplification removes it.
    Propositional units can also expose a conjunct, as in implies(top, Q). -/
def Signature.guard (sig : Signature) (left : Pat) : Guard :=
  let written := sig.guardOfCondition left
  if written == .conjunct || sig.guardOfCondition (sig.condition left) == .conjunct then
    .conjunct
  else written

def meetTrue (sig : Signature) : Pat → Pat
  | .bin .conj s p q => .bin .conj s (meetTrue sig p) (meetTrue sig q)
  | p@(.cmp .eq b t a c) => if sig.atBool p then .cmp .mem b t a c else p
  | p => p

/-- t307 interprets a predicate requirement by intersection with true.
    Use the same classification for selection and execution. -/
def requirement (sig : Signature) (left : Pat) : Option Pat :=
  if sig.predicateRequires == some true && sig.guard left == .conjunct then
    some (meetTrue sig (sig.condition left))
  else none

def readRequirement (sig : Signature) (left : Pat) : Option Pat :=
  requirement sig left

def Rule.lhs (r : Rule) := r.requiresLeft.getD r.writtenLeft

def ensuresForm (sig : Signature) (e : Pat) : Bool :=
  match sig.condition e with
  | .cmp .eq s _ p q =>
    sig.boolSort s && ((q == .dv s "true" && !predicateCondition p) ||
      (p == .dv s "true" && !predicateCondition q))
  | _ => false

/-- A unit operand leaves the result unchanged. Otherwise t05 requires
    an ensures beside an operand that is no predicate. -/
def isEnsures (sig : Signature) (e other : Pat) : Bool :=
  (sig.condition e matches .top _) || (ensuresForm sig e && !predicateCondition (sig.condition other))

/-- Identify the postcondition in the written rule, before sort instantiation.
    A true flag retains the right conjunct. -/
def postSide (sig : Signature) : Pat → Option Bool
  | .bind .ex _ _ p => postSide sig p
  | .bin .conj _ p q =>
    if isEnsures sig q p then some false else if isEnsures sig p q then some true else none
  | _ => none

def meets : Pat → List Pat
  | .bin .conj _ p q => meets p ++ meets q
  | p => [p]

/-- A conjunction of three or more operands is parsed as a right
    nested chain, and a unit operand defers to the other operand's own
    form. There the written two operand form is not recoverable. -/
def ensuresUnread (sig : Signature) : Pat → Bool
  | .bind .ex _ _ p => ensuresUnread sig p
  | .bin .conj s p q =>
    ((q matches .bin .conj ..) || (p matches .top _) || (q matches .top _)) &&
      (meets (.bin .conj s p q)).any (ensuresForm sig)
  | _ => false

def ruleOf? (sig : Signature) (f : Formula) : Option Rule :=
  match f.body with
  | .bin .rewrites s l r =>
    if simplificationAttr f.attrs then none else some ⟨f.params, s, l, r, f.attrs, postSide sig r, readRequirement sig l⟩
  | _ => none

def Signature.rules (sig : Signature) : List Rule := sig.axioms.filterMap (ruleOf? sig)

def beforeEnsures (side : Option Bool) : Pat → Pat
  | .bind .ex s x p => .bind .ex s x (beforeEnsures side p)
  | .bin .conj s p q =>
    if side == some false then p else if side == some true then q else .bin .conj s p q
  | p => p

inductive Path {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (x : α) : Path R x x
  | cons {x y z} : R x y → Path R y z → Path R x z

theorem Path.trans {α : Type} {R : α → α → Prop} {x y z : α}
    (p : Path R x y) (q : Path R y z) : Path R x z := by
  induction p with
  | refl => exact q
  | cons h _ ih => exact .cons h (ih q)

structure Frame where
  std : Standard
  sig : Signature
  choice : Choice
  M : Model
  /-- t409's unstated numbers are fixed per interpretation, not per match. -/
  unstated : Formula → Nat

namespace Frame

variable (w : Frame)

def priority (r : Rule) : Int :=
  let fallback := (w.std.unresolvedPriority w.choice r.formula).getD (w.unstated r.formula)
  (Priority.resolve (Priority.total w.choice) .rewrite r.attrs).getD (Int.ofNat fallback)

def MatchAt (s : KSort) (r : Rule) (σ : SortEnv) (ρ : Valuation w.M) (x : w.M.Val) : Prop :=
  r ∈ w.sig.rules ∧ GroundEnv w.sig r.params σ ∧ r.ty.subst σ = s ∧
  ρ.Sorted w.sig σ ∧ w.M.denote σ ρ r.lhs x

def Applies (s : KSort) (r : Rule) (x : w.M.Val) : Prop :=
  ∃ σ ρ, w.MatchAt s r σ ρ x ∧
    (w.choice Point.blocking.key = "applied-blocks" ∨
      Inhabits (w.M.denote σ ρ (beforeEnsures r.post r.rhs)))

def Enabled (s : KSort) (r : Rule) (x : w.M.Val) : Prop :=
  w.Applies s r x ∧ ∀ other, w.priority other < w.priority r → ¬ w.Applies s other x

/-- Upper bound on steps. One shared rule valuation witnesses both sides.
    Membership on the right alone does not force that particular edge. -/
def Transition (s : KSort) (x y : w.M.Val) : Prop :=
  ∃ r σ ρ, w.Enabled s r x ∧ w.MatchAt s r σ ρ x ∧ w.M.denote σ ρ r.rhs y

/-- The restricted positive rewrite axiom. For each enabled instance
    with a nonempty RHS, some successor belongs to that very instance.
    A variable bound inside the RHS is local to the existential witness. -/
def Positive : Prop :=
  ∀ s r x σ ρ, w.Enabled s r x → w.MatchAt s r σ ρ x →
    Inhabits (w.M.denote σ ρ r.rhs) →
    ∃ y, w.M.step s x y ∧ w.M.denote σ ρ r.rhs y

def UniqueResults (s : KSort) : Prop :=
  ∀ r x σ ρ, w.Enabled s r x → w.MatchAt s r σ ρ x →
    ∀ y z, w.M.denote σ ρ r.rhs y → w.M.denote σ ρ r.rhs z → y = z

def Final (s : KSort) (x : w.M.Val) : Prop := ∀ r, ¬ w.Applies s r x

structure Lawful : Prop where
  readings : w.std.admissible w.choice
  text : ModelsText w.std w.sig w.choice w.unstated w.M
  positive : w.Positive
  closure : ∀ s x y, w.M.step s x y → w.Transition s x y

theorem step_of_unique {w : Frame} (hw : w.Lawful) {s : KSort} {r : Rule}
    {x y : w.M.Val} {σ : SortEnv} {ρ : Valuation w.M}
    (he : w.Enabled s r x) (hm : w.MatchAt s r σ ρ x)
    (hy : w.M.denote σ ρ r.rhs y)
    (unique : ∀ z, w.M.denote σ ρ r.rhs z → z = y) : w.M.step s x y := by
  obtain ⟨z, step, hz⟩ := hw.positive s r x σ ρ he hm ⟨y, hy⟩
  exact (unique z hz) ▸ step

theorem step_iff {w : Frame} (hw : w.Lawful) {s : KSort} (hu : w.UniqueResults s)
    (x y : w.M.Val) : w.M.step s x y ↔ w.Transition s x y := by
  refine ⟨hw.closure s x y, ?_⟩
  rintro ⟨r, σ, ρ, he, hm, hy⟩
  exact step_of_unique hw he hm hy (fun z hz => hu r x σ ρ he hm z y hz hy)

def Realizes (std : Standard) (req : Request) : Prop :=
  w.std = std ∧ w.sig = req.signature ∧ ExtendsReadings w.choice req.readings ∧ w.Lawful

def Reachable (s : KSort) (a : Region w.M.Val) (z : w.M.Val) : Prop :=
  ∃ x, a x ∧ Path (w.M.step s) x z

def Fin (s : KSort) (a : Region w.M.Val) (z : w.M.Val) : Prop :=
  w.Reachable s a z ∧ w.Final s z

theorem final_no_step {w : Frame} (hw : w.Lawful) {s : KSort} {x y : w.M.Val}
    (hf : w.Final s x) (hs : w.M.step s x y) : False := by
  obtain ⟨r, _, _, he, _⟩ := hw.closure s x y hs
  exact hf r he.1

theorem no_rules_final {w : Frame} (hn : w.sig.rules = []) (s : KSort) (x : w.M.Val) :
    w.Final s x := by
  rintro r ⟨_, _, hm, _⟩
  have h := hm.1
  rw [hn] at h
  exact List.not_mem_nil h

theorem final_path {w : Frame} (hw : w.Lawful) {s : KSort} {x y : w.M.Val}
    (hf : w.Final s x) (p : Path (w.M.step s) x y) : x = y := by
  cases p with
  | refl => rfl
  | cons h _ => exact False.elim (final_no_step hw hf h)

theorem stationary {w : Frame} (hw : w.Lawful) {s : KSort} {a : Region w.M.Val}
    (ha : Included a (w.Final s)) : SameRegion (w.Fin s a) a := by
  intro z
  constructor
  · rintro ⟨⟨x, hx, path⟩, _⟩
    exact (final_path hw (ha x hx) path) ▸ hx
  · intro hz
    exact ⟨⟨z, hz, .refl z⟩, ha z hz⟩

end Frame

def Models (std : Standard) (req : Request) : Theory :=
  fun M => ∃ c u, ExtendsReadings c req.readings ∧ (Frame.mk std req.signature c M u).Lawful

end KoreLean
