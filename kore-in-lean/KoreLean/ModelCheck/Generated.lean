import KoreLean.Builtins.World
import KoreLean.Proofs.Generated.Readings
import KoreLean.Registry.Snapshot

namespace KoreLean.GeneratedModel

def constructors (sig : Signature) : Bool :=
  sig.declarations.all fun d => bare d.attrs "constructor"

/-! A finite sufficient check for the seed obligation. It starts with
    no known sorts and closes under monomorphic declarations. Each pass
    constructs one additional layer, without materializing any term. -/

def produces (known : List KSort) (d : SymbolDecl) : Bool :=
  d.params.isEmpty && bare d.attrs "constructor" &&
    (d.operation []).args.all known.contains

def round (sig : Signature) (known : List KSort) : List KSort :=
  (known ++ (sig.declarations.filter (produces known)).map
    (fun d => (d.operation []).result)).eraseDups

def derive (sig : Signature) : Nat → List KSort
  | 0 => []
  | n + 1 => round sig (derive sig n)

@[specialize] def untilStable {α : Type} [BEq α] (step : α → α) : Nat → α → α
  | 0, current => current
  | n + 1, current =>
    let next := step current
    if next == current then current else untilStable step n next

private theorem repeat_step {α : Type} (step : α → α) (n : Nat) (current : α) :
    Nat.repeat step n (step current) = step (Nat.repeat step n current) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih]

theorem untilStable_eq {α : Type} [BEq α] [LawfulBEq α] (step : α → α)
    (n : Nat) (current : α) : untilStable step n current = Nat.repeat step n current := by
  induction n generalizing current with
  | zero => rfl
  | succ n ih =>
    rw [untilStable, Nat.repeat, ← repeat_step step n current]
    dsimp only
    split
    · rename_i stable
      have fixed := eq_of_beq stable
      rw [fixed]
      have repeated : ∀ k, Nat.repeat step k current = current := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => rw [Nat.repeat, hk, fixed]
      exact (repeated n).symm
    · exact ih _

def deriveFast (sig : Signature) (n : Nat) : List KSort :=
  untilStable (round sig) n []

@[csimp] theorem derive_eq_fast : derive = deriveFast := by
  funext sig n
  rw [deriveFast, untilStable_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [derive, Nat.repeat, ih]

/-- A single nullary declaration seeds every ground instance of a sort family. -/
def uniform (d : SortDecl) (a : SymbolDecl) : Bool :=
  decide (bare a.attrs "constructor" = true ∧ a.args = [] ∧
    a.params.length = d.params.length ∧ a.params.Nodup ∧
    a.result = .app d.name (a.params.map KSort.var))

/-- The cap is a search budget. A failed check alone says nothing about
    P3. Polymorphic clients can instead supply Seeded directly. -/
def seeds (sig : Signature) : Bool :=
  let known := derive sig sig.declarations.length
  sig.sentences.all fun
    | .sortDecl d => (d.params.isEmpty && known.contains (.app d.name [])) ||
        sig.declarations.any (uniform d)
    | _ => true

/-- Under this restriction a declaration contributes at most one
    result sort. Distinct declarations may contribute the same sort. -/
def monomorphic (sig : Signature) : Bool :=
  sig.declarations.all fun d => d.params.isEmpty

def productive (sig : Signature) : List KSort :=
  derive sig sig.declarations.length

/-- The token base of finite generation depends on the sort keyword,
    independently of which builtin domain graphs are present. -/
def noHookedSorts (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => !d.hooked
    | _ => true

def finiteReading (rs : Readings) : Bool :=
  decide ((Point.constructorMeaning.key, "constructors-for-sort") ∈ rs ∧
    (Point.finiteTerms.key, "generated") ∈ rs)

/-- Look for one result sort on which finite generation is required.
    An unrelated sort without any constructor is not such a witness. -/
def missingResult (sig : Signature) : Bool :=
  let known := productive sig
  sig.declarations.any fun d =>
    decide (d.params = [] ∧ bare d.attrs "constructor" = true ∧
      sig.sortOK [] (d.operation []).result = true ∧ (d.operation []).result ∉ known)

def staticRules (sig : Signature) : Bool :=
  sig.rules.all fun r => r.lhs.finalForm && (r.rhs.finalForm && (beforeEnsures r.post r.rhs).finalForm)

end KoreLean.GeneratedModel

namespace KoreLean.Builtin

def noDomains (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => decide (hookName? d.attrs = none ∧
        d.hasDomainValues = false)
    | .symbol d => !World.freeDecl d
    | _ => true

end KoreLean.Builtin

namespace KoreLean.ModelCheck

structure Checks where
  signature : Thunk Signature
  refusal : Thunk (Option String)
  readings : Readings
  noDomains : Thunk Bool
  clear : Thunk Bool
  staticRules : Thunk Bool

def Checks.ofRequest (x : Request) : Checks :=
  let sig := Thunk.mk fun _ => x.signature
  { signature := sig
    refusal := .mk fun _ => P1.refusal x
    readings := x.readings
    noDomains := .mk fun _ => Builtin.noDomains sig.get
    clear := .mk fun _ => unopposed sig.get
    staticRules := .mk fun _ => GeneratedModel.staticRules sig.get }

def dataNode : Pat → Bool
  | .app .. | .dv .. => true
  | _ => false

def aliasData (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .ax _ => false
    | .symbol d => d.attrs.isEmpty
    | .aliasDecl d l r => !d.hooked && l.checkTree dataNode && r.checkTree dataNode
    | _ => true

def stationaryAliasesWith (c : Checks) : Bool :=
  decide ((c.signature.get.sentences.any (· matches .aliasDecl ..)) = true ∧
    aliasData c.signature.get = true ∧ c.noDomains.get = true ∧ c.refusal.get = none ∧
    Registry.accepts Registry.parameters c.readings = true)

def stationaryAliases (x : Request) : Bool :=
  stationaryAliasesWith (.ofRequest x)

end KoreLean.ModelCheck

namespace KoreLean.GeneratedModel

def seedConflictWith (c : ModelCheck.Checks) : Bool :=
  decide (finiteReading c.readings = true ∧ c.clear.get = true ∧
    noHookedSorts c.signature.get = true ∧ monomorphic c.signature.get = true ∧
    missingResult c.signature.get = true)

def seedConflict (x : Request) : Bool :=
  seedConflictWith (.ofRequest x)

/-- These checks suffice even for nonground rules with static patterns. -/
def supportsWith (c : ModelCheck.Checks) : Bool :=
  decide (c.refusal.get = none ∧ c.clear.get = true ∧
    constructors c.signature.get = true ∧ seeds c.signature.get = true ∧ c.staticRules.get = true)

def supports (x : Request) : Bool :=
  supportsWith (.ofRequest x)

/-- A failed recognition gives no verdict. A negative verdict denotes
    failure of P3 itself and carries no claim about catalogue citations. -/
def model? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings) else none

/-- Every sort in the selected text is monomorphic and is the result
    sort of a constructor. The constructor can have recursive arguments. -/
def covered (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => d.params.isEmpty && sig.declarations.any fun a =>
        decide (a.params = [] ∧ bare a.attrs "constructor" = true ∧
          (a.operation []).result = .app d.name [])
    | _ => true

/-- The negative branch can also recognize requests outside the complete
    fragment. A bare failed seed search still never returns a verdict. -/
def finiteModel? (ps : Registry.Table) (x : Request) : Option Bool :=
  if supports x then some (Registry.satisfiable ps x.readings)
  else if P1.refusal x = none ∧ seedConflict x = true then some false
  else none

/-- Sufficient conditions for a decision in both directions, including
    mutually recursive signatures with no finite terms of a required sort. -/
def finiteFragment (x : Request) : Bool :=
  decide (P1.refusal x = none ∧ unopposed x.signature = true ∧
    constructors x.signature = true ∧ monomorphic x.signature = true ∧
    covered x.signature = true ∧ staticRules x.signature = true ∧
    noHookedSorts x.signature = true ∧ finiteReading x.readings = true)

end KoreLean.GeneratedModel

namespace KoreLean.SingletonModel

/-- At most one constructor name per monomorphic result sort. -/
def unique (sig : Signature) : Bool :=
  sig.declarations.all fun d => sig.declarations.all fun e =>
    decide (bare d.attrs "constructor" = true → bare e.attrs "constructor" = true →
      (d.operation []).result = (e.operation []).result → d.name = e.name)

/-- If there are no marked constructors, every operation may be
    interpreted as the unique possible singleton. Neither monomorphism
    nor a reading for constructor generation is needed in this case. -/
def noConstructors (sig : Signature) : Bool :=
  sig.declarations.all fun d => !bare d.attrs "constructor"

def supportsWith (c : ModelCheck.Checks) : Bool :=
  decide (c.refusal.get = none ∧ c.clear.get = true ∧
    c.staticRules.get = true ∧
    (noConstructors c.signature.get = true ∨
      (Point.finiteTerms.key, "one-step") ∈ c.readings ∧
      GeneratedModel.monomorphic c.signature.get = true ∧ unique c.signature.get = true))

def supports (x : Request) : Bool :=
  supportsWith (.ofRequest x)

end KoreLean.SingletonModel

namespace KoreLean.Backend

/-- This check concerns model existence alone. It never modifies the
    selected readings and does not classify an interpreter halt. -/
def constructorModel? (ps : Registry.Table) (x : Request) : Option Bool :=
  if Builtin.noDomains x.signature then
    if SingletonModel.supports x then some (Registry.satisfiable ps x.readings)
    else GeneratedModel.finiteModel? ps x
  else none

end KoreLean.Backend
