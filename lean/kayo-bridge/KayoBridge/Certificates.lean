import KoreLean.ModelCheck
import KayoBridge.Model
import KayoBridge.Machine
import KoreLean.Bridge.Ground
import KoreLean.Proofs.CLI

namespace KayoBridge.Certificates
open KoreLean KoreLean.Bridge KoreLean.Exec KoreLean.Rulings

/-- Explicit strict readings used when evaluating emitted KORE definitions with
    `kore-lean --eval-mode=cbv --verify`. -/
def strictReadings : Readings :=
  Registry.Mode.explicitOnly.expand Registry.parameters
    [("functional-attribute-meaning", "functional-axiom"),
     ("constructor-attribute-meaning", "no-confusion"),
     ("base2string-letter-case", "lowercase")]

variable {std : Standard} {x : Request} {s : KSort} {rows : Certificate}
  {p q : Pat} {fs : List Pat} {host : Exec.HostCompiler}

theorem safe_run {w : Frame} {ρ : Valuation w.M} {I : Bridge.Ground.State x → Prop}
    {safe : Region w.M.Val} (ok : Exec.Ground.supports x s = true)
    (run : Answers (evaluator host) x (.finals fs))
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    (pres : KayoSpec.Preserved (Bridge.Ground.view x s).step I)
    (init : I (Bridge.Ground.initial x))
    (read : ∀ b y, (Bridge.Ground.view x s).Represents w ρ b y → I b → safe y) :
    Included (w.M.unionOf ρ fs) safe :=
  Bridge.Ground.safe_run ok run hw sorted (fun _ _ h => pres h) init read

theorem replay_p4 (ok : Exec.Ground.supports x s = true)
    (replay : check (Exec.Ground.step x) x.start rows = true)
    (seen : records rows p = true) : P4 std x p :=
  (Exec.Ground.ready ok).reaches std replay seen

theorem replay_p2 (ok : Exec.Ground.supports x s = true)
    (replay : check (Exec.Ground.step x) x.start rows = true) : P2 std x (outputs rows) :=
  check_sound replay fun w hw t ht ρ sorted _ hr =>
    (Exec.Ground.ready ok).step_sound std w hw t ht ρ sorted _ _ (replayRow_ok hr)

theorem verify_p2 (ok : Exec.Ground.supports x s = true)
    (verified : verify host x ⟨.finals fs, .graph rows⟩ = true) : P2 std x fs :=
  Exec.Ground.replay_sound std ok verified

theorem equivalent_p4 (eq : Equivalent std x x.start q) : P4 std x q :=
  eq.immediate.onePath

theorem replay_equivalent_p4 (ok : Exec.Ground.supports x s = true)
    (replay : check (Exec.Ground.step x) x.start rows = true)
    (seen : records rows p = true) (eq : Equivalent std x p q) : P4 std x q :=
  eq.reach (replay_p4 ok replay seen)

theorem equivalent_p2 (eq : Equivalent std x p q) (finals : P2 std x [p]) : P2 std x [q] :=
  eq.finals finals

/-- Full `CLI.SoundFor .cbv` theorem over the actual parsed KORE definition text
    from a replay-verified `kore-lean --verify --eval-mode=cbv` run. -/
theorem verified_finals_sound (priority : Choice → Formula → Option Nat) (rules : Judgments)
    {text root initial : String} {rs : Readings} {limit : Option Nat} {finalPat : Pat}
    (ok : CLI.evaluate text root initial rs limit true .cbv = .answer (.finals [finalPat]) true) :
    CLI.SoundFor .cbv priority rules text root initial rs (.finals [finalPat]) :=
  CLI.evaluate_sound priority rules ok

/-- Extract the real `P2` statement over the parsed KORE definition text from a
    replay-verified `kore-lean --verify --eval-mode=cbv` run.
    Unlike synthetic chart proofs, `SourceRequest` ties `P2` directly to the actual
    emitted KORE text. -/
theorem verified_finals_p2 (priority : Choice → Formula → Option Nat) (rules : Judgments)
    {text root initial : String} {rs : Readings} {limit : Option Nat} {finalPat : Pat}
    (ok : CLI.evaluate text root initial rs limit true .cbv = .answer (.finals [finalPat]) true) :
    ∃ x y, Parser.SourceRequest text root initial rs x ∧
      P1.Answerable y ∧
      (Parser.RuleAliases.written text x).meaning = some y ∧
      Writable { y with evalMode := .cbv } [finalPat] ∧
      P2 (catalogueFor Backend.runtime (Structural.deployed priority) rules).standard
        { y with evalMode := .cbv } [finalPat] := by
  have h := verified_finals_sound priority rules ok
  cases h with
  | halted _ _ cause =>
    rcases cause with h1 | h2 | ⟨_, _, _, h3, _⟩
    · cases h1
    · cases h2
    · cases h3
  | accepted src valid meaning result =>
    exact ⟨_, _, src, valid, meaning, result.1, result.2⟩

/-- Budget-independent uniqueness of verified `kore-lean` finals over the actual KORE text. -/
theorem verified_finals_unique {text root initial : String} {rs : Readings}
    {n m : Nat} {p q : Pat}
    (h₁ : CLI.evaluate text root initial rs (some n) true .cbv = .answer (.finals [p]) true)
    (h₂ : CLI.evaluate text root initial rs (some m) true .cbv = .answer (.finals [q]) true) :
    p = q := by
  have eq := CLI.evaluate_unique h₁ h₂
  cases eq
  rfl

theorem sourceGraph
    (priority : Choice → Formula → Option Nat)
    {d root t : String}
    {rs : Readings}
    {x y : Request}
    {rows : Certificate}
    {p : Pat}
    (read :
      Parser.RuleAliases.read d root t rs =
        .ok (.accepted x y))
    (replay :
      verify Backend.runtime.host
        { y with evalMode := .cbv }
        ⟨.finals [p], .graph rows⟩ = true) :
    Parser.SourceRequest d root t rs x ∧
    P1.Answerable y ∧
    (Parser.RuleAliases.written d x).meaning = some y ∧
    Writable { y with evalMode := .cbv } [p] ∧
    P2 (Structural.deployed priority)
      { y with evalMode := .cbv } [p] :=
  ⟨(Parser.RuleAliases.source read).1,
   (Parser.RuleAliases.source read).2.2.2.2,
   Parser.RuleAliases.meaning read,
   (Backend.runtime_sound.graph
     (Backend.deployed_support priority) replay).2⟩

theorem oneFinal
    {std : Standard}
    {x : Request}
    {s : KSort}
    {p : Pat}
    (ty : x.signature.result? x.start = some s)
    (off :
      ∀ r ∈ x.signature.rules, ∀ σ : SortEnv,
        r.ty.subst σ ≠ s)
    (eq :
      ∀ w : Frame, w.Realizes std x →
      ∀ ρ : Valuation w.M,
      ρ.Sorted w.sig KSort.var →
      SameRegion
        (w.M.denotes ρ p)
        (w.M.denotes ρ x.start)) :
    P2 std x [p] := by
  intro w hw t ht ρ hρ z
  have st : t = s := Option.some.inj (ht.symm.trans ty)
  subst t
  have hf : Included (w.M.denotes ρ x.start) (w.Final s) := by
    rintro a _ r ⟨σ,η,matchAt,_⟩
    exact off r (hw.2.1 ▸ matchAt.1) σ matchAt.2.2.1
  rw [Frame.stationary hw.2.2.2 hf z]
  simpa [Model.unionOf] using eq w hw ρ hρ z

theorem stationaryEq (ty : x.signature.result? x.start = some s)
    (empty : x.signature.rules = []) (eq : Equivalent std x x.start p) :
    P2 std x [p] :=
  oneFinal ty (by simp [empty]) fun w hw ρ sorted => by
    rw [eq w hw ρ sorted]
    exact fun _ => Iff.rfl

theorem sourceStationary (priority : Choice → Formula → Option Nat)
    {d root t : String} {rs : Readings} {y : Request}
    (read : Parser.RuleAliases.read d root t rs = .ok (.accepted x y))
    (ty : y.signature.result? y.start = some s)
    (empty : y.signature.rules = [])
    (writes : Writable { y with evalMode := .cbv } [p])
    (eq : Equivalent (Structural.deployed priority) { y with evalMode := .cbv } y.start p) :
    Parser.SourceRequest d root t rs x ∧
    P1.Answerable y ∧
    (Parser.RuleAliases.written d x).meaning = some y ∧
    Writable { y with evalMode := .cbv } [p] ∧
    P2 (Structural.deployed priority) { y with evalMode := .cbv } [p] :=
  ⟨(Parser.RuleAliases.source read).1, (Parser.RuleAliases.source read).2.2.2.2,
    Parser.RuleAliases.meaning read, writes, stationaryEq ty empty eq⟩

/-- The conclusion emitted by the stationary trace generator. -/
def StationaryTrace {α : Type} [ToKore α] (priority : Choice → Formula → Option Nat)
    (body initial : String) (trace : List α) : Prop :=
  ∃ x y, Parser.SourceRequest body "KAYO-SPEC" initial strictReadings x ∧ P1.Answerable y ∧
    (Parser.RuleAliases.written body x).meaning = some y ∧
    Writable { y with evalMode := .cbv } [valList (encodeList toKore trace)] ∧
    P2 (Structural.deployed priority) { y with evalMode := .cbv } [valList (encodeList toKore trace)]

/-- Identify both source and elaboration before joining the generated
    fixed-input theorem to the deployed witness. -/
theorem verified_stationary_nonvacuous {α : Type} [ToKore α]
    (priority : Choice → Formula → Option Nat) {body initial : String} {trace : List α}
    (p2_closed : StationaryTrace priority body initial trace)
    (r : ModelCheck.DeployedReport priority body "KAYO-SPEC" initial strictReadings)
    (yes : r.decision.map ModelCheck.DeploymentDecision.positive = some true) :
    ∃ x y, Parser.SourceRequest body "KAYO-SPEC" initial strictReadings x ∧ P1.Answerable y ∧
      (Parser.RuleAliases.written body x).meaning = some y ∧
      Writable { y with evalMode := .cbv } [valList (encodeList toKore trace)] ∧
      P2 (Structural.deployed priority) { y with evalMode := .cbv } [valList (encodeList toKore trace)] ∧
      P3 (Structural.deployed priority) { y with evalMode := .cbv } := by
  obtain ⟨x,y,source,valid,meaning,writes,finals⟩ := p2_closed
  obtain ⟨decision,_,positive⟩ := Option.map_eq_some_iff.mp yes
  have same := source.unique (Parser.RuleAliases.source r.parsed).1
  subst x
  have request := Option.some.inj (meaning.symm.trans (Parser.RuleAliases.meaning r.parsed))
  subst y
  exact ⟨_,_,source,valid,meaning,writes,finals,decision.sound.mp positive⟩

/-- A nullary alias is an unconditional denotational equality, even for
    partial or many-valued terms. -/
theorem aliasEq {std : Standard} {x : Request} {name : String} {s : KSort} {rhs : Pat}
    (decl : Sentence.aliasDecl ⟨name, [], [], s, false, []⟩ (ctor name []) rhs ∈
      x.signature.sentences) : Equivalent std x (ctor name []) rhs := by
  intro w hw ρ sorted
  rw [← hw.2.1] at decl
  exact funext fun z => propext
    (hw.2.2.2.text.aliases _ _ _ decl KSort.var (by simp [GroundEnv]) ρ sorted z)

/-- A node of the fixed-input derivation. Lean checks the endpoints of
    every edge, including the result of the generated machine computation. -/
inductive EqReason (std : Standard) (x : Request) : Pat → Pat → Prop where
  | refl (p : Pat) : EqReason std x p p
  | alias {name : String} {s : KSort} {rhs : Pat}
      (decl : Sentence.aliasDecl ⟨name, [], [], s, false, []⟩ (ctor name []) rhs ∈
        x.signature.sentences) : EqReason std x (ctor name []) rhs
  | compute {α : Type} [ToKore α] {rhs : Pat} {value : α} (op : Option α)
      (run : op = some value) (encode : op.map toKore = some rhs) :
      EqReason std x rhs (toKore value)
  | trans {a b c : Pat} (left : EqReason std x a b) (right : EqReason std x b c) :
      EqReason std x a c
  | cons {a b as' bs : Pat} (head : EqReason std x a b) (tail : EqReason std x as' bs) :
      EqReason std x (listCons a as') (listCons b bs)
  | list {a b : Pat} (items : EqReason std x a b) : EqReason std x (valList a) (valList b)

theorem EqReason.sound (proof : EqReason std x p q) : Equivalent std x p q := by
  induction proof with
  | refl => exact .refl _
  | alias decl => exact aliasEq decl
  | compute op run encode =>
    rw [run, Option.map_some] at encode
    cases Option.some.inj encode
    exact .refl _
  | trans _ _ left right => exact left.trans right
  | cons _ _ head tail =>
    exact (head.arg ⟨"LblLCons", []⟩ [] [_]).trans (tail.arg ⟨"LblLCons", []⟩ [_] [])
  | list _ items => exact items.unary ⟨"LblVList", []⟩

theorem survivorLookup (xs : List String) : (Std.HashSet.ofList xs).contains = xs.contains := by
  funext n
  simp [Std.HashSet.contains_ofList]

end KayoBridge.Certificates
