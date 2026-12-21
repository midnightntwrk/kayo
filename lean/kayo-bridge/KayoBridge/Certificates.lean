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

end KayoBridge.Certificates
