import KoreLean.SelfHost.AnswerProof
import KoreLean.SelfHost.Fidelity.Written.Request
import KoreLean.Proofs.CLI
import KoreLean.Agreement

namespace KoreLean.SelfHost
open Rulings

/-- The text, including any explicit hypotheses, is the common input.
Defaults are policy, not extra strings injected into the configuration. -/
structure Source where
  text : String
  root : String
  start : String
  ids : String
  explicit : Readings
  input : Written.Input
  parsed : Written.read text root start ids explicit = .ok input

def Source.direct (c : Source) := Registry.Mode.fixed.expand Registry.parameters c.explicit

def Source.lift (c : Source) (d : Definition) :=
  Written.lift d (Registry.Mode.fixed.expand Registry.parameters []) c.input

variable {priority : Choice → Formula → Option Nat} {rules : Judgments}

theorem classification {x : Request} {a b : End} (h : CLI.Classified priority rules x b)
    (eq : a.Agrees b) : CLI.Classified priority rules x a := by
  rcases h with h | ⟨id,rfl,h⟩
  · exact .inl (h.transfer eq.symm)
  · have same : a = .undetermined id := by cases a <;> exact eq
    exact .inr ⟨id,same,h.transfer eq.symm⟩

private theorem transport {t m s : String} {rs : Readings} {a b : End}
    (h : CLI.Sound priority rules t m s rs b) (eq : a.Agrees b) :
    CLI.Sound priority rules t m s rs a := by
  cases h with
  | @lexical id raw tag =>
    have same : a = .refused id := by cases a <;> exact eq
    exact same.symm ▸ .lexical raw tag
  | @refused id reason =>
    have same : a = .refused id := by cases a <;> exact eq
    exact same.symm ▸ .refused reason
  | halted src valid cause =>
    have same : a = b := by
      rcases cause with rfl | rfl | ⟨id,z,y,rfl,_⟩ <;> cases a <;> exact eq
    exact same.symm ▸ .halted src valid cause
  | accepted src valid meaning result =>
    exact .accepted src valid meaning (classification result eq)

/-- Conditional written fixed point for a checked comparison. A failed
outer search, missing answer or unchecked direct result cannot discharge
these premises. The implication covers refused inputs as well as finals. -/
theorem WrittenFixed (c : Source) (d : Definition) {backend : Backend} {std : Standard}
    (sound : backend.Sound) (laws : backend.Supports std)
    (policy : Choice → Formula → Option Nat) (judgments : Judgments)
    {fs : List Pat} {rows : Exec.Certificate} {a b : End} {n : Nat}
    (outer : Exec.verify (backend.host (c.lift d)) (c.lift d) ⟨.finals fs,.graph rows⟩ = true)
    (decoded : decode (.finals fs) = some a)
    (direct : CLI.evaluate c.text c.root c.start c.direct (some n) true = .answer b true)
    (equal : Agreement.agrees a b = true) :
    Written.Fidelity.recover (c.lift d).start = some c.input ∧
    P1.Spec.Admissible (c.lift d) ∧ Writable (c.lift d) fs ∧ P2 std (c.lift d) fs ∧
    ∃ e, decode (.finals fs) = some e ∧ e.Agrees b ∧
      CLI.Sound policy judgments c.text c.root c.start c.direct e := by
  obtain ⟨valid,writes,semantic⟩ := sound.graph laws outer
  have agree := (Agreement.agrees_iff a b).mp equal
  exact ⟨Written.Fidelity.recover_read c.parsed,valid,writes,semantic,a,decoded,agree,
    transport (CLI.evaluate_sound policy judgments direct) agree⟩

/-- A derivation of the expected configuration, up to set equality,
suffices without separate assumptions about the decoder or comparison. -/
theorem WrittenFixed.ofConfigurations (c : Source) (d : Definition)
    {backend : Backend} {std : Standard} (sound : backend.Sound) (laws : backend.Supports std)
    (policy : Choice → Formula → Option Nat) (judgments : Judgments)
    {fs : List Pat} {rows : Exec.Certificate} {b : End} {n : Nat}
    (outer : Exec.verify (backend.host (c.lift d)) (c.lift d) ⟨.finals fs,.graph rows⟩ = true)
    (direct : CLI.evaluate c.text c.root c.start c.direct (some n) true = .answer b true)
    (frame : Surrounding) (ok : Representable b)
    (image : SameSet fs [config frame (answerTerm b)]) :
    P2 std (c.lift d) fs ∧ ∃ a, decode (.finals fs) = some a ∧ a.Agrees b ∧
      CLI.Sound policy judgments c.text c.root c.start c.direct a := by
  have fixed := WrittenFixed c d sound laws policy judgments outer
    (decode_answer frame b ok image) direct ((Agreement.agrees_iff _ _).mpr (End.Agrees.refl _))
  exact fixed.2.2.2

end KoreLean.SelfHost
