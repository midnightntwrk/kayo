import KoreLean.CLI
import KoreLean.Proofs.MacroTransfer

namespace KoreLean.CLI
open Rulings Exec Parser

variable (priority : Choice → Formula → Option Nat) (rules : Judgments)

def Classified (x : Request) (e : End) : Prop :=
  (catalogueFor Backend.runtime (Structural.deployed priority) rules).Holds x e ∨
  ∃ id, e = .undetermined id ∧
    (catalogueFor Backend.runtime (Split.std Registry.parameters priority) rules).Holds x e

private theorem retried {x : Request} (valid : P1.Answerable x) {e : End} {n : Nat}
    (ok : ((runValid (Backend.runtime.host x) x n).any fun r =>
      (retry (Backend.runtime.host x) x n r).answer == e) = true) :
    Classified priority rules x e := by
  obtain ⟨⟨a,ev⟩,runOk,equal⟩ := (Option.any_eq_true _ _).mp ok
  have hx := (P1.Spec.answerable_iff x).mp valid
  have seen : Answers Backend.runtime.evaluate x a := by
    refine ⟨n,?_⟩
    change (run (Backend.runtime.host x) x n).map Report.answer = some a
    rw [run,(P1.refusal_none x).mpr valid,runOk]
    rfl
  have held := Rulings.t3 Backend.runtime_sound (Backend.deployed_support priority) rules x hx a seen
  left
  rw [← eq_of_beq equal]
  unfold retry
  dsimp only
  split
  · dsimp only
    split
    · exact List.mem_of_getElem? (l := Registry.tickets) (i := 62) rfl
    · exact held
  · exact held
  · exact held

private theorem graph {x : Request} {text : String} {rows : List Row} {a : End}
    (ok : confirm (Structural.detector text (Backend.cache x) (Backend.runtime.host x))
      (Backend.runtime.host x) x ⟨a,.graph rows⟩ = true) : Classified priority rules x a := by
  have checked : verify (Backend.runtime.host x) x ⟨.finals (outputs rows),.graph rows⟩ = true := by
    cases a <;> exact (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨valid,held⟩ := Backend.runtime_sound.graph (Backend.deployed_support priority) checked
  left
  have detect := Structural.sound priority rules text x valid _ a held
  cases a with
  | finals fs =>
    have eq := eq_of_beq (Bool.and_eq_true_iff.mp ok).2
    change (Structural.runtime text x (outputs rows)).getD _ = _ at eq
    cases hit : Structural.runtime text x (outputs rows) with
    | none =>
      rw [hit] at eq
      rw [← eq]
      exact held
    | some e =>
      rw [hit] at eq
      exact detect (hit.trans (congrArg some eq))
  | _ => exact detect (eq_of_beq (Bool.and_eq_true_iff.mp ok).2)

private theorem confirmed {x : Request} {text : String} {r : Report} (valid : P1.Answerable x)
    (ok : confirm (Structural.detector text (Backend.cache x) (Backend.runtime.host x))
      (Backend.runtime.host x) x r = true) : Classified priority rules x r.answer := by
  have good := (P1.refusal_none x).mpr valid
  obtain ⟨a,ev⟩ := r
  cases a with
  | noModel ids => exact .inl (confirmed_structural_no_model priority rules ok).2
  | unwritable s id => exact .inl (confirmed_structural_unwritable priority rules ok).1
  | undetermined id =>
    have plain (v : Evidence) (h : verify (Backend.runtime.host x) x ⟨.undetermined id,v⟩ = true) :
        Classified priority rules x (.undetermined id) := by
      have held := verified_undetermined (priority := priority) (ps := Registry.parameters) rules h
      cases v <;> first | exact .inl held | exact .inr ⟨id,rfl,held⟩
    cases ev with
    | graph => exact graph priority rules ok
    | _ => exact plain _ ok
  | unsupported t =>
    cases ev with
    | graph => exact graph priority rules ok
    | retry n => apply retried priority rules valid (n := n); simpa [confirm,verify,good] using ok
    | inadmissible =>
      simp [confirm,verify,good] at ok
      rw [ok.1]
      exact .inl Registry.Issuable.reading
    | _ => simp [confirm,verify,good] at ok
  | openPoints ids =>
    cases ev with
    | graph => exact graph priority rules ok
    | retry n => apply retried priority rules valid (n := n); simpa [confirm,verify,good] using ok
    | _ => simp [confirm,verify,good] at ok
  | _ =>
    cases ev with
    | graph => exact graph priority rules ok
    | _ => simp [confirm,verify,good] at ok

inductive SoundFor (mode : EvalMode) (priority : Choice → Formula → Option Nat) (rules : Judgments) (text root initial : String) (rs : Readings) : End → Prop where
  | lexical {id} (read : surfaceRequest text root initial rs = .error id)
      (entry : id.startsWith "kk:" = true) : SoundFor mode priority rules text root initial rs (.refused id)
  | refused {id} (reason : Refusal .useLiteralEntry text root initial rs id) :
      SoundFor mode priority rules text root initial rs (.refused id)
  | halted {x e} (src : SourceRequest text root initial rs x) (valid : P1.Answerable x)
      (cause : e = RuleAliases.ticket ∨ e = Builtin.Outside.ticket ∨
        ∃ id z y, e = .refused id ∧ Alias.eliminate? (RuleAliases.theoryInput text x) = some z ∧
          Alias.expandRules? z = some y ∧ P1.refusal y = some id) : SoundFor mode priority rules text root initial rs e
  | accepted {x y e} (src : SourceRequest text root initial rs x) (valid : P1.Answerable y)
      (meaning : (RuleAliases.written text x).meaning = some y)
      (result : Classified priority rules { y with evalMode := mode } e) : SoundFor mode priority rules text root initial rs e

abbrev Sound := SoundFor .auto

theorem evaluate_sound {text root initial : String} {rs : Readings} {limit : Option Nat}
    {replay : Bool} {mode : EvalMode} {e : End} (ok : evaluate text root initial rs limit replay mode = .answer e true) :
    SoundFor mode priority rules text root initial rs e := by
  unfold evaluate at ok
  simp only [Id.run,pure] at ok
  split at ok
  next id read =>
    split at ok
    next tag =>
      cases Result.answer.inj ok |>.1
      unfold RuleAliases.read at read
      split at read <;> try contradiction
      · split at read <;> try contradiction
        split at read <;> contradiction
      next err raw => cases Except.error.inj read; exact .lexical raw tag
    · contradiction
  · contradiction
  next id read =>
    cases Result.answer.inj ok |>.1
    apply SoundFor.refused
    apply (surfaceRequest_refused_iff _ _ _ _ _).mp
    unfold RuleAliases.read at read
    split at read
    · split at read
      · split at read <;> cases Except.ok.inj read
      · cases Except.ok.inj read
    · cases Except.ok.inj read; assumption
    · cases Except.ok.inj read
    · contradiction
  next x a read =>
    cases Result.answer.inj ok |>.1
    obtain ⟨src,hx,cause⟩ := RuleAliases.halted read
    exact .halted src hx cause
  next x y read =>
    have src := RuleAliases.source read
    have valid : P1.Answerable { y with evalMode := mode } := src.2.2.2.2
    apply SoundFor.accepted (y := y) src.1 valid (RuleAliases.meaning read)
    split at ok
    · rw [← (Result.answer.inj ok).1]
      exact .inl Registry.Issuable.reading
    split at ok
    case h_2 => contradiction
    split at ok
    · split at ok
      · cases ok
      · split at ok <;> cases ok
    split at ok
    · rw [← (Result.answer.inj ok).1]
      exact .inl (Structural.replay_sound (std := Split.std Registry.parameters priority)
        (Backend.deployed_support priority) rules (Bool.and_eq_true_iff.mp (Result.answer.inj ok).2).2)
    split at ok
    case h_2 => contradiction
    rw [← (Result.answer.inj ok).1]
    exact confirmed priority rules (x := { y with evalMode := mode }) valid (Bool.and_eq_true_iff.mp (Result.answer.inj ok).2).2

end KoreLean.CLI
