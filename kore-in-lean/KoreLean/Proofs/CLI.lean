import KoreLean.CLI
import KoreLean.Proofs.MacroTransfer
import KoreLean.Proofs.Diagnostic.Ends

namespace KoreLean.CLI
open Rulings Exec Parser

variable (priority : Choice → Formula → Option Nat) (rules : Judgments)

def Classified (x : Request) (e : End) : Prop :=
  (catalogueFor Backend.runtime (Structural.deployed priority) rules).Holds x e

private theorem unbuilt {b : Backend} {std : Standard} {x : Request}
    (h : Applicable b std x "unsupported:unbuilt") :
    inconsistent? x.signature = none ∧ Issued (b.host x) x outputGap := by
  generalize eq : "unsupported:unbuilt" = id at h
  cases h with
  | search _ _ clear issued => cases eq; exact ⟨clear, issued⟩
  | gap fs _ _ _ site =>
    cases site with
    | priority => contradiction
    | application p k => cases k <;> contradiction
  | _ => contradiction

private theorem retried {x : Request} (valid : P1.Answerable x) {e : End} {n : Nat}
    (ok : ((runValid Backend.runtime.host x n).any fun r =>
      (retry Backend.runtime.host x n r).answer == e) = true) :
    Classified priority rules x e := by
  obtain ⟨⟨a,ev⟩,runOk,equal⟩ := (Option.any_eq_true _ _).mp ok
  have hx := (P1.Spec.answerable_iff x).mp valid
  have seen : Answers Backend.runtime.evaluate x a := by
    refine ⟨n,?_⟩
    change (run Backend.runtime.host x n).map Report.answer = some a
    rw [run,(P1.refusal_none x).mpr valid,runOk]
    rfl
  have held := Rulings.t3 Backend.runtime_sound (Backend.deployed_support priority) rules x hx a seen
  rw [← eq_of_beq equal]
  unfold retry
  dsimp only
  split
  · dsimp only
    split
    next site =>
      obtain ⟨name, live⟩ := Bool.and_eq_true_iff.mp site
      cases eq_of_beq name
      obtain ⟨clear, issued⟩ := unbuilt held.2
      exact ⟨List.mem_of_getElem? (l := Registry.tickets) (i := 62) rfl,
        .silent valid clear issued live⟩
    · exact held
  · exact held
  · exact held

private theorem graph {x : Request} {text : Gaps.GapSource} {rows : List Row} {a : End}
    (ok : confirm (Structural.detector text (Backend.cache x) (Backend.runtime.host x))
      Backend.runtime.host x ⟨a,.graph rows⟩ = true) : Classified priority rules x a := by
  have checked : verify Backend.runtime.host x ⟨.finals (outputs rows),.graph rows⟩ = true := by
    cases a <;> exact (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨valid,held⟩ := Backend.runtime_sound.graph (Backend.deployed_support priority) checked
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

private theorem confirmed {x : Request} {text : Gaps.GapSource} {r : Report} (valid : P1.Answerable x)
    (ok : confirm (Structural.detector text (Backend.cache x) (Backend.runtime.host x))
      Backend.runtime.host x r = true) : Classified priority rules x r.answer := by
  have good := (P1.refusal_none x).mpr valid
  obtain ⟨a,ev⟩ := r
  cases a with
  | noModel ids => exact (confirmed_structural_no_model priority rules ok).2
  | unwritable s id => exact (confirmed_structural_unwritable priority rules ok).1
  | undetermined id =>
    have plain (v : Evidence) (h : verify Backend.runtime.host x ⟨.undetermined id,v⟩ = true) :
        Classified priority rules x (.undetermined id) :=
      verified_undetermined (priority := priority) (ps := Registry.parameters) rules h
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
      exact ⟨Registry.Issuable.reading, .inadmissible ok.2⟩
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

theorem evaluateWithRequest_request {text root initial : String} {rs : Readings}
    {limit : Option Nat} {replay : Bool} {mode : EvalMode} {x : Request} :
    (evaluateWithRequest text root initial rs limit replay mode).2 = some x ↔
      ∃ written request, RuleAliases.read text root initial rs = .ok (.accepted written request) ∧
        x = {request with evalMode := mode} := by
  unfold evaluateWithRequest evaluateCore
  cases RuleAliases.read text root initial rs with
  | error e => by_cases tag : e.startsWith "kk:" <;> simp [tag]
  | ok parsed =>
    cases parsed <;> simp [eq_comm]
    rename_i written request
    constructor
    · intro same
      exact ⟨written, request, ⟨rfl, rfl⟩, same⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, same⟩
      exact same

theorem evaluate_sound {text root initial : String} {rs : Readings} {limit : Option Nat}
    {replay : Bool} {mode : EvalMode} {e : End} (ok : evaluate text root initial rs limit replay mode = .answer e true) :
    SoundFor mode priority rules text root initial rs e := by
  unfold evaluate evaluateCore standardOps at ok
  generalize read : RuleAliases.read text root initial rs = result at ok
  cases result with
  | error id =>
    dsimp only at ok
    split at ok
    next tag =>
      cases Result.answer.inj ok |>.1
      unfold RuleAliases.read at read
      split at read <;> try contradiction
      · split at read <;> try contradiction
        split at read <;> contradiction
      next err raw => cases Except.error.inj read; exact .lexical raw tag
    · contradiction
  | ok parsed =>
    cases parsed with
    | unsupported => cases ok
    | refused id =>
      dsimp only at ok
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
    | halted x a =>
      dsimp only at ok
      cases Result.answer.inj ok |>.1
      obtain ⟨src,hx,cause⟩ := RuleAliases.halted read
      exact .halted src hx cause
    | accepted x y =>
      simp only [Id.run, pure] at ok
      have src := RuleAliases.source read
      have valid : P1.Answerable { y with evalMode := mode } := src.2.2.2.2
      apply SoundFor.accepted (y := y) src.1 valid (RuleAliases.meaning read)
      split at ok
      next bad =>
        rw [← (Result.answer.inj ok).1]
        exact ⟨Registry.Issuable.reading, .inadmissible (by simpa using bad)⟩
      split at ok
      case h_2 => contradiction
      split at ok
      · split at ok
        · cases ok
        · split at ok <;> cases ok
      split at ok
      · rw [← (Result.answer.inj ok).1]
        exact Structural.replay_sound (std := Split.std Registry.parameters priority)
          (Backend.deployed_support priority) rules (Bool.and_eq_true_iff.mp (Result.answer.inj ok).2).2
      split at ok
      case h_2 => contradiction
      rw [← (Result.answer.inj ok).1]
      exact confirmed priority rules (x := { y with evalMode := mode }) valid (Bool.and_eq_true_iff.mp (Result.answer.inj ok).2).2

private theorem retry_answer_eq (host : Exec.HostCompiler) (x : Request) (n m : Nat) (r : Report) :
    (retry host x n r).answer = (retry host x m r).answer := by
  unfold retry
  cases r with
  | mk a ev =>
    cases a <;> cases ev <;> rfl

private theorem confirm_retry_stable (detect : Detector) (host : Exec.HostCompiler) (x : Request)
    {n m : Nat} (hle : n ≤ m) {r₀ r : Report}
    (hrun : runValid host x n = some r₀) :
    confirm detect host x (retry host x n r) = confirm detect host x (retry host x m r) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hrun' : runValid host x (n + k) = some r₀ := runValid_stable host x n k r₀ hrun
  unfold retry
  cases r with
  | mk a ev =>
    cases a <;> cases ev <;> try rfl
    · simp only [confirm, verify]
      cases P1.refusal x with
      | some _ => rfl
      | none =>
        simp only [hrun, hrun', Option.any_some]
        rw [retry_answer_eq host x n (n + k) r₀]
    · simp only [confirm, verify]
      cases P1.refusal x with
      | some _ => rfl
      | none =>
        simp only [hrun, hrun', Option.any_some]
        rw [retry_answer_eq host x n (n + k) r₀]

/-- Factoring lemma lifting budget monotonicity (`T2`) directly to the deployed
    `CLI.evaluate` pipeline via `Exec.runValid_stable`. -/
theorem evaluate_stable {text root initial : String} {rs : Readings} {replay : Bool}
    {mode : EvalMode} {n m : Nat} {e : End} {replayed : Bool}
    (hle : n ≤ m)
    (ok : evaluate text root initial rs (some n) replay mode = .answer e replayed) :
    evaluate text root initial rs (some m) replay mode = .answer e replayed := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold evaluate evaluateCore standardOps at ok ⊢
  cases hread : RuleAliases.read text root initial rs with
  | error _ => rw [hread] at ok; exact ok
  | ok parsed =>
    rw [hread] at ok
    cases parsed with
    | unsupported why => cases ok
    | refused id => exact ok
    | halted req ans => exact ok
    | accepted src request =>
      simp only [Id.run, pure] at ok ⊢
      split at ok
      · next inad => simp only [inad, ite_true]; exact ok
      · next inad =>
        simp only [inad]
        have hsome : ∀ (a : Nat) (y : Option Nat), (some a <|> y) = some a := fun _ _ => rfl
        rw [hsome] at ok ⊢
        dsimp only at ok ⊢
        by_cases hn0 : n = 0
        · subst hn0
          simp only [beq_self_eq_true, ite_true] at ok
          split at ok
          · cases ok
          · split at ok <;> cases ok
        · have hn0' : (n == 0) = false := beq_false_of_ne hn0
          have hm0' : (n + k == 0) = false := beq_false_of_ne (by omega)
          simp only [hn0', hm0', Bool.false_eq_true, ite_false] at ok ⊢
          let x := { request with evalMode := mode }
          let cache := Builtin.Equality.prepare x.signature x.readings
          let host := Backend.runtimeCompiler
          cases hpre : Structural.beforeSearch host x with
          | some pre =>
            simp only [x, host] at hpre
            rw [hpre] at ok
            exact ok
          | none =>
            simp only [x, host] at hpre
            rw [hpre] at ok
            dsimp only at ok ⊢
            let detect := Structural.detector ⟨text, initial⟩ cache (Backend.runtimePlugin x cache).host
            cases hrun : runValid host x n with
            | none =>
              have hc : concludeValid detect host x n = none := by simp [concludeValid, hrun]
              simp only [x, cache, host, detect] at hc
              rw [hc] at ok
              cases ok
            | some r₀ =>
              have hc : concludeValid detect host x n = some (settle detect x r₀) := by
                simp [concludeValid, hrun]
              have hrun' := runValid_stable host x n k r₀ hrun
              have hc' : concludeValid detect host x (n + k) = some (settle detect x r₀) := by
                simp [concludeValid, hrun']
              simp only [x, cache, host, detect] at hc hc'
              rw [hc] at ok
              rw [hc']
              dsimp only at ok ⊢
              let r₁ := if (gate x).isSome then settle detect x r₀ else refineEnd host x (settle detect x r₀)
              have hans := retry_answer_eq host x n (n + k) r₁
              have hconf := confirm_retry_stable detect host x (Nat.le_add_right n k) hrun (r := r₁)
              simpa only [x, cache, host, detect, r₁, hans, hconf] using ok

/-- Budget monotonicity (`T2`) for `CLI.evaluate`: either no numeric budget produces
    an answer, or once an answer is produced at budget `n`, every larger budget `m ≥ n`
    produces the exact same answer and replay verdict. -/
theorem evaluate_t2 (text root initial : String) (rs : Readings) (replay : Bool)
    (mode : EvalMode := .auto) :
    (∀ n e r, evaluate text root initial rs (some n) replay mode ≠ .answer e r) ∨
    ∃ n e r, ∀ m, n ≤ m → evaluate text root initial rs (some m) replay mode = .answer e r := by
  by_cases h : ∃ n e r, evaluate text root initial rs (some n) replay mode = .answer e r
  · obtain ⟨n, e, r, ok⟩ := h
    exact .inr ⟨n, e, r, fun m hle => evaluate_stable hle ok⟩
  · exact .inl fun n e r ok => h ⟨n, e, r, ok⟩

/-- Uniqueness of answers produced by `CLI.evaluate` across arbitrary numeric budgets. -/
theorem evaluate_unique {text root initial : String} {rs : Readings} {replay : Bool}
    {mode : EvalMode} {n m : Nat} {e₁ e₂ : End} {r₁ r₂ : Bool}
    (h₁ : evaluate text root initial rs (some n) replay mode = .answer e₁ r₁)
    (h₂ : evaluate text root initial rs (some m) replay mode = .answer e₂ r₂) :
    e₁ = e₂ := by
  have a := evaluate_stable (Nat.le_add_right n m) h₁
  have b := evaluate_stable (Nat.le_add_left m n) h₂
  exact (Result.answer.inj (a.symm.trans b)).1

end KoreLean.CLI
