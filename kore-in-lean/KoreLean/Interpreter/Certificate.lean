import KoreLean.Rewriting

namespace KoreLean.Exec

structure Expansion where
  finals : List Pat
  successors : List Pat
  deriving Inhabited, Repr, BEq

structure Row where
  source : Pat
  result : Expansion
  deriving Inhabited, Repr, BEq

abbrev Certificate := List Row
abbrev Stepper := Pat → Except End Expansion

def fanout (step : Stepper) (p : Pat) : Nat :=
  match step p with
  | .ok e => e.successors.length
  | .error _ => 0

def edgeCount (step : Stepper) : List Pat → Nat
  | [] => 0
  | p :: ps => fanout step p + edgeCount step ps

def outputs (rows : Certificate) := rows.flatMap (fun r => r.result.finals)

def replayRow (step : Stepper) (r : Row) : Bool :=
  match step r.source with
  | .ok e => e.finals == r.result.finals && e.successors == r.result.successors
  | .error _ => false

/-- Check the positive direction in discovery order. Every source must
    already have been introduced by the root or an earlier expansion. -/
def discovered (known : List Pat) : Certificate → Bool
  | [] => true
  | r :: rs => known.contains r.source && discovered (r.result.successors ++ known) rs

/-- Closure is checked even for revisited targets and the empty certificate. -/
def check (step : Stepper) (root : Pat) (rows : Certificate) : Bool :=
  let sources := rows.map Row.source
  discovered [root] rows && sources.contains root &&
    rows.all fun r => replayRow step r && r.result.successors.all sources.contains

/-- Use hash buckets only for search. Replay does not trust any hash equality. -/
def fingerprint : Pat → UInt64 := Pat.fold fun p hashes =>
  let seed := match p with
    | .var x => hash x.name
    | .app h _ => hash h.name
    | .lit t | .dv _ t => hash t
    | _ => 0
  hashes.foldl mixHash seed

structure Work where
  todo : List Pat
  seen : Std.HashMap UInt64 (List Pat) := {}
  log : Certificate := []

inductive Tick where
  | halt (result : Except End Certificate)
  | progress (work : Work)

def Work.record (w : Work) (p : Pat) (ps : List Pat) (result : Expansion) : Work :=
  let key := fingerprint p
  { todo := result.successors ++ ps
    seen := w.seen.insert key (p :: w.seen.getD key [])
    log := ⟨p, result⟩ :: w.log }

def advance (step : Stepper) (w : Work) : Tick :=
  match w.todo with
  | [] => .halt (.ok w.log.reverse)
  | p :: ps =>
    let key := fingerprint p
    let bucket := w.seen.getD key []
    if bucket.contains p then
      .progress { w with todo := ps }
    else
      match step p with
      | .error e => .halt (.error e)
      | .ok result => .progress (w.record p ps result)

def search (step : Stepper) (w : Work) : Nat → Option (Except End Certificate)
  | 0 => none
  | n + 1 =>
    match advance step w with
    | .halt result => some result
    | .progress work => search step work n

def explore (step : Stepper) (root : Pat) (budget : Nat) :=
  search step { todo := [root] } budget

-- ============================================================================
-- Acyclic Derivation-Witness Store & Cyclic Exact-Expansion Certificate (WB-05)
-- ============================================================================

/-- Local normalization phase tags interpreted inside one `Pat.bottomUp` pass
    with node `cap` and guard checker `check`. -/
inductive NormTag where
  | values
  | simplifyRoot
  | equationRoot
  | definedAndMeet
  | fullPass
  deriving Inhabited, Repr, BEq, DecidableEq

/-- One derivation witness entry in an acyclic store. Every dependency index in
    `deps` must point strictly backwards (`< idx`), keeping derivation proofs
    acyclic even when the state graph contains cycles (`a -> b -> a`). -/
structure DerivNode where
  term : Pat
  tag : NormTag
  guard : Option Pat := none
  deps : List Nat := []
  deriving Inhabited, Repr, BEq

abbrev DerivStore := List DerivNode

def acyclicallyValidFrom (idx : Nat) : DerivStore → Bool
  | [] => true
  | node :: rest => node.deps.all (· < idx) && acyclicallyValidFrom (idx + 1) rest

/-- Every derivation node references only strictly earlier witness indices. -/
def acyclicallyValid (store : DerivStore) : Bool :=
  acyclicallyValidFrom 0 store

/-- Exact-expansion state row partitioning successors into applicable winners
    and uncovered residuals, alongside blockers, finals, and witness indices. -/
structure ExpandedRow where
  source : Pat
  winners : List Pat
  residuals : List Pat := []
  blockers : List Pat := []
  finals : List Pat := []
  witnessIds : List Nat := []
  deriving Inhabited, Repr, BEq

def ExpandedRow.allSuccessors (r : ExpandedRow) : List Pat :=
  r.winners ++ r.residuals

def ExpandedRow.toRow (r : ExpandedRow) : Row :=
  ⟨r.source, ⟨r.finals, r.allSuccessors⟩⟩

/-- Paired acyclic derivation-witness store + cyclic state-graph expansion table. -/
structure ExactCertificate where
  store : DerivStore := []
  rows : List ExpandedRow
  deriving Inhabited, Repr, BEq

def ExactCertificate.toCertificate (c : ExactCertificate) : Certificate :=
  c.rows.map ExpandedRow.toRow

def ExactCertificate.allFinals (c : ExactCertificate) : List Pat :=
  outputs c.toCertificate

/-- Replay one exact-expansion row against `step`, certifying witness bounds and
    exact completeness of both `finals` and `winners ++ residuals`. -/
def replayExpanded (step : Stepper) (storeLen : Nat) (r : ExpandedRow) : Bool :=
  r.witnessIds.all (· < storeLen) &&
    match step r.source with
    | .ok e => e.finals == r.finals && e.successors == r.allSuccessors
    | .error _ => false

/-- Executable checker certifying:
    1. Derivation witness store is strictly acyclic (`acyclicallyValid`),
    2. State graph is discovered from `root` and closed under `winners ++ residuals`
       (accepting arbitrary state cycles `a -> b -> a` and equal-priority branching
       `a -> b, a -> c` without dropping finals),
    3. Every row matches `step` with exact `finals` and `successors` completeness. -/
def checkExact (step : Stepper) (root : Pat) (cert : ExactCertificate) : Bool :=
  let base := cert.toCertificate
  let sources := base.map Row.source
  acyclicallyValid cert.store &&
    discovered [root] base &&
    sources.contains root &&
    cert.rows.all fun r =>
      replayExpanded step cert.store.length r &&
        r.allSuccessors.all sources.contains

theorem replayExpanded_implies_replayRow {step : Stepper} {storeLen : Nat} {r : ExpandedRow}
    (h : replayExpanded step storeLen r = true) :
    replayRow step r.toRow = true := by
  unfold replayExpanded at h
  simp only [Bool.and_eq_true] at h
  unfold replayRow ExpandedRow.toRow
  cases hs : step r.source with
  | error e => simp [hs] at h
  | ok e =>
    simpa [hs] using h.2

/-- Soundness bridge: an accepted `ExactCertificate` always yields a valid base
    `Certificate` accepted by `Exec.check` (and therefore implies `Backend.ValidGraph`). -/
theorem checkExact_implies_check {step : Stepper} {root : Pat} {cert : ExactCertificate}
    (h : checkExact step root cert = true) :
    check step root cert.toCertificate = true := by
  simp only [checkExact, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨⟨⟨_, hdisc⟩, hroot⟩, hrows⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨hdisc, hroot⟩, ?_⟩
  intro row hmem
  rw [ExactCertificate.toCertificate, List.mem_map] at hmem
  rcases hmem with ⟨r, hr, rfl⟩
  have hrOk := hrows r hr
  exact ⟨replayExpanded_implies_replayRow hrOk.1, hrOk.2⟩

section ExactCertificateWitnesses

private def patA : Pat := .app ⟨"a", []⟩ []
private def patB : Pat := .app ⟨"b", []⟩ []
private def patC : Pat := .app ⟨"c", []⟩ []

private def branchStepper : Stepper
  | p =>
    if p == patA then .ok ⟨[], [patB, patC]⟩
    else if p == patB then .ok ⟨[patB], []⟩
    else if p == patC then .ok ⟨[patC], []⟩
    else .error (.undetermined "stuck")

private def cycleStepper : Stepper
  | p =>
    if p == patA then .ok ⟨[], [patB]⟩
    else if p == patB then .ok ⟨[], [patA]⟩
    else .error (.undetermined "stuck")

/-- Equal-priority branching (`a -> b`, `a -> c`) preserves both finals `[b, c]`. -/
theorem branch_preserves_both_finals :
    let cert : ExactCertificate :=
      { store := [{ term := patA, tag := .fullPass, deps := [] }]
        rows :=
          [ { source := patA, winners := [patB, patC], witnessIds := [0] }
          , { source := patB, winners := [], finals := [patB] }
          , { source := patC, winners := [], finals := [patC] } ] }
    checkExact branchStepper patA cert = true ∧ cert.allFinals = [patB, patC] := by
  decide

/-- Dropping an equal-priority branch (`a -> c`) is rejected by `checkExact`. -/
theorem branch_rejects_dropped_final :
    let bad : ExactCertificate :=
      { store := []
        rows :=
          [ { source := patA, winners := [patB] }
          , { source := patB, winners := [], finals := [patB] } ] }
    checkExact branchStepper patA bad = false := by
  decide

/-- Cyclic state graphs (`a -> b -> a`) are accepted while derivation witnesses stay acyclic. -/
theorem cyclic_state_graph_accepted :
    let cert : ExactCertificate :=
      { store :=
          [ { term := patA, tag := .values, deps := [] }
          , { term := patB, tag := .equationRoot, deps := [0] } ]
        rows :=
          [ { source := patA, winners := [patB], witnessIds := [0] }
          , { source := patB, winners := [patA], witnessIds := [1] } ] }
    checkExact cycleStepper patA cert = true := by
  decide

/-- A cyclic derivation-witness store (self-dependency `deps := [0]` at index 0) is rejected. -/
theorem cyclic_derivation_store_rejected :
    acyclicallyValid [{ term := patA, tag := .fullPass, deps := [0] }] = false := by
  decide

end ExactCertificateWitnesses

end KoreLean.Exec
