module

public import KayoPlausible
public import BatchedRvPkg.Impl
public import ZkAirPkg.Air

public section
namespace Showcase.Gen

open KayoPrelude KayoPlausible CryptoSpec OptIrPkg BatchedRvPkg ZkAirPkg

def evCode : Ev → Nat
  | .cycle => 1
  | .out v => v + 2

def toyHash : Hash
  | .key k => 2 * k + 1
  | .transcript es sh => 8 * es.foldl (fun acc e => acc * 31 + evCode e) 7 + 2 * sh.tag

instance : Arbitrary Req where
  arbitrary := do
    let msg ← arbitrary
    let modulus ← arbitrary
    let key ← arbitrary
    pure ⟨⟨msg, modulus⟩, key⟩

instance : Shrinkable Req where
  shrink q :=
    (shrink q.pubIo.msg).map (fun m => { q with pubIo := { q.pubIo with msg := m } }) ++
    (shrink q.pubIo.modulus).map (fun m => { q with pubIo := { q.pubIo with modulus := m } }) ++
    (shrink q.key).map fun k => { q with key := k }

def spec (q : Req) : Obs := run toyHash undefDiv macProg [] q

def ir (q : Req) : Obs := run toyHash zeroDiv (opt macProg) [] q

def prove : Nat → Emu → List Emu × Option Obs
  | 0, _ => ([], none)
  | n + 1, e =>
    match cycle2 toyHash e with
    | .done o es => ([], some ⟨es, o⟩)
    | .next e' es =>
      let (rows, t) := prove n e'
      (e' :: rows, t.map fun t => ⟨es ++ t.events, t.out⟩)

def emuObs (q : Req) : Option Obs := (prove 64 (boot q)).2

def honest (q : Req) : Option Proof :=
  let (rows, t) := prove 64 (boot q)
  t.map fun t => ⟨rows, t⟩

def forge (π : Proof) : Proof :=
  { π with claim := ⟨π.claim.events, match π.claim.out with
    | .ok v => .ok (v + 1)
    | _ => .ok 0⟩ }

def refinesModUB (impl spec : Obs) : Bool :=
  match spec.out with
  | .undef l => l == divZeroCode && spec.events.isPrefixOf impl.events
  | _ => impl == spec

def specMatchesMath : Property :=
  Testable.property (p := ∀ q : Req,
    (spec q == ⟨publicTrace (q.pubIo, commitDigest toyHash q.key), macSpec q⟩) = true)

def irRefinesSpec : Property :=
  Testable.property (p := ∀ q : Req, (refinesModUB (ir q) (spec q)) = true)

def emuMatchesIr : Property :=
  Testable.property (p := ∀ q : Req, (emuObs q == some (ir q)) = true)

def honestAccepted : Property :=
  Testable.property (p := ∀ (q : Req) (α : Nat),
    ((honest q).map (verify toyHash α q) == some true) = true)

def forgedRejected : Property :=
  Testable.property (p := ∀ (q : Req) (α : Nat),
    ((honest q).map (fun π => verify toyHash (α % (p - 1) + 1) q (forge π)) == some false) = true)

def laws : List (String × Property) := [
  ("Stage 0 machine matches macSpec and publicTrace", specMatchesMath),
  ("Stage 1 OptIR refines Stage 0 modulo div_zero", irRefinesSpec),
  ("Stage 2 batched emulator matches Stage 1 exactly", emuMatchesIr),
  ("Stage 3 verifier accepts the honest trace for every challenge", honestAccepted),
  ("Stage 3 verifier rejects a forged claim for every nonzero challenge", forgedRejected)
]

def guards : GuardDict := { nat := [0, 1, 2, 3, 65535, 65536, 65537] }

def runLaws (cfg : Config) : List Diagnostic :=
  laws.map fun (name, law) => falsifyLaw name { cfg with tests := 2000, guards } law

structure Variant where
  name : String
  ok : Bool

def okReq : Req := ⟨⟨2, 3⟩, 4⟩

def undefReq : Req := ⟨⟨1, 0⟩, 4⟩

def variants : List Variant := [
  ⟨"ok", (spec okReq).out == .ok 16 && emuObs okReq == some (spec okReq)⟩,
  ⟨"fail msg_zero with event before trap",
    emuObs trapReq == some ⟨[.cycle, .out (commitDigest toyHash 5)], .fail msgZeroCode⟩ &&
      spec trapReq == ⟨[.cycle, .out (commitDigest toyHash 5)], .fail msgZeroCode⟩⟩,
  ⟨"undef div_zero absorbed by Stage 1",
    (spec undefReq).out == .undef divZeroCode && (emuObs undefReq).map (·.out) == some (.ok 2)⟩,
  ⟨"zero challenge accepts a forged tag",
    (honest okReq).map (fun π => verify toyHash 0 okReq (forge π)) == some true⟩,
  ⟨"unit challenge rejects a forged tag",
    (honest okReq).map (fun π => verify toyHash 1 okReq (forge π)) == some false⟩
]

end Showcase.Gen
