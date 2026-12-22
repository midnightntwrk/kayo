module

public import BatchedRvPkg.Impl

@[expose] public section
namespace ZkAirPkg

open KayoPrelude CryptoSpec OptIrPkg BatchedRvPkg

def p : Nat := 65537

instance : NeZero p := ⟨by decide⟩

def FriFoldingPremise : Prop :=
  ∀ α e o : Nat, α % p ≠ 0 → e % p = 0 → (e + α * o) % p = 0 → o % p = 0

def absDiff (a b : Nat) : Nat := (a - b) + (b - a)

def cycleCount (es : List Ev) : Nat := (leakTrace cycleLeak es).length

def valOf : Out UInt16 → Nat
  | .ok v => v.toNat
  | _ => 0

def shapeOf (o : Out UInt16) : Out Unit := o.map fun _ => ()

def transcript (H : Hash) (obs : Obs) : Nat := H (.transcript obs.events (shapeOf obs.out))

def foldCheck (α e o : Nat) : Bool := e % p == 0 && (e + α * o) % p == 0

def airEval (H : Hash) : List Emu → Option Obs
  | [] => none
  | [r] =>
    match cycle2 H r with
    | .done o es => some ⟨es, o⟩
    | .next _ _ => none
  | r :: r' :: rest =>
    match cycle2 H r with
    | .next r'' es =>
      if r'' = r' then (airEval H (r' :: rest)).map fun t => ⟨es ++ t.events, t.out⟩ else none
    | .done _ _ => none

structure Proof where
  rows : List Emu
  claim : Obs
  deriving Repr

def verify (H : Hash) (α : Nat) (q : Req) (π : Proof) : Bool :=
  match airEval H (boot q :: π.rows) with
  | none => false
  | some t =>
    decide (transcript H π.claim = transcript H t) &&
      foldCheck α (absDiff (cycleCount π.claim.events) (cycleCount t.events))
        (absDiff (valOf π.claim.out) (valOf t.out))

structure AirSt where
  req : Req
  claim : Obs
  deriving Repr

def zkAir (H : Hash) (α : Fin p) : Sem Iface.empty abi Ev where
  St := AirSt
  init q s := ∃ π : Proof, verify H α.val q π = true ∧ s = ⟨q, π.claim⟩
  step _ _ _ := False
  ret q s es o := q = s.req ∧ s.claim = ⟨es, o⟩
  abort _ _ _ := False
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def ε : ErrBound := ⟨1, p, by decide⟩

end ZkAirPkg
